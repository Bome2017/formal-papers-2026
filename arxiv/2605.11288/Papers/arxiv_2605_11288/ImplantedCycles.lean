module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11288.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Papers.arxiv_2605_11288.ImplantedHelpers
import Papers.arxiv_2605_11288.PartitionLemma
import Papers.arxiv_2605_11288.ThomassenCor

/-!
# Hamilton Cycles with Many Implanted $4$-Cycles (Lemma 8)

Formalization of Section 5.2 Lemma 8 (`cor:stage`) of Alberto Espuny Díaz, António Girão,
Bertille Granet, and Gal Kronenberg, *"On $2$-factors of Hamiltonian graphs"*
(`arXiv:2605.11288`), inside `namespace Papers.arxiv_2605_11288` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Given $0 < \eta \le 1$, sufficiently small $\varepsilon > 0$, a sufficiently large $n$-vertex
graph $G$ with $\delta(G) \ge n^{1 - \varepsilon}$, a Hamilton cycle $C$ of $G$, and a protected
edge set $E_0 \subseteq E(C)$ with $|E_0| \le n^{1 - \eta}$, there exists a Hamilton cycle $C'$
of $G$ satisfying $E_0 \subseteq E(C')$ and $e(H_{C'}) \ge n^{2 - \eta}$.

The proof combines the common-neighborhood partition (`graph_pair_common_neighbor_partition`),
the vertex-covering and $C_4$-closing subgraph lemmas (`exists_subgraph_cover_manyC4`,
`exists_subgraph_close_manyC4`), and the edge-preserving second Hamilton cycle corollary
(`thomassen_preserve_edges_adj`) via a lexicographic maximality argument over families of
disjoint edge sets in $C$.

## Main declarations

- `Papers.arxiv_2605_11288.exists_hamiltonCycle_many_implantedC4`
- `Papers.arxiv_2605_11288.exists_hamiltonCycle_many_implantedC4_minDegree`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.2, Lemma 8 (`cor:stage`, `main.tex:835-840`, proof at `main.tex:926-992`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set SimpleGraph

namespace Papers.arxiv_2605_11288

/-! ### Section 1: Asymptotic Power and Logarithm Bounds -/

section AsymptoticHelpers

private lemma exists_nat_rpow_ge {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → M ≤ (n : ℝ) ^ α := by
  let k : ℕ := max 1 (Nat.ceil (1 / α))
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hkα : (1 : ℝ) ≤ (k : ℝ) * α := by
    have hceil : 1 / α ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / α)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / α)))
    exact (div_le_iff₀ hα).mp hceil
  let B : ℝ := max 1 M
  refine ⟨max 1 (Nat.ceil (B ^ k)), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hnB : B ^ k ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hpow : B ^ k ≤ ((n : ℝ) ^ α) ^ k := by
    refine hnB.trans ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul (by linarith)]
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [mul_comm] using hkα)
  have hB : B ≤ (n : ℝ) ^ α :=
    le_of_pow_le_pow_left₀ hk0.ne' (Real.rpow_nonneg (by linarith) α) hpow
  exact (le_max_right 1 M).trans hB

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hx α]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  linarith

private lemma exists_stage_thresholds {η' ζ : ℝ} (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 10)
    (hζ : ζ = η' / 10) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 ≤ Nat.floor ((n : ℝ) ^ (1 - 3 * η')) ∧
      (n : ℝ) ^ (1 - 3 * η') / 2 ≤ (Nat.floor ((n : ℝ) ^ (1 - 3 * η')) : ℝ) ∧
      (4 : ℝ) ≤ (n : ℝ) ^ (1 - 4 * η') ∧
      12 * (n : ℝ) ^ (1 - η' + ζ) ≤ (n : ℝ) ^ (1 - η' / 3) ∧
      (n : ℝ) ^ (1 - η' / 3) < (n : ℝ) ∧
      Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 +
        3 * (n : ℝ) ^ (1 - η' / 3) + 2 ≤ (n : ℝ) ^ (1 - 2 * ζ) := by
  have h13 : 0 < 1 - 3 * η' := by linarith
  have h14 : 0 < 1 - 4 * η' := by linarith
  have hgap1 : 0 < 17 * η' / 30 := by linarith
  have hgap2 : 0 < η' / 3 := by linarith
  have hgap3 : 0 < (1 - 2 * ζ) - 5 / 8 := by linarith
  have hgap4 : 0 < η' / 3 - 2 * ζ := by linarith
  have h12ζ : 0 < 1 - 2 * ζ := by linarith
  obtain ⟨n₁, hn₁1, hn₁⟩ := exists_nat_rpow_ge h13 2
  obtain ⟨n₂, _, hn₂⟩ := exists_nat_rpow_ge h14 4
  obtain ⟨n₃, _, hn₃⟩ := exists_nat_rpow_ge hgap1 12
  obtain ⟨n₄, _, hn₄⟩ := exists_nat_rpow_ge hgap2 2
  obtain ⟨n₅, _, hn₅⟩ := exists_nat_rpow_ge hgap3 768
  obtain ⟨n₆, _, hn₆⟩ := exists_nat_rpow_ge hgap4 9
  obtain ⟨n₇, _, hn₇⟩ := exists_nat_rpow_ge h12ζ 6
  let N : ℕ := max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ n₇)))))
  refine ⟨N, hn₁1.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnn₂ : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnn₃ : n₃ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnn₄ : n₄ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hnn₅ : n₅ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hn
  have hnn₆ : n₆ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans hn
  have hnn₇ : n₇ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁1.trans hnn₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - 3 * η') := hn₁ n hnn₁
  have hpow2 : (4 : ℝ) ≤ (n : ℝ) ^ (1 - 4 * η') := hn₂ n hnn₂
  have hpow3 : (12 : ℝ) ≤ (n : ℝ) ^ (17 * η' / 30) := hn₃ n hnn₃
  have hpow4 : (2 : ℝ) ≤ (n : ℝ) ^ (η' / 3) := hn₄ n hnn₄
  have hpow5 : (768 : ℝ) ≤ (n : ℝ) ^ ((1 - 2 * ζ) - 5 / 8) := hn₅ n hnn₅
  have hpow6 : (9 : ℝ) ≤ (n : ℝ) ^ (η' / 3 - 2 * ζ) := hn₆ n hnn₆
  have hpow7 : (6 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ζ) := hn₇ n hnn₇
  refine ⟨?_, ?_, hpow2, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  · have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - 3 * η'))
    linarith
  · calc
      12 * (n : ℝ) ^ (1 - η' + ζ)
          ≤ (n : ℝ) ^ (17 * η' / 30) * (n : ℝ) ^ (1 - η' + ζ) :=
        mul_le_mul_of_nonneg_right hpow3 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 - η' / 3) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        linarith
  · have hmul : (n : ℝ) ^ (1 - η' / 3) * 2 ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (1 - η' / 3) * 2
            ≤ (n : ℝ) ^ (1 - η' / 3) * (n : ℝ) ^ (η' / 3) :=
          mul_le_mul_of_nonneg_left hpow4 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        _ = (n : ℝ) := Real.rpow_one _
    have hpos : 0 < (n : ℝ) ^ (1 - η' / 3) := Real.rpow_pos_of_pos hn_pos _
    linarith
  · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_ub : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h := log_le_rpow_div hn_pos (show (0 : ℝ) < 1 / 16 by norm_num)
      linarith
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        (Real.log (n : ℝ)) ^ 2 ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by gcongr
        _ = 256 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
        _ = 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
    have hterm1 : Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * ζ) / 3 := by
      have hprod : 3 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ (1 - 2 * ζ) := by
        calc
          3 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2)
              ≤ 3 * ((n : ℝ) ^ (1 / 2 : ℝ) * (256 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
                rw [Real.sqrt_eq_rpow]
                gcongr
          _ = 768 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 768 * (n : ℝ) ^ (5 / 8 : ℝ) := by
                rw [← Real.rpow_add hn_pos]
                norm_num
          _ ≤ (n : ℝ) ^ ((1 - 2 * ζ) - 5 / 8) * (n : ℝ) ^ (5 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right hpow5 (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (1 - 2 * ζ) := by
                rw [← Real.rpow_add hn_pos]
                congr 1
                ring
      linarith
    have hterm2 : 3 * (n : ℝ) ^ (1 - η' / 3) ≤ (n : ℝ) ^ (1 - 2 * ζ) / 3 := by
      have hprod : 9 * (n : ℝ) ^ (1 - η' / 3) ≤ (n : ℝ) ^ (1 - 2 * ζ) := by
        calc
          9 * (n : ℝ) ^ (1 - η' / 3)
              ≤ (n : ℝ) ^ (η' / 3 - 2 * ζ) * (n : ℝ) ^ (1 - η' / 3) :=
            mul_le_mul_of_nonneg_right hpow6 (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (1 - 2 * ζ) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
      linarith
    linarith

end AsymptoticHelpers

/-! ### Section 2: Counting Implanted $C_4$ Pairs in a $2$-Regular Graph -/

section ImplantedCountHelpers

private lemma eq_of_mem_neighborFinset_of_deg_two {V : Type*} [Fintype V]
    {C : SimpleGraph V} [DecidableRel C.Adj] (hreg : C.IsRegularOfDegree 2)
    {x a b c : V} (ha : C.Adj x a) (hb : C.Adj x b) (hc : C.Adj x c)
    (hab : b ≠ a) (hac : c ≠ a) : b = c := by
  classical
  by_contra hbc
  have hsub : ({a, b, c} : Finset V) ⊆ C.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab.symm, hac.symm]
  have hle : ({a, b, c} : Finset V).card ≤ (C.neighborFinset x).card := Finset.card_le_card hsub
  have hdeg : (C.neighborFinset x).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  omega

private lemma subsingleton_adj_edges_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {C : SimpleGraph V} [DecidableRel C.Adj] (hreg : C.IsRegularOfDegree 2)
    {p q : V} (hpq : C.Adj p q) :
    ({e' : Sym2 V | e' ∈ C.edgeSet ∧ p ∉ e' ∧ q ∉ e' ∧ ∃ y ∈ e', C.Adj p y}).Subsingleton := by
  intro e₁ he₁ e₂ he₂
  rcases he₁ with ⟨he₁C, hp1, hq1, y₁, hy₁e₁, hpy₁⟩
  rcases he₂ with ⟨he₂C, hp2, hq2, y₂, hy₂e₂, hpy₂⟩
  have hy₁_ne_q : y₁ ≠ q := fun h ↦ hq1 (h ▸ hy₁e₁)
  have hy₂_ne_q : y₂ ≠ q := fun h ↦ hq2 (h ▸ hy₂e₂)
  have hy_eq : y₁ = y₂ :=
    eq_of_mem_neighborFinset_of_deg_two hreg hpq hpy₁ hpy₂ hy₁_ne_q hy₂_ne_q
  subst hy_eq
  have hex_other : ∀ {e' : Sym2 V}, e' ∈ C.edgeSet → y₁ ∈ e' → p ∉ e' →
      ∃ z : V, e' = s(y₁, z) ∧ C.Adj y₁ z ∧ z ≠ p := by
    intro e' he'C hy₁e' hpe'
    induction e' using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he'C
    rw [Sym2.mem_iff] at hy₁e'
    rcases hy₁e' with rfl | rfl
    · refine ⟨b, rfl, he'C, fun h ↦ hpe' (h ▸ Sym2.mem_mk_right y₁ b)⟩
    · refine ⟨a, Sym2.eq_swap, he'C.symm, fun h ↦ hpe' (h ▸ Sym2.mem_mk_left a y₁)⟩
  obtain ⟨z₁, rfl, hyz₁, hz₁p⟩ := hex_other he₁C hy₁e₁ hp1
  obtain ⟨z₂, rfl, hyz₂, hz₂p⟩ := hex_other he₂C hy₂e₂ hp2
  have hz_eq : z₁ = z₂ :=
    eq_of_mem_neighborFinset_of_deg_two hreg hpy₁.symm hyz₁ hyz₂ hz₁p hz₂p
  rw [hz_eq]

private lemma ncard_formsC4_le_ncard_isImplantedC4Pair_add_two {V : Type*} [Fintype V]
    {G C : SimpleGraph V} [DecidableRel C.Adj] (hreg : C.IsRegularOfDegree 2)
    {E : Set (Sym2 V)} {e : Sym2 V} (heC : e ∈ C.edgeSet) (hEC : E ⊆ C.edgeSet) :
    {e' ∈ E | FormsC4 G e e'}.ncard ≤
      {e' ∈ E | IsImplantedC4Pair G C e e'}.ncard + 2 := by
  induction e using Sym2.ind with | _ u v =>
  have huv : C.Adj u v := C.mem_edgeSet.mp heC
  let Bu : Set (Sym2 V) :=
    {e' | e' ∈ C.edgeSet ∧ u ∉ e' ∧ v ∉ e' ∧ ∃ y ∈ e', C.Adj u y}
  let Bv : Set (Sym2 V) :=
    {e' | e' ∈ C.edgeSet ∧ v ∉ e' ∧ u ∉ e' ∧ ∃ y ∈ e', C.Adj v y}
  have hle1 : ∀ {S : Set (Sym2 V)}, S.Subsingleton → S.ncard ≤ 1 := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact (ncard_le_ncard (t := {x}) (fun y hy ↦ mem_singleton_iff.mpr (hS hy hx))
        (Set.toFinite _)).trans (by simp)
  have hBu : Bu.ncard ≤ 1 := hle1 (subsingleton_adj_edges_of_isRegularOfDegree_two hreg huv)
  have hBv : Bv.ncard ≤ 1 := hle1 (subsingleton_adj_edges_of_isRegularOfDegree_two hreg huv.symm)
  have hsub : {e' ∈ E | FormsC4 G s(u, v) e'} ⊆
      {e' ∈ E | IsImplantedC4Pair G C s(u, v) e'} ∪ (Bu ∪ Bv) := by
    intro e' ⟨he'E, hC4⟩
    by_cases himp : IsImplantedC4Pair G C s(u, v) e'
    · exact Or.inl ⟨he'E, himp⟩
    · refine Or.inr ?_
      have hnoC : ¬ ∀ x ∈ s(u, v), ∀ y ∈ e', ¬ C.Adj x y := fun hall ↦
        himp (isImplantedC4Pair_of_formsC4 heC (hEC he'E) hC4 hall)
      push Not at hnoC
      rcases hnoC with ⟨x, hxe, y, hye', hCxy⟩
      have hdisj : DisjointEdges s(u, v) e' := ((formsC4_def G s(u, v) e').mp hC4).2.2.1
      have hu_not : u ∉ e' := fun hu ↦
        (disjointEdges_iff.mp hdisj) u ⟨Sym2.mem_mk_left u v, hu⟩
      have hv_not : v ∉ e' := fun hv ↦
        (disjointEdges_iff.mp hdisj) v ⟨Sym2.mem_mk_right u v, hv⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact Or.inl ⟨hEC he'E, hu_not, hv_not, y, hye', hCxy⟩
      · exact Or.inr ⟨hEC he'E, hv_not, hu_not, y, hye', hCxy⟩
  have h1 := ncard_le_ncard hsub (Set.toFinite _)
  have h2 := ncard_union_le {e' ∈ E | IsImplantedC4Pair G C s(u, v) e'} (Bu ∪ Bv)
  have h3 := ncard_union_le Bu Bv
  omega

private lemma exists_edge_mem_sdiff_of_ne_hamiltonCycle {V : Type*} [Finite V]
    {C₁ C₂ : SimpleGraph V} (hC₁ : IsHamiltonCycleOn C₁) (hC₂ : IsHamiltonCycleOn C₂)
    (hne : C₂ ≠ C₁) : ∃ e ∈ C₂.edgeSet, e ∉ C₁.edgeSet := by
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hsub
  push Not at hsub
  have heq_set : C₂.edgeSet = C₁.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [hC₁.ncard_edgeSet, hC₂.ncard_edgeSet]
  exact hne (SimpleGraph.edgeSet_inj.mp heq_set)

end ImplantedCountHelpers

/-! ### Section 3: Good Edge-Set Collections and Step Lemmas -/

section GoodFamilySection

private def GoodFamily {V : Type*} [Fintype V] (G C₀ : SimpleGraph V) (S : Set V)
    (ζ η' : ℝ) (L t m : ℕ) : Prop :=
  t ≤ L ∧
  ∃ F : Fin (t + 1) → Set (Sym2 V),
    (⋃ j, F j) ⊆ C₀.edgeSet ∧
    Pairwise (fun j k ↦ Disjoint (F j) (F k)) ∧
    (∀ j : Fin (t + 1),
      (j.1 < L → ((F j).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * η')) ∧
      (j.1 = L → ((F j).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 - 6 * η') + 1)) ∧
    (∀ j : Fin (t + 1), j.1 < t →
      ((S \ manyC4SetVerts G ζ (F j)).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η')) ∧
    (t < L →
      (Fintype.card V : ℝ) ^ (1 - η') <
        ((S \ manyC4SetVerts G ζ (F (Fin.last t))).ncard : ℝ) ∧
      ((F (Fin.last t)).ncard : ℝ) * (Fintype.card V : ℝ) ^ (1 - 2 * η') ≤
        ((manyC4SetVerts G ζ (F (Fin.last t)) ∩ S).ncard : ℝ)) ∧
    (t = L →
      ((F (Fin.last t)).ncard : ℝ) * ((Fintype.card V : ℝ) ^ (1 - 4 * η') / 2) ≤
        (implantedC4InduceCount G C₀ (⋃ j, F j) : ℝ)) ∧
    (F (Fin.last t)).ncard = m

private lemma exists_goodFamily_base {V : Type*} [Fintype V] (G C₀ : SimpleGraph V) (S : Set V)
    {ζ η' : ℝ} {L : ℕ} (hL1 : 1 ≤ L) :
    ∃ t ≤ L, ∃ m, GoodFamily G C₀ S ζ η' L t m := by
  by_cases hS : (Fintype.card V : ℝ) ^ (1 - η') < (S.ncard : ℝ)
  · refine ⟨0, Nat.zero_le L, 0, Nat.zero_le L, fun _ ↦ ∅, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · simp
    · intro j k _
      exact disjoint_empty _
    · intro j
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp only [ncard_empty, Nat.cast_zero] <;> positivity
    · intro j hj
      omega
    · intro _
      simp [hS]
    · intro h0L
      omega
  · push Not at hS
    refine ⟨L, le_refl L, 0, le_refl L, fun _ ↦ ∅, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · simp
    · intro j k _
      exact disjoint_empty _
    · intro j
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp only [ncard_empty, Nat.cast_zero] <;> positivity
    · intro j _
      simpa using hS
    · intro hLL
      omega
    · intro _
      simp

private lemma goodFamily_le_card_sym2 {V : Type*} [Fintype V] {G C₀ : SimpleGraph V}
    {S : Set V} {ζ η' : ℝ} {L t m : ℕ} (h : GoodFamily G C₀ S ζ η' L t m) :
    m ≤ Fintype.card (Sym2 V) := by
  rcases h with ⟨_, F, _, _, _, _, _, _, hm⟩
  rw [← hm]
  exact (ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans
    (by rw [ncard_univ, Nat.card_eq_fintype_card])

private lemma ncard_iUnion_le_sum {ι α : Type*} [Fintype ι] [Finite α] (A : ι → Set α) :
    (⋃ i, A i).ncard ≤ ∑ i : ι, (A i).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsub : (⋃ i, A i) ⊆ ↑(Finset.univ.biUnion fun i : ι ↦ (A i).toFinset) := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, mem_toFinset.mpr hxi⟩
  calc
    (⋃ i, A i).ncard
        ≤ (↑(Finset.univ.biUnion fun i : ι ↦ (A i).toFinset) : Set α).ncard :=
      ncard_le_ncard hsub (Set.toFinite _)
    _ = (Finset.univ.biUnion fun i : ι ↦ (A i).toFinset).card := ncard_coe_finset _
    _ ≤ ∑ i : ι, (A i).toFinset.card := Finset.card_biUnion_le
    _ = ∑ i : ι, (A i).ncard := Finset.sum_congr rfl fun i _ ↦ (ncard_eq_toFinset_card' _).symm

private lemma goodFamily_ncard_iUnion_le {V : Type*} [Fintype V] {η' : ℝ}
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 10)
    {L t : ℕ} (htL : t ≤ L) (hL_ub : (L : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - 3 * η'))
    (hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ))
    {F : Fin (t + 1) → Set (Sym2 V)}
    (hsize : ∀ j : Fin (t + 1),
      (j.1 < L → ((F j).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * η')) ∧
      (j.1 = L → ((F j).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 - 6 * η') + 1)) :
    ((⋃ j, F j).ncard : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - η') := by
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsum_le : ((⋃ j, F j).ncard : ℝ) ≤ ∑ j : Fin (t + 1), ((F j).ncard : ℝ) := by
    exact_mod_cast ncard_iUnion_le_sum F
  have hL_prod : (L : ℝ) * (n : ℝ) ^ (2 * η') ≤ (n : ℝ) ^ (1 - η') := by
    calc
      (L : ℝ) * (n : ℝ) ^ (2 * η')
          ≤ (n : ℝ) ^ (1 - 3 * η') * (n : ℝ) ^ (2 * η') :=
        mul_le_mul_of_nonneg_right hL_ub (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 - η') := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - η') := Real.one_le_rpow hn1 (by linarith)
  have h6_le : (n : ℝ) ^ (1 - 6 * η') ≤ (n : ℝ) ^ (1 - η') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  by_cases hlt : t < L
  · have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlt
    calc
      ((⋃ j, F j).ncard : ℝ)
          ≤ ∑ j : Fin (t + 1), ((F j).ncard : ℝ) := hsum_le
      _ ≤ ∑ _j : Fin (t + 1), (n : ℝ) ^ (2 * η') :=
        Finset.sum_le_sum fun j _ ↦ (hsize j).1 (by omega)
      _ = ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * η') := by simp
      _ ≤ (L : ℝ) * (n : ℝ) ^ (2 * η') :=
        mul_le_mul_of_nonneg_right ht1_le (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (1 - η') := hL_prod
      _ ≤ 4 * (n : ℝ) ^ (1 - η') := by linarith
  · have ht_eq : t = L := by omega
    subst ht_eq
    have hsplit : ∑ j : Fin (t + 1), ((F j).ncard : ℝ) =
        (∑ j : Fin t, ((F j.castSucc).ncard : ℝ)) + ((F (Fin.last t)).ncard : ℝ) :=
      Fin.sum_univ_castSucc (fun j : Fin (t + 1) ↦ ((F j).ncard : ℝ))
    have hfirst : ∑ j : Fin t, ((F j.castSucc).ncard : ℝ) ≤ (n : ℝ) ^ (1 - η') := by
      calc
        ∑ j : Fin t, ((F j.castSucc).ncard : ℝ)
            ≤ ∑ _j : Fin t, (n : ℝ) ^ (2 * η') :=
          Finset.sum_le_sum fun j _ ↦ (hsize j.castSucc).1 j.isLt
        _ = (t : ℝ) * (n : ℝ) ^ (2 * η') := by simp
        _ ≤ (n : ℝ) ^ (1 - η') := hL_prod
    have hlast : ((F (Fin.last t)).ncard : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 6 * η') + 1 :=
      (hsize (Fin.last t)).2 rfl
    linarith

private lemma goodFamily_improve_eq {V : Type*} [Fintype V] {G C' C'' : SimpleGraph V}
    {S : Set V} {ζ η' : ℝ} {L m : ℕ} {F : Fin (L + 1) → Set (Sym2 V)} {e : Sym2 V}
    (hregC'' : IsHamiltonCycleOn C'')
    (hsubC' : (⋃ j, F j) ⊆ C'.edgeSet)
    (hsubC'' : (⋃ j, F j) ⊆ C''.edgeSet)
    (hadj_eq : ∀ u ∈ edgeVerts (⋃ j, F j), ∀ v ∈ edgeVerts (⋃ j, F j),
      C'.Adj u v ↔ C''.Adj u v)
    (hdisj : Pairwise (fun j k ↦ Disjoint (F j) (F k)))
    (hsize : ∀ j : Fin (L + 1),
      (j.1 < L → ((F j).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * η')) ∧
      (j.1 = L → ((F j).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 - 6 * η') + 1))
    (hfull : ∀ j : Fin (L + 1), j.1 < L →
      ((S \ manyC4SetVerts G ζ (F j)).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η'))
    (hc4_old : ((F (Fin.last L)).ncard : ℝ) * ((Fintype.card V : ℝ) ^ (1 - 4 * η') / 2) ≤
      (implantedC4InduceCount G C' (⋃ j, F j) : ℝ))
    (hm : (F (Fin.last L)).ncard = m)
    (hlt_C' : ((implantedC4Graph G C').edgeSet.ncard : ℝ) <
      (Fintype.card V : ℝ) ^ (2 - 10 * η'))
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hpow4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - 4 * η'))
    (heC'' : e ∈ C''.edgeSet) (he_not_C' : e ∉ C'.edgeSet)
    (he_forms : (Fintype.card V : ℝ) ^ (1 - 4 * η') ≤
      (({e' ∈ ⋃ j : Fin L, F j.castSucc | FormsC4 G e e'}).ncard : ℝ)) :
    GoodFamily G C'' S ζ η' L L (m + 1) := by
  classical
  let n : ℕ := Fintype.card V
  let E_i : Set (Sym2 V) := ⋃ j, F j
  have he_not_Ei : e ∉ E_i := fun h ↦ he_not_C' (hsubC' h)
  let F' : Fin (L + 1) → Set (Sym2 V) :=
    fun j ↦ if j = Fin.last L then insert e (F (Fin.last L)) else F j
  have hUnion' : (⋃ j, F' j) = insert e E_i := by
    ext x
    simp only [mem_iUnion, mem_insert_iff, E_i]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjl : j = Fin.last L
      · simp only [F', hjl, ↓reduceIte, mem_insert_iff] at hj
        rcases hj with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨Fin.last L, hx⟩
      · simp only [F', hjl, ↓reduceIte] at hj
        exact Or.inr ⟨j, hj⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨Fin.last L, by simp [F']⟩
      · refine ⟨j, ?_⟩
        by_cases hjl : j = Fin.last L
        · subst hjl
          simp [F', hj]
        · simp [F', hjl, hj]
  have hcard_last : (F' (Fin.last L)).ncard = m + 1 := by
    have he_not_last : e ∉ F (Fin.last L) := fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨Fin.last L, h⟩)
    simp only [F', ↓reduceIte]
    rw [ncard_insert_of_notMem he_not_last (Set.toFinite _), hm]
  have hm_lt : (m : ℝ) < 2 * (n : ℝ) ^ (1 - 6 * η') := by
    have hmono : implantedC4InduceCount G C' E_i ≤ (implantedC4Graph G C').edgeSet.ncard := by
      rw [← implantedC4InduceCount_edgeSet]
      exact implantedC4InduceCount_mono hsubC'
    have hlt_ind : (implantedC4InduceCount G C' E_i : ℝ) < (n : ℝ) ^ (2 - 10 * η') :=
      lt_of_le_of_lt (by exact_mod_cast hmono) hlt_C'
    have hprod_lt : (m : ℝ) * ((n : ℝ) ^ (1 - 4 * η') / 2) <
        (2 * (n : ℝ) ^ (1 - 6 * η')) * ((n : ℝ) ^ (1 - 4 * η') / 2) := by
      have hrhs : (2 * (n : ℝ) ^ (1 - 6 * η')) * ((n : ℝ) ^ (1 - 4 * η') / 2) =
          (n : ℝ) ^ (2 - 10 * η') := by
        calc
          (2 * (n : ℝ) ^ (1 - 6 * η')) * ((n : ℝ) ^ (1 - 4 * η') / 2)
              = (n : ℝ) ^ (1 - 6 * η') * (n : ℝ) ^ (1 - 4 * η') := by ring
          _ = (n : ℝ) ^ (2 - 10 * η') := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
      rw [hm] at hc4_old
      linarith
    have hhalf_pos : (0 : ℝ) < (n : ℝ) ^ (1 - 4 * η') / 2 := by positivity
    exact lt_of_mul_lt_mul_right hprod_lt hhalf_pos.le
  refine ⟨le_refl L, F', ?_, ?_, ?_, ?_, fun h ↦ absurd h (lt_irrefl L), ?_, hcard_last⟩
  · rw [hUnion']
    exact insert_subset heC'' hsubC''
  · intro j k hjk
    by_cases hjl : j = Fin.last L
    · subst hjl
      have hkl : k ≠ Fin.last L := hjk.symm
      simp only [F', ↓reduceIte, hkl]
      rw [disjoint_insert_left]
      exact ⟨fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨k, h⟩), hdisj hjk⟩
    · by_cases hkl : k = Fin.last L
      · subst hkl
        simp only [F', hjl, ↓reduceIte]
        rw [disjoint_insert_right]
        exact ⟨fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨j, h⟩), hdisj hjk⟩
      · simp only [F', hjl, hkl, ↓reduceIte]
        exact hdisj hjk
  · intro j
    by_cases hjl : j = Fin.last L
    · subst hjl
      refine ⟨fun hlt ↦ by simp at hlt, fun _ ↦ ?_⟩
      rw [hcard_last]
      push_cast
      linarith
    · simp only [F', hjl, ↓reduceIte]
      exact hsize j
  · intro j hj
    have hjl : j ≠ Fin.last L := fun h ↦ by simp [h] at hj
    simp only [F', hjl, ↓reduceIte]
    exact hfull j hj
  · intro _
    rw [hUnion', hcard_last]
    have hcongr : implantedC4InduceCount G C' E_i = implantedC4InduceCount G C'' E_i :=
      implantedC4InduceCount_congr_of_adj_on_edgeVerts hsubC' hsubC'' hadj_eq
    have hins : implantedC4InduceCount G C'' E_i +
        {e' ∈ E_i | IsImplantedC4Pair G C'' e e'}.ncard ≤
        implantedC4InduceCount G C'' (insert e E_i) :=
      implantedC4InduceCount_insert_ge he_not_Ei
    have hreg2 : C''.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hregC'').2
    have himp_sub : {e' ∈ E_i | FormsC4 G e e'}.ncard ≤
        {e' ∈ E_i | IsImplantedC4Pair G C'' e e'}.ncard + 2 :=
      ncard_formsC4_le_ncard_isImplantedC4Pair_add_two hreg2 heC'' hsubC''
    have htrunc_sub : {e' ∈ ⋃ j : Fin L, F j.castSucc | FormsC4 G e e'} ⊆
        {e' ∈ E_i | FormsC4 G e e'} := by
      rintro e' ⟨he', hC4⟩
      rcases mem_iUnion.mp he' with ⟨j, hj⟩
      exact ⟨mem_iUnion.mpr ⟨j.castSucc, hj⟩, hC4⟩
    have hforms_Ei : (n : ℝ) ^ (1 - 4 * η') ≤ ({e' ∈ E_i | FormsC4 G e e'}.ncard : ℝ) :=
      he_forms.trans (by exact_mod_cast ncard_le_ncard htrunc_sub (Set.toFinite _))
    have himp_ge : (n : ℝ) ^ (1 - 4 * η') / 2 ≤
        ({e' ∈ E_i | IsImplantedC4Pair G C'' e e'}.ncard : ℝ) := by
      have hreal : ({e' ∈ E_i | FormsC4 G e e'}.ncard : ℝ) ≤
          ({e' ∈ E_i | IsImplantedC4Pair G C'' e e'}.ncard : ℝ) + 2 := by
        exact_mod_cast himp_sub
      linarith
    have hins_real : (implantedC4InduceCount G C'' E_i : ℝ) +
        ({e' ∈ E_i | IsImplantedC4Pair G C'' e e'}.ncard : ℝ) ≤
        (implantedC4InduceCount G C'' (insert e E_i) : ℝ) := by
      exact_mod_cast hins
    rw [hm, hcongr] at hc4_old
    push_cast
    linarith

private lemma goodFamily_improve_lt {V : Type*} [Fintype V] {G C' C'' : SimpleGraph V}
    {S : Set V} {ζ η' : ℝ} {L t m : ℕ} {F : Fin (t + 1) → Set (Sym2 V)} {e : Sym2 V}
    (htL : t < L) (hη'0 : 0 < η') (hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ))
    (hsubC' : (⋃ j, F j) ⊆ C'.edgeSet)
    (hsubC'' : (⋃ j, F j) ⊆ C''.edgeSet)
    (hdisj : Pairwise (fun j k ↦ Disjoint (F j) (F k)))
    (hsize : ∀ j : Fin (t + 1),
      (j.1 < L → ((F j).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * η')) ∧
      (j.1 = L → ((F j).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 - 6 * η') + 1))
    (hfull : ∀ j : Fin (t + 1), j.1 < t →
      ((S \ manyC4SetVerts G ζ (F j)).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η'))
    (hrem_gt : (Fintype.card V : ℝ) ^ (1 - η') <
      ((S \ manyC4SetVerts G ζ (F (Fin.last t))).ncard : ℝ))
    (hcov_old : ((F (Fin.last t)).ncard : ℝ) * (Fintype.card V : ℝ) ^ (1 - 2 * η') ≤
      ((manyC4SetVerts G ζ (F (Fin.last t)) ∩ S).ncard : ℝ))
    (hm : (F (Fin.last t)).ncard = m)
    (heC'' : e ∈ C''.edgeSet) (he_not_C' : e ∉ C'.edgeSet)
    (he_cov : (Fintype.card V : ℝ) ^ (1 - 2 * η') ≤
      ((manyC4Verts G ζ e ∩ (S \ manyC4SetVerts G ζ (F (Fin.last t)))).ncard : ℝ)) :
    GoodFamily G C'' S ζ η' L (t + 1) 0 ∨ GoodFamily G C'' S ζ η' L t (m + 1) := by
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let E_i : Set (Sym2 V) := ⋃ j, F j
  have he_not_Ei : e ∉ E_i := fun h ↦ he_not_C' (hsubC' h)
  let F' : Fin (t + 1) → Set (Sym2 V) :=
    fun j ↦ if j = Fin.last t then insert e (F (Fin.last t)) else F j
  have hUnion' : (⋃ j, F' j) = insert e E_i := by
    ext x
    simp only [mem_iUnion, mem_insert_iff, E_i]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjt : j = Fin.last t
      · simp only [F', hjt, ↓reduceIte, mem_insert_iff] at hj
        rcases hj with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨Fin.last t, hx⟩
      · simp only [F', hjt, ↓reduceIte] at hj
        exact Or.inr ⟨j, hj⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨Fin.last t, by simp [F']⟩
      · refine ⟨j, ?_⟩
        by_cases hjt : j = Fin.last t
        · subst hjt
          simp [F', hj]
        · simp [F', hjt, hj]
  have hcard_last : (F' (Fin.last t)).ncard = m + 1 := by
    have he_not_last : e ∉ F (Fin.last t) := fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨Fin.last t, h⟩)
    simp only [F', ↓reduceIte]
    rw [ncard_insert_of_notMem he_not_last (Set.toFinite _), hm]
  have hdisj' : Pairwise (fun j k ↦ Disjoint (F' j) (F' k)) := by
    intro j k hjk
    by_cases hjt : j = Fin.last t
    · subst hjt
      have hkt : k ≠ Fin.last t := hjk.symm
      simp only [F', ↓reduceIte, hkt]
      rw [disjoint_insert_left]
      exact ⟨fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨k, h⟩), hdisj hjk⟩
    · by_cases hkt : k = Fin.last t
      · subst hkt
        simp only [F', hjt, ↓reduceIte]
        rw [disjoint_insert_right]
        exact ⟨fun h ↦ he_not_Ei (mem_iUnion.mpr ⟨j, h⟩), hdisj hjk⟩
      · simp only [F', hjt, hkt, ↓reduceIte]
        exact hdisj hjk
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * η') := by
    let M0 : Set V := manyC4SetVerts G ζ (F (Fin.last t))
    have hdisj_M : Disjoint (M0 ∩ S) (S \ M0) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      exact hv2.2 hv1.1
    have hunion_M : (M0 ∩ S) ∪ (S \ M0) = S := by
      ext v
      simp only [mem_union, mem_inter_iff, mem_sdiff]
      tauto
    have hcard_sum : (M0 ∩ S).ncard + (S \ M0).ncard = S.ncard := by
      rw [← ncard_union_eq hdisj_M (Set.toFinite _) (Set.toFinite _), hunion_M]
    have hS_le_n : S.ncard ≤ n :=
      (ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans
        (by rw [ncard_univ, Nat.card_eq_fintype_card])
    have hreal_sum : ((M0 ∩ S).ncard : ℝ) + ((S \ M0).ncard : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hcard_sum.le.trans hS_le_n
    have hpow_le : (n : ℝ) ^ (1 - 2 * η') ≤ (n : ℝ) ^ (1 - η') :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hprod_lt : ((m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - 2 * η') ≤
        (n : ℝ) ^ (2 * η') * (n : ℝ) ^ (1 - 2 * η') := by
      have hrhs : (n : ℝ) ^ (2 * η') * (n : ℝ) ^ (1 - 2 * η') = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        simp [add_sub_cancel]
      rw [hrhs]
      rw [hm] at hcov_old
      push_cast
      linarith
    exact le_of_mul_le_mul_right hprod_lt (Real.rpow_pos_of_pos hn_pos _)
  by_cases hcover_done :
      ((S \ manyC4SetVerts G ζ (F' (Fin.last t))).ncard : ℝ) ≤ (n : ℝ) ^ (1 - η')
  · left
    let F'' : Fin (t + 2) → Set (Sym2 V) :=
      fun j ↦ if h : j.1 < t + 1 then F' ⟨j.1, h⟩ else ∅
    have hUnion'' : (⋃ j, F'' j) = ⋃ j, F' j := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        by_cases h : j.1 < t + 1
        · simp only [F'', h, ↓reduceDIte] at hj
          exact ⟨⟨j.1, h⟩, hj⟩
        · simp only [F'', h, ↓reduceDIte, mem_empty_iff_false] at hj
      · rintro ⟨j, hj⟩
        refine ⟨j.castSucc, ?_⟩
        simp only [F'', Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
        exact hj
    have hlast'' : F'' (Fin.last (t + 1)) = ∅ := by
      have hnot : ¬ (Fin.last (t + 1)).1 < t + 1 := by simp
      simp only [F'', hnot, ↓reduceDIte]
    refine ⟨htL, F'', ?_, ?_, ?_, ?_, ?_, ?_, by simp [hlast'']⟩
    · rw [hUnion'', hUnion']
      exact insert_subset heC'' hsubC''
    · intro j k hjk
      by_cases hj : j.1 < t + 1
      · by_cases hk : k.1 < t + 1
        · simp only [F'', hj, hk, ↓reduceDIte]
          exact hdisj' (fun heq ↦ hjk (Fin.ext (Fin.mk.inj heq)))
        · simp only [F'', hj, hk, ↓reduceDIte]
          exact disjoint_empty _
      · simp only [F'', hj, ↓reduceDIte]
        exact empty_disjoint _
    · intro j
      by_cases hj : j.1 < t + 1
      · simp only [F'', hj, ↓reduceDIte]
        have hj_ltL : j.1 < L := by omega
        refine ⟨fun _ ↦ ?_, fun hEq ↦ by omega⟩
        by_cases hjt : (⟨j.1, hj⟩ : Fin (t + 1)) = Fin.last t
        · rw [hjt, hcard_last]
          exact hm1_le
        · simp only [F', hjt, ↓reduceIte]
          exact (hsize ⟨j.1, hj⟩).1 hj_ltL
      · simp only [F'', hj, ↓reduceDIte, ncard_empty, Nat.cast_zero]
        exact ⟨fun _ ↦ by positivity, fun _ ↦ by positivity⟩
    · intro j hj
      simp only [F'', hj, ↓reduceDIte]
      by_cases hjt : j.1 = t
      · have hfin : (⟨j.1, hj⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hjt
        rw [hfin]
        exact hcover_done
      · have hfin_ne : (⟨j.1, hj⟩ : Fin (t + 1)) ≠ Fin.last t := fun h ↦ hjt (congrArg Fin.val h)
        simp only [F', hfin_ne, ↓reduceIte]
        exact hfull ⟨j.1, hj⟩ (by change j.1 < t; omega)
    · intro _
      rw [hlast'', manyC4SetVerts_empty, sdiff_empty, ncard_empty]
      have hS_ge : ((S \ manyC4SetVerts G ζ (F (Fin.last t))).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast ncard_le_ncard sdiff_subset (Set.toFinite _)
      refine ⟨lt_of_lt_of_le hrem_gt hS_ge, ?_⟩
      simp
    · intro _
      rw [hlast'', ncard_empty]
      simp
  · right
    push Not at hcover_done
    refine ⟨htL.le, F', ?_, hdisj', ?_, ?_, ?_, fun h ↦ by omega, hcard_last⟩
    · rw [hUnion']
      exact insert_subset heC'' hsubC''
    · intro j
      have hjL : j.1 < L := by omega
      refine ⟨fun _ ↦ ?_, fun hEq ↦ by omega⟩
      by_cases hjt : j = Fin.last t
      · rw [hjt, hcard_last]
        exact hm1_le
      · simp only [F', hjt, ↓reduceIte]
        exact (hsize j).1 hjL
    · intro j hj
      have hjt : j ≠ Fin.last t := fun h ↦ by simp [h] at hj
      simp only [F', hjt, ↓reduceIte]
      exact hfull j hj
    · intro _
      refine ⟨hcover_done, ?_⟩
      rw [hcard_last]
      let M0 : Set V := manyC4SetVerts G ζ (F (Fin.last t))
      have hM' : manyC4SetVerts G ζ (F' (Fin.last t)) = manyC4Verts G ζ e ∪ M0 := by
        simp only [F', ↓reduceIte]
        exact manyC4SetVerts_insert G ζ e (F (Fin.last t))
      have hdisj_add : Disjoint (M0 ∩ S) (manyC4Verts G ζ e ∩ (S \ M0)) := by
        rw [Set.disjoint_left]
        intro v hv1 hv2
        exact hv2.2.2 hv1.1
      have hsub_add : (M0 ∩ S) ∪ (manyC4Verts G ζ e ∩ (S \ M0)) ⊆
          manyC4SetVerts G ζ (F' (Fin.last t)) ∩ S := by
        rw [hM']
        rintro v (⟨hvM, hvS⟩ | ⟨hve, hvS, _⟩)
        · exact ⟨Or.inr hvM, hvS⟩
        · exact ⟨Or.inl hve, hvS⟩
      have hnc_add : (M0 ∩ S).ncard + (manyC4Verts G ζ e ∩ (S \ M0)).ncard ≤
          (manyC4SetVerts G ζ (F' (Fin.last t)) ∩ S).ncard := by
        rw [← ncard_union_eq hdisj_add (Set.toFinite _) (Set.toFinite _)]
        exact ncard_le_ncard hsub_add (Set.toFinite _)
      have hreal_add : ((M0 ∩ S).ncard : ℝ) + ((manyC4Verts G ζ e ∩ (S \ M0)).ncard : ℝ) ≤
          ((manyC4SetVerts G ζ (F' (Fin.last t)) ∩ S).ncard : ℝ) := by
        exact_mod_cast hnc_add
      rw [hm] at hcov_old
      push_cast
      linarith

end GoodFamilySection

/-! ### Section 4: Hamilton Cycles with Many Implanted $4$-Cycles -/

section MainStageLemma

/-- For `0 < η ≤ 1`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀` and every sufficiently
large `n`-vertex graph `G` with all degrees at least `n ^ (1 - ε)`, given a Hamilton cycle `C`
of `G` and `E₀ ⊆ E(C)` with `|E₀| ≤ n ^ (1 - η)`, there exists a Hamilton cycle `C'` of `G` with
`E₀ ⊆ E(C')` and `e(H_{C'}) ≥ n ^ (2 - η)`. -/
theorem exists_hamiltonCycle_many_implantedC4 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G C : SimpleGraph V) (E₀ : Set (Sym2 V)),
        n₀ ≤ Fintype.card V →
        (∀ v : V, (Fintype.card V : ℝ) ^ (1 - ε) ≤ ((G.neighborSet v).ncard : ℝ)) →
        IsHamiltonCycle G C →
        E₀ ⊆ C.edgeSet →
        (E₀.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η) →
        ∃ C' : SimpleGraph V,
          IsHamiltonCycle G C' ∧
          E₀ ⊆ C'.edgeSet ∧
          (Fintype.card V : ℝ) ^ (2 - η) ≤ ((implantedC4Graph G C').edgeSet.ncard : ℝ) := by
  let η' : ℝ := η / 10
  let ζ : ℝ := η' / 10
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 / 10 := by dsimp only [η']; linarith
  have hζ0 : 0 < ζ := by positivity
  have hζ_half : ζ < 1 / 2 := by dsimp only [ζ, η']; linarith
  have hζη'_half : ζ ≤ η' / 2 := by dsimp only [ζ]; linarith
  have hζη'_lt : ζ < η' := by dsimp only [ζ]; linarith
  have hη'_half : η' < 1 / 2 := by linarith
  have hη'_quarter : η' < 1 / 4 := by linarith
  obtain ⟨ε₀, hε₀_pos, hpart⟩ := graph_pair_common_neighbor_partition ζ hζ0 hζ_half
  obtain ⟨n_cov, hn_cov⟩ := exists_subgraph_cover_manyC4 ζ η' hζ0 hζη'_half hη'_half
  obtain ⟨n_cls, hn_cls⟩ := exists_subgraph_close_manyC4 ζ η' hζ0 hζη'_lt hη'_quarter
  obtain ⟨n_thm, hn_thm⟩ := thomassen_preserve_edges_adj
  obtain ⟨n_asy, hn_asy1, hn_asy⟩ := exists_stage_thresholds hη'0 hη'1 (rfl : ζ = η' / 10)
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε_le ↦ ?_⟩
  obtain ⟨n_part, hn_part⟩ := hpart ε hε0 hε_le
  let n₀ : ℕ := max n_part (max n_cov (max n_cls (max n_thm n_asy)))
  refine ⟨n₀, fun {V} _ G C E₀ hn hdeg hC hE₀C hE₀_card ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hnn_part : n_part ≤ n := (le_max_left _ _).trans hn
  have hnn_cov : n_cov ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnn_cls : n_cls ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnn_thm : n_thm ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hnn_asy : n_asy ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hn1_nat : 1 ≤ n := hn_asy1.trans hnn_asy
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hL1, hL_lb, hpow4, hB'_ub, hB'_lt_n, hdeg_gap⟩ := hn_asy n hnn_asy
  let L : ℕ := Nat.floor ((n : ℝ) ^ (1 - 3 * η'))
  have hL_ub : (L : ℝ) ≤ (n : ℝ) ^ (1 - 3 * η') :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  obtain ⟨s, hs1, hs_ub, P, _hP_disj, hP_union, hP_common⟩ := hn_part G hnn_part hdeg
  let tVal (C₀ : SimpleGraph V) (i : Fin s) : ℕ :=
    Nat.findGreatest (fun t ↦ ∃ m, GoodFamily G C₀ (P i) ζ η' L t m) L
  let mVal (C₀ : SimpleGraph V) (i : Fin s) : ℕ :=
    Nat.findGreatest (fun m ↦ GoodFamily G C₀ (P i) ζ η' L (tVal C₀ i) m)
      (Fintype.card (Sym2 V))
  have htVal_le : ∀ C₀ i, tVal C₀ i ≤ L := fun C₀ i ↦ Nat.findGreatest_le L
  have htVal_ge : ∀ C₀ i t m, GoodFamily G C₀ (P i) ζ η' L t m → t ≤ tVal C₀ i :=
    fun C₀ i t m hgf ↦ Nat.le_findGreatest hgf.1 ⟨m, hgf⟩
  have hmVal_spec : ∀ C₀ i, GoodFamily G C₀ (P i) ζ η' L (tVal C₀ i) (mVal C₀ i) := by
    intro C₀ i
    obtain ⟨t₀, ht₀L, m₀, hgf₀⟩ := exists_goodFamily_base G C₀ (P i) hL1
    have ht_ex : ∃ m, GoodFamily G C₀ (P i) ζ η' L (tVal C₀ i) m :=
      Nat.findGreatest_spec (P := fun t ↦ ∃ m, GoodFamily G C₀ (P i) ζ η' L t m)
        (m := t₀) ht₀L ⟨m₀, hgf₀⟩
    rcases ht_ex with ⟨m₁, hgf₁⟩
    exact Nat.findGreatest_spec
      (P := fun m ↦ GoodFamily G C₀ (P i) ζ η' L (tVal C₀ i) m)
      (goodFamily_le_card_sym2 hgf₁) hgf₁
  have hmVal_ge : ∀ C₀ i m, GoodFamily G C₀ (P i) ζ η' L (tVal C₀ i) m → m ≤ mVal C₀ i :=
    fun C₀ i m hgf ↦ Nat.le_findGreatest (goodFamily_le_card_sym2 hgf) hgf
  have hmVal_le : ∀ C₀ i, mVal C₀ i ≤ Fintype.card (Sym2 V) :=
    fun C₀ i ↦ Nat.findGreatest_le (Fintype.card (Sym2 V))
  let Mmax : ℕ := s * Fintype.card (Sym2 V) + 1
  let score (C₀ : SimpleGraph V) : ℕ :=
    (∑ i : Fin s, tVal C₀ i) * Mmax + ∑ i : Fin s, mVal C₀ i
  have hsum_m_lt : ∀ C₀, ∑ i : Fin s, mVal C₀ i < Mmax := by
    intro C₀
    have hle : ∑ i : Fin s, mVal C₀ i ≤ s * Fintype.card (Sym2 V) := by
      calc
        ∑ i : Fin s, mVal C₀ i ≤ ∑ _i : Fin s, Fintype.card (Sym2 V) :=
          Finset.sum_le_sum fun i _ ↦ hmVal_le C₀ i
        _ = s * Fintype.card (Sym2 V) := by simp
    omega
  let ℋ : Finset (SimpleGraph V) :=
    Finset.univ.filter fun C₀ ↦ IsHamiltonCycle G C₀ ∧ E₀ ⊆ C₀.edgeSet
  have hC_mem : C ∈ ℋ := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hE₀C⟩
  obtain ⟨C', hC'_mem, hC'_max⟩ := Finset.exists_max_image ℋ score ⟨C, hC_mem⟩
  have hC'_hc : IsHamiltonCycle G C' := (Finset.mem_filter.mp hC'_mem).2.1
  have hC'_E₀ : E₀ ⊆ C'.edgeSet := (Finset.mem_filter.mp hC'_mem).2.2
  refine ⟨C', hC'_hc, hC'_E₀, ?_⟩
  by_contra hlt_C'
  push Not at hlt_C'
  have hlt_C'10 : ((implantedC4Graph G C').edgeSet.ncard : ℝ) < (n : ℝ) ^ (2 - 10 * η') := by
    have h10 : 10 * η' = η := by dsimp only [η']; ring
    rwa [h10]
  have hF_ex : ∀ i : Fin s,
      ∃ F : Fin (tVal C' i + 1) → Set (Sym2 V),
        (⋃ j, F j) ⊆ C'.edgeSet ∧
        Pairwise (fun j k ↦ Disjoint (F j) (F k)) ∧
        (∀ j : Fin (tVal C' i + 1),
          (j.1 < L → ((F j).ncard : ℝ) ≤ (n : ℝ) ^ (2 * η')) ∧
          (j.1 = L → ((F j).ncard : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 6 * η') + 1)) ∧
        (∀ j : Fin (tVal C' i + 1), j.1 < tVal C' i →
          ((P i \ manyC4SetVerts G ζ (F j)).ncard : ℝ) ≤ (n : ℝ) ^ (1 - η')) ∧
        (tVal C' i < L →
          (n : ℝ) ^ (1 - η') <
            ((P i \ manyC4SetVerts G ζ (F (Fin.last (tVal C' i)))).ncard : ℝ) ∧
          ((F (Fin.last (tVal C' i))).ncard : ℝ) * (n : ℝ) ^ (1 - 2 * η') ≤
            ((manyC4SetVerts G ζ (F (Fin.last (tVal C' i))) ∩ P i).ncard : ℝ)) ∧
        (tVal C' i = L →
          ((F (Fin.last (tVal C' i))).ncard : ℝ) * ((n : ℝ) ^ (1 - 4 * η') / 2) ≤
            (implantedC4InduceCount G C' (⋃ j, F j) : ℝ)) ∧
        (F (Fin.last (tVal C' i))).ncard = mVal C' i :=
    fun i ↦ (hmVal_spec C' i).2
  choose F hF_sub hF_disj hF_size hF_full hF_lt hF_eq hF_card using hF_ex
  let E_i : Fin s → Set (Sym2 V) := fun i ↦ ⋃ j, F i j
  let E : Set (Sym2 V) := E₀ ∪ ⋃ i : Fin s, E_i i
  have hEC' : E ⊆ C'.edgeSet := by
    refine union_subset hC'_E₀ ?_
    exact iUnion_subset fun i ↦ hF_sub i
  have hGi_ex : ∀ i : Fin s,
      ∃ G_i : SimpleGraph V, ∃ B_i : Set V,
        G_i ≤ G ∧
        (B_i.ncard : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η') ∧
        (∀ v ∈ P i \ B_i, (n : ℝ) ^ (1 - 2 * ζ) ≤ ((G_i.neighborSet v).ncard : ℝ)) ∧
        (tVal C' i < L → ∀ e ∈ G_i.edgeSet,
          (n : ℝ) ^ (1 - 2 * η') ≤
            ((manyC4Verts G ζ e ∩ (P i \ manyC4SetVerts G ζ (F i (Fin.last (tVal C' i))))).ncard :
              ℝ)) ∧
        (∀ htiL : tVal C' i = L, ∀ e ∈ G_i.edgeSet,
          (n : ℝ) ^ (1 - 4 * η') ≤
            (({e' ∈ ⋃ j : Fin L, F i ⟨j.1, by omega⟩ | FormsC4 G e e'}).ncard : ℝ)) := by
    intro i
    by_cases hti : tVal C' i < L
    · have hrem := (hF_lt i hti).1
      obtain ⟨G_i, hGiG, hGi_deg, hGi_cov⟩ :=
        hn_cov G (P i) (P i \ manyC4SetVerts G ζ (F i (Fin.last (tVal C' i))))
          hnn_cov sdiff_subset hrem.le (hP_common i)
      refine ⟨G_i, ∅, hGiG, by simp only [ncard_empty, CharP.cast_eq_zero]; positivity, ?_,
        fun _ ↦ hGi_cov, fun h ↦ by omega⟩
      intro v hv
      exact hGi_deg v hv.1
    · have hti_eq : tVal C' i = L := by
        have hle := htVal_le C' i
        omega
      let Ftrunc : Fin L → Set (Sym2 V) := fun j ↦ F i ⟨j.1, by omega⟩
      have hFtrunc_G : ∀ j : Fin L, Ftrunc j ⊆ G.edgeSet := by
        intro j
        exact (subset_iUnion (F i) ⟨j.1, by omega⟩).trans
          ((hF_sub i).trans (edgeSet_mono hC'_hc.le))
      have hFtrunc_disj : Pairwise (fun j k ↦ Disjoint (Ftrunc j) (Ftrunc k)) := by
        intro j k hjk
        exact hF_disj i (fun heq ↦ hjk (Fin.ext (Fin.mk.inj heq)))
      have hFtrunc_full : ∀ j : Fin L,
          ((P i \ manyC4SetVerts G ζ (Ftrunc j)).ncard : ℝ) ≤ (n : ℝ) ^ (1 - η') :=
        fun j ↦ hF_full i ⟨j.1, by omega⟩ (by change j.1 < tVal C' i; omega)
      obtain ⟨G_i, B_i, hGiG, _, hBi_card, hGi_deg, hGi_cls⟩ :=
        hn_cls G (P i) Ftrunc hnn_cls hL_lb hFtrunc_G hFtrunc_disj hFtrunc_full
      exact ⟨G_i, B_i, hGiG, hBi_card, hGi_deg, fun h ↦ by omega, fun _ ↦ hGi_cls⟩
  choose G_i B_i hGi_le hBi_card hGi_deg hGi_cov hGi_cls using hGi_ex
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ i : Fin s, (G_i i).Adj u v
      symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
      loopless := ⟨fun v ⟨i, h⟩ ↦ (G_i i).loopless.irrefl v h⟩ }
  have hG'G : G' ≤ G := fun _ _ ⟨i, h⟩ ↦ hGi_le i h
  let B : Set V := ⋃ i : Fin s, B_i i
  let B' : Set V := B ∪ edgeVerts E
  have hB'_card : (B'.ncard : ℝ) ≤ (n : ℝ) ^ (1 - η' / 3) := by
    have hEi_card : ∀ i : Fin s, ((E_i i).ncard : ℝ) ≤ 4 * (n : ℝ) ^ (1 - η') :=
      fun i ↦ goodFamily_ncard_iUnion_le hη'0 hη'1 (htVal_le C' i) hL_ub hn1 (hF_size i)
    have hUnion_Ei : ((⋃ i : Fin s, E_i i).ncard : ℝ) ≤ 4 * (n : ℝ) ^ (1 - η' + ζ) := by
      have hsum : ((⋃ i : Fin s, E_i i).ncard : ℝ) ≤ ∑ i : Fin s, ((E_i i).ncard : ℝ) := by
        exact_mod_cast ncard_iUnion_le_sum E_i
      calc
        ((⋃ i : Fin s, E_i i).ncard : ℝ)
            ≤ ∑ i : Fin s, ((E_i i).ncard : ℝ) := hsum
        _ ≤ ∑ _i : Fin s, (4 * (n : ℝ) ^ (1 - η')) :=
          Finset.sum_le_sum fun i _ ↦ hEi_card i
        _ = (s : ℝ) * (4 * (n : ℝ) ^ (1 - η')) := by simp
        _ ≤ (n : ℝ) ^ ζ * (4 * (n : ℝ) ^ (1 - η')) :=
          mul_le_mul_of_nonneg_right hs_ub (by positivity)
        _ = 4 * ((n : ℝ) ^ (1 - η') * (n : ℝ) ^ ζ) := by ring
        _ = 4 * (n : ℝ) ^ (1 - η' + ζ) := by rw [← Real.rpow_add hn_pos]
    have hE₀_ub : (E₀.ncard : ℝ) ≤ (n : ℝ) ^ (1 - η' + ζ) := by
      refine hE₀_card.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      dsimp only [ζ, η']
      linarith
    have hE_card : (E.ncard : ℝ) ≤ 5 * (n : ℝ) ^ (1 - η' + ζ) := by
      have hun : (E.ncard : ℝ) ≤ (E₀.ncard : ℝ) + ((⋃ i : Fin s, E_i i).ncard : ℝ) := by
        exact_mod_cast ncard_union_le E₀ (⋃ i : Fin s, E_i i)
      linarith
    have hVE_card : ((edgeVerts E).ncard : ℝ) ≤ 10 * (n : ℝ) ^ (1 - η' + ζ) := by
      have h2 : ((edgeVerts E).ncard : ℝ) ≤ 2 * (E.ncard : ℝ) := by
        exact_mod_cast ncard_edgeVerts_le_two_mul E
      linarith
    have hB_card : (B.ncard : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η' + ζ) := by
      have hsum : (B.ncard : ℝ) ≤ ∑ i : Fin s, ((B_i i).ncard : ℝ) := by
        exact_mod_cast ncard_iUnion_le_sum B_i
      calc
        (B.ncard : ℝ) ≤ ∑ i : Fin s, ((B_i i).ncard : ℝ) := hsum
        _ ≤ ∑ _i : Fin s, (2 * (n : ℝ) ^ (1 - η')) :=
          Finset.sum_le_sum fun i _ ↦ hBi_card i
        _ = (s : ℝ) * (2 * (n : ℝ) ^ (1 - η')) := by simp
        _ ≤ (n : ℝ) ^ ζ * (2 * (n : ℝ) ^ (1 - η')) :=
          mul_le_mul_of_nonneg_right hs_ub (by positivity)
        _ = 2 * ((n : ℝ) ^ (1 - η') * (n : ℝ) ^ ζ) := by ring
        _ = 2 * (n : ℝ) ^ (1 - η' + ζ) := by rw [← Real.rpow_add hn_pos]
    have hun_B' : (B'.ncard : ℝ) ≤ (B.ncard : ℝ) + ((edgeVerts E).ncard : ℝ) := by
      exact_mod_cast ncard_union_le B (edgeVerts E)
    linarith
  have hB'_ne_univ : B' ≠ Set.univ := by
    intro huniv
    have hcard : (B'.ncard : ℝ) = (n : ℝ) := by
      rw [huniv, ncard_univ, Nat.card_eq_fintype_card]
    linarith
  have hG'_deg : ∀ v ∉ B',
      Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 3 * (B'.ncard : ℝ) + 2 ≤
        ((G'.neighborSet v).ncard : ℝ) := by
    intro v hv
    have hv_univ : v ∈ ⋃ i : Fin s, P i := by rw [hP_union]; exact mem_univ v
    rcases mem_iUnion.mp hv_univ with ⟨i, hvi⟩
    have hv_notBi : v ∉ B_i i := fun h ↦ hv (Or.inl (mem_iUnion.mpr ⟨i, h⟩))
    have hdeg_i : (n : ℝ) ^ (1 - 2 * ζ) ≤ ((G_i i).neighborSet v).ncard :=
      hGi_deg i v ⟨hvi, hv_notBi⟩
    have hsub_nb : (G_i i).neighborSet v ⊆ G'.neighborSet v := fun u hu ↦ ⟨i, hu⟩
    have hdeg_G' : ((G_i i).neighborSet v).ncard ≤ (G'.neighborSet v).ncard :=
      ncard_le_ncard hsub_nb (Set.toFinite _)
    have hdeg_real : (n : ℝ) ^ (1 - 2 * ζ) ≤ ((G'.neighborSet v).ncard : ℝ) :=
      hdeg_i.trans (by exact_mod_cast hdeg_G')
    linarith
  obtain ⟨C'', hC''_hc, hC''_ne, hEC'', hadj_eq⟩ :=
    hn_thm G' C' E B hnn_thm hC'_hc.isHamiltonCycleOn hEC' hB'_ne_univ hG'_deg
  have hC''_G : IsHamiltonCycle G C'' :=
    ⟨hC''_hc.le.trans (sup_le hG'G hC'_hc.le), hC''_hc.isHamiltonCycleOn⟩
  have hC''_E₀ : E₀ ⊆ C''.edgeSet := subset_union_left.trans hEC''
  have hC''_mem : C'' ∈ ℋ := Finset.mem_filter.mpr ⟨Finset.mem_univ C'', hC''_G, hC''_E₀⟩
  have hEi_sub_C'' : ∀ i : Fin s, E_i i ⊆ C''.edgeSet :=
    fun i ↦ (subset_iUnion E_i i).trans (subset_union_right.trans hEC'')
  have hEi_adj_eq : ∀ i : Fin s, ∀ u ∈ edgeVerts (E_i i), ∀ v ∈ edgeVerts (E_i i),
      C'.Adj u v ↔ C''.Adj u v := by
    intro i u hu v _
    have huB' : u ∈ B' :=
      Or.inr (edgeVerts_mono ((subset_iUnion E_i i).trans subset_union_right) hu)
    exact (hadj_eq u huB' v).symm
  have hgf_persist : ∀ i : Fin s,
      GoodFamily G C'' (P i) ζ η' L (tVal C' i) (mVal C' i) := by
    intro i
    refine ⟨htVal_le C' i, F i, hEi_sub_C'' i, hF_disj i, hF_size i, hF_full i, hF_lt i, ?_,
      hF_card i⟩
    intro htiL
    have hcongr :=
      implantedC4InduceCount_congr_of_adj_on_edgeVerts (G := G)
        (hF_sub i) (hEi_sub_C'' i) (hEi_adj_eq i)
    rw [← hcongr]
    exact hF_eq i htiL
  have ht_mono : ∀ i : Fin s, tVal C' i ≤ tVal C'' i :=
    fun i ↦ htVal_ge C'' i (tVal C' i) (mVal C' i) (hgf_persist i)
  have hm_mono : ∀ i : Fin s, tVal C'' i = tVal C' i → mVal C' i ≤ mVal C'' i := by
    intro i heq
    exact hmVal_ge C'' i (mVal C' i) (heq ▸ hgf_persist i)
  obtain ⟨e, heC'', he_not_C'⟩ :=
    exists_edge_mem_sdiff_of_ne_hamiltonCycle hC'_hc.isHamiltonCycleOn hC''_hc.isHamiltonCycleOn
      hC''_ne
  have heG' : e ∈ G'.edgeSet := by
    have he_sup : e ∈ (G' ⊔ C').edgeSet := edgeSet_mono hC''_hc.le heC''
    rw [SimpleGraph.edgeSet_sup] at he_sup
    exact he_sup.resolve_right he_not_C'
  have hex_i : ∃ i : Fin s, e ∈ (G_i i).edgeSet := by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at heG'
    rcases heG' with ⟨i, huv⟩
    exact ⟨i, (G_i i).mem_edgeSet.mpr huv⟩
  rcases hex_i with ⟨i₀, heGi₀⟩
  have hstrict :
      tVal C' i₀ < tVal C'' i₀ ∨ (tVal C'' i₀ = tVal C' i₀ ∧ mVal C' i₀ < mVal C'' i₀) := by
    by_cases hti : tVal C' i₀ < L
    · have himp := goodFamily_improve_lt hti hη'0 hn1 (hF_sub i₀) (hEi_sub_C'' i₀)
        (hF_disj i₀) (hF_size i₀) (hF_full i₀) (hF_lt i₀ hti).1 (hF_lt i₀ hti).2 (hF_card i₀)
        heC'' he_not_C' (hGi_cov i₀ hti e heGi₀)
      rcases himp with hgf_t | hgf_m
      · exact Or.inl (Nat.lt_of_succ_le (htVal_ge C'' i₀ (tVal C' i₀ + 1) 0 hgf_t))
      · by_cases heq : tVal C'' i₀ = tVal C' i₀
        · refine Or.inr ⟨heq, Nat.lt_of_succ_le ?_⟩
          exact hmVal_ge C'' i₀ (mVal C' i₀ + 1) (heq ▸ hgf_m)
        · exact Or.inl (lt_of_le_of_ne (ht_mono i₀) (Ne.symm heq))
    · have hti_eq : tVal C' i₀ = L := by
        have hle := htVal_le C' i₀
        omega
      have ht''_eq : tVal C'' i₀ = tVal C' i₀ := by
        have h1 := ht_mono i₀
        have h2 := htVal_le C'' i₀
        omega
      have he_forms : (n : ℝ) ^ (1 - 4 * η') ≤
          (({e' ∈ ⋃ j : Fin L, F i₀ ⟨j.1, by omega⟩ | FormsC4 G e e'}).ncard : ℝ) :=
        hGi_cls i₀ hti_eq e heGi₀
      let FL : Fin (L + 1) → Set (Sym2 V) := fun j ↦ F i₀ ⟨j.1, by omega⟩
      have hFL_eq_union : (⋃ j, FL j) = E_i i₀ := by
        ext x
        simp only [mem_iUnion, E_i, FL]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨⟨j.1, by omega⟩, hj⟩
        · rintro ⟨j, hj⟩
          exact ⟨⟨j.1, by omega⟩, hj⟩
      have hFL_last : FL (Fin.last L) = F i₀ (Fin.last (tVal C' i₀)) := by
        dsimp only [FL]
        congr 1
        exact Fin.ext (by simp [hti_eq])
      have hgf_m : GoodFamily G C'' (P i₀) ζ η' L L (mVal C' i₀ + 1) := by
        refine goodFamily_improve_eq (F := FL) hC''_hc.isHamiltonCycleOn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          hlt_C'10 hn_pos hpow4 heC'' he_not_C' ?_
        · rw [hFL_eq_union]; exact hF_sub i₀
        · rw [hFL_eq_union]; exact hEi_sub_C'' i₀
        · rw [hFL_eq_union]; exact hEi_adj_eq i₀
        · intro j k hjk
          exact hF_disj i₀ (fun heq ↦ hjk (Fin.ext (Fin.mk.inj heq)))
        · intro j
          exact hF_size i₀ ⟨j.1, by omega⟩
        · intro j hj
          exact hF_full i₀ ⟨j.1, by omega⟩ (by change j.1 < tVal C' i₀; omega)
        · rw [hFL_eq_union, hFL_last]
          exact hF_eq i₀ hti_eq
        · rw [hFL_last]
          exact hF_card i₀
        · exact he_forms
      refine Or.inr ⟨ht''_eq, Nat.lt_of_succ_le ?_⟩
      exact hmVal_ge C'' i₀ (mVal C' i₀ + 1) (by rw [ht''_eq, hti_eq]; exact hgf_m)
  have hscore_lt : score C' < score C'' := by
    by_cases ht_all : ∀ i : Fin s, tVal C'' i = tVal C' i
    · have hm_lt : mVal C' i₀ < mVal C'' i₀ := by
        rcases hstrict with hlt | ⟨_, hm⟩
        · exact absurd (ht_all i₀) (ne_of_gt hlt)
        · exact hm
      have hsum_t : ∑ i : Fin s, tVal C' i = ∑ i : Fin s, tVal C'' i :=
        Finset.sum_congr rfl fun i _ ↦ (ht_all i).symm
      have hsum_m : ∑ i : Fin s, mVal C' i < ∑ i : Fin s, mVal C'' i :=
        Finset.sum_lt_sum (fun i _ ↦ hm_mono i (ht_all i)) ⟨i₀, Finset.mem_univ i₀, hm_lt⟩
      dsimp only [score]
      rw [hsum_t]
      omega
    · push Not at ht_all
      rcases ht_all with ⟨i₁, hi₁⟩
      have hi₁_lt : tVal C' i₁ < tVal C'' i₁ := lt_of_le_of_ne (ht_mono i₁) (Ne.symm hi₁)
      have hsum_t : ∑ i : Fin s, tVal C' i < ∑ i : Fin s, tVal C'' i :=
        Finset.sum_lt_sum (fun i _ ↦ ht_mono i) ⟨i₁, Finset.mem_univ i₁, hi₁_lt⟩
      have hm_ub := hsum_m_lt C'
      have hmul : (∑ i : Fin s, tVal C' i + 1) * Mmax ≤ (∑ i : Fin s, tVal C'' i) * Mmax :=
        Nat.mul_le_mul_right Mmax hsum_t
      have hstep : (∑ i : Fin s, tVal C' i) * Mmax + Mmax ≤ (∑ i : Fin s, tVal C'' i) * Mmax := by
        simpa [Nat.add_mul, Nat.one_mul] using hmul
      dsimp only [score]
      omega
  have hscore_le : score C'' ≤ score C' := hC'_max C'' hC''_mem
  omega

/-- Minimum-degree formulation of `exists_hamiltonCycle_many_implantedC4` using
`SimpleGraph.minDegree`. -/
theorem exists_hamiltonCycle_many_implantedC4_minDegree (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G C : SimpleGraph V) [DecidableRel G.Adj]
        (E₀ : Set (Sym2 V)),
        n₀ ≤ Fintype.card V →
        (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.minDegree : ℝ) →
        IsHamiltonCycle G C →
        E₀ ⊆ C.edgeSet →
        (E₀.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η) →
        ∃ C' : SimpleGraph V,
          IsHamiltonCycle G C' ∧
          E₀ ⊆ C'.edgeSet ∧
          (Fintype.card V : ℝ) ^ (2 - η) ≤ ((implantedC4Graph G C').edgeSet.ncard : ℝ) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_hamiltonCycle_many_implantedC4 η hη0 hη1
  refine ⟨ε₀, hε₀, fun ε hε0 hε_le ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain ε hε0 hε_le
  refine ⟨n₀, fun G C _ E₀ hn hmindeg hC hE₀C hE₀_card ↦ ?_⟩
  refine hn₀ G C E₀ hn (fun v ↦ hmindeg.trans ?_) hC hE₀C hE₀_card
  have hle : G.minDegree ≤ (G.neighborSet v).ncard := by
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]
    exact G.minDegree_le_degree v
  exact_mod_cast hle

end MainStageLemma

end Papers.arxiv_2605_11288
