module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_21529.Defs

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Structural Dichotomy for Sparse-Complement Graphs without a $K_k$-Factor

Formalization of Section 2.1 of *Spectral Extremal Graphs without a $K_k$-Factor*
(`main-15.tex`, `arXiv:2609.21529`):

1. **Turán complement inequality** (`le_choose_two_sub_turanNumber_add`): for `s : ℕ` and `1 ≤ r`,
   `s ≤ s.choose 2 - SimpleGraph.turanNumber s r + r`, bounding the edge count of a graph with
   independence number at most `r`.
2. **Decomposition of sparse graphs covered by independent $k$-sets** (`Claim 1`): if `3 ≤ k`,
   `2 * k - 1 ≤ m`, `|V| = k * m`, `|E(G)| ≤ k * m - 2`, and every vertex of `G` lies in an
   independent `k`-set, then `G` is equitably `m`-colorable (equivalently `V` partitions into `m`
   pairwise disjoint independent `k`-sets), proved by iterative removal of independent `k`-sets
   until Hajnal–Szemerédi applies or one part remains.
3. **Structural dichotomy** (`structural_dichotomy`): for `3 ≤ k`, `2 * k - 1 ≤ m`, `|V| = k * m`,
   if `G` has no `K_k`-factor and `|E(Gᶜ)| ≤ k * m - 2`, then either `m + 1 ≤ G.indepNum`
   (equivalently `G` has an independent `(m + 1)`-set) or some vertex of `G` lies in no `k`-clique.

All declarations reside in `namespace Papers.arxiv_2609_21529` and use only the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_21529.le_choose_two_sub_turanNumber_add`
- `Papers.arxiv_2609_21529.equitablyColorable_of_card_edgeFinset_le_of_forall_mem_isNIndepSet`
- `Papers.arxiv_2609_21529.exists_indepSet_partition_of_card_edgeFinset_le`
- `Papers.arxiv_2609_21529.le_indepNum_iff_exists_isNIndepSet`
- `Papers.arxiv_2609_21529.structural_dichotomy`
- `Papers.arxiv_2609_21529.structural_dichotomy_isNIndepSet`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`), Section 2.1:
- `Claim \ref{Claim1}` (`main-15.tex:215-311`):
  `equitablyColorable_of_card_edgeFinset_le_of_forall_mem_isNIndepSet`,
  `exists_indepSet_partition_of_card_edgeFinset_le`.
- `Lemma \ref{cor:structural-dichotomy}` (`main-15.tex:199-214, 313-314`):
  `structural_dichotomy`, `structural_dichotomy_isNIndepSet`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_21529

/-! ### 1. Turán Complement Inequality and Edge-Budget Arithmetic -/

section Arithmetic

/-- Complementary Turán arithmetic bound: for any `s : ℕ` and `1 ≤ r`,
`s ≤ s.choose 2 - SimpleGraph.turanNumber s r + r`. -/
theorem le_choose_two_sub_turanNumber_add {s r : ℕ} (hr : 1 ≤ r) :
    s ≤ s.choose 2 - turanNumber s r + r := by
  have htur_le : turanNumber s r ≤ s.choose 2 := by
    simpa only [Fintype.card_fin] using (turanGraph s r).card_edgeFinset_le_card_choose_two
  have hchoose (x : ℕ) : 2 * x.choose 2 + x = x ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
    rcases x with _ | x
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  have hmul_le : 2 * r * (s + turanNumber s r) ≤ 2 * r * (s.choose 2 + r) := by
    rw [turanNumber_eq, mul_add, mul_add]
    have hdiv : 2 * r * ((s ^ 2 - (s % r) ^ 2) * (r - 1) / (2 * r)) ≤
        (s ^ 2 - (s % r) ^ 2) * (r - 1) := Nat.mul_div_le _ _
    have hsq_le : (s % r) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (Nat.mod_le s r) 2
    have hmod_lt : s % r < r := Nat.mod_lt s hr
    have hdiv_mod : r * (s / r) + s % r = s := Nat.div_add_mod s r
    have hcs : 2 * s.choose 2 + s = s ^ 2 := hchoose s
    have hcm : 2 * (s % r).choose 2 + s % r = (s % r) ^ 2 := hchoose (s % r)
    have hpoly : 2 * r * s + (s ^ 2 - (s % r) ^ 2) * (r - 1) + 2 * r * (s % r).choose 2 ≤
        2 * r * s.choose 2 + 2 * r * r := by
      let rz : ℤ := (r : ℤ)
      let qz : ℤ := ((s / r : ℕ) : ℤ)
      let mz : ℤ := ((s % r : ℕ) : ℤ)
      let sz : ℤ := (s : ℤ)
      have hsz : sz = rz * qz + mz := by
        dsimp only [sz, rz, qz, mz]
        exact_mod_cast hdiv_mod.symm
      have hm_lt : mz < rz := by
        dsimp only [mz, rz]
        exact_mod_cast hmod_lt
      have h2s : 2 * (s.choose 2 : ℤ) = sz ^ 2 - sz := by
        have : 2 * (s.choose 2 : ℤ) + sz = sz ^ 2 := by
          dsimp only [sz]
          exact_mod_cast hcs
        linarith
      have h2m : 2 * ((s % r).choose 2 : ℤ) = mz ^ 2 - mz := by
        have : 2 * ((s % r).choose 2 : ℤ) + mz = mz ^ 2 := by
          dsimp only [mz]
          exact_mod_cast hcm
        linarith
      have hid : (2 * rz * (s.choose 2 : ℤ) + 2 * rz * rz) -
          (2 * rz * sz + (sz ^ 2 - mz ^ 2) * (rz - 1) + 2 * rz * ((s % r).choose 2 : ℤ)) =
          rz * (qz - 1) * (rz * (qz - 2) + 2 * mz) := by
        calc
          (2 * rz * (s.choose 2 : ℤ) + 2 * rz * rz) -
              (2 * rz * sz + (sz ^ 2 - mz ^ 2) * (rz - 1) +
                2 * rz * ((s % r).choose 2 : ℤ))
            = rz * (2 * (s.choose 2 : ℤ)) + 2 * rz ^ 2 -
                (2 * rz * sz + (sz ^ 2 - mz ^ 2) * (rz - 1) +
                  rz * (2 * ((s % r).choose 2 : ℤ))) := by ring
          _ = rz * (sz ^ 2 - sz) + 2 * rz ^ 2 -
                (2 * rz * sz + (sz ^ 2 - mz ^ 2) * (rz - 1) + rz * (mz ^ 2 - mz)) := by
                rw [h2s, h2m]
          _ = rz * (qz - 1) * (rz * (qz - 2) + 2 * mz) := by
                rw [hsz]
                ring
      have hnonneg : (0 : ℤ) ≤ rz * (qz - 1) * (rz * (qz - 2) + 2 * mz) := by
        rcases Nat.eq_zero_or_pos (s / r) with hq0 | hq1
        · have hqz : qz = 0 := by dsimp only [qz]; rw [hq0]; rfl
          rw [hqz]
          nlinarith
        · rcases Nat.eq_or_lt_of_le hq1 with hq1' | hq2
          · have hqz : qz = 1 := by dsimp only [qz]; rw [← hq1']; rfl
            rw [hqz]
            norm_num
          · have hqz2 : (2 : ℤ) ≤ qz := by dsimp only [qz]; exact_mod_cast hq2
            have hr0 : (0 : ℤ) ≤ rz := by positivity
            have h1 : (0 : ℤ) ≤ qz - 1 := by linarith
            have h2 : (0 : ℤ) ≤ rz * (qz - 2) + 2 * mz := by
              have hm0 : (0 : ℤ) ≤ mz := Int.natCast_nonneg _
              nlinarith
            exact mul_nonneg (mul_nonneg hr0 h1) h2
      have hpoly_z : 2 * rz * sz + (sz ^ 2 - mz ^ 2) * (rz - 1) +
          2 * rz * ((s % r).choose 2 : ℤ) ≤
          2 * rz * (s.choose 2 : ℤ) + 2 * rz * rz := by linarith
      rw [← Int.ofNat_le]
      push_cast
      rw [Nat.cast_sub hr, Nat.cast_sub hsq_le]
      push_cast
      exact hpoly_z
    calc
      2 * r * s + (2 * r * ((s ^ 2 - (s % r) ^ 2) * (r - 1) / (2 * r)) +
          2 * r * (s % r).choose 2)
        ≤ 2 * r * s + (s ^ 2 - (s % r) ^ 2) * (r - 1) + 2 * r * (s % r).choose 2 := by omega
      _ ≤ 2 * r * s.choose 2 + 2 * r * r := hpoly
      _ = 2 * r * (s.choose 2 + r) := by ring
  have hsum := Nat.le_of_mul_le_mul_left hmul_le (by omega : 0 < 2 * r)
  omega

private lemma two_mul_sum_Ioc (a b : ℕ) (hab : a ≤ b) :
    2 * ∑ i ∈ Finset.Ioc a b, i = (b - a) * (a + b + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ioc a (a + (n + 1)) = insert (a + n + 1) (Finset.Ioc a (a + n)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : a + n + 1 ∉ Finset.Ioc a (a + n) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih, Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left]
    ring

private def edgeBudget (k m q : ℕ) : ℕ :=
  k * m - 2 - ∑ i ∈ Finset.Ioc q m, i

private lemma edgeBudget_pred {k m q a : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (ha : a + q ≤ edgeBudget k m q) :
    a ≤ edgeBudget k m (q - 1) := by
  have hsplit : Finset.Ioc (q - 1) m = insert q (Finset.Ioc q m) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot : q ∉ Finset.Ioc q m := by
    simp only [Finset.mem_Ioc]
    omega
  dsimp only [edgeBudget] at ha ⊢
  rw [hsplit, Finset.sum_insert hnot]
  omega

private lemma edgeBudget_gap {k m q : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hq2 : 2 ≤ q) (hqm : q ≤ m) :
    edgeBudget k m (q - 1) < k * q - 2 * k + 1 := by
  dsimp only [edgeBudget]
  by_cases hsum : k * m - 2 ≤ ∑ i ∈ Finset.Ioc (q - 1) m, i
  · rw [Nat.sub_eq_zero_of_le hsum]
    nlinarith
  · have hsum_lt : ∑ i ∈ Finset.Ioc (q - 1) m, i < k * m - 2 := Nat.lt_of_not_ge hsum
    have h2sum := two_mul_sum_Ioc (q - 1) m (by omega)
    have h2lt : 2 * (k * m - 2) <
        2 * (k * q - 2 * k + 1) + (m - (q - 1)) * (q - 1 + m + 1) := by
      have h2k : 2 * k ≤ k * q := by nlinarith
      have hkm : 2 ≤ k * m := by nlinarith
      have hmq1 : q - 1 ≤ m := by omega
      have hq1 : 1 ≤ q := by omega
      zify [hk, hm, hq1, hq2, hqm, h2k, hkm, hmq1]
      have hk_z : (3 : ℤ) ≤ k := by omega
      have hm_z : 2 * (k : ℤ) - 1 ≤ m := by omega
      have hq2_z : (2 : ℤ) ≤ q := by omega
      have hqm_z : (q : ℤ) ≤ m := by omega
      have hprod : (0 : ℤ) ≤ ((m : ℤ) - (q : ℤ)) * ((m : ℤ) + (q : ℤ) - 2 * (k : ℤ) - 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    omega

end Arithmetic

/-! ### 2. Inductive Decomposition of Sparse Graphs Covered by Independent $k$-Sets -/

section ClaimOne

private lemma card_coe_finset {α : Type*} (s : Finset α) [Fintype ↥(s : Set α)] :
    Fintype.card ↥(s : Set α) = s.card := by
  simp

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    exact ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun hne ↦ by by_cases h : G.Adj u v <;> tauto⟩
  rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right), hunion,
    card_edgeFinset_top_eq_card_choose_two]

private lemma card_edgeFinset_induce_sdiff_add_degree_le {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S T : Finset V) (v : ↥(S : Set V))
    (hvT : v.1 ∈ T) :
    #(G.induce ((S \ T : Finset V) : Set V)).edgeFinset +
        (G.induce (S : Set V)).degree v ≤
      #(G.induce (S : Set V)).edgeFinset := by
  cases nonempty_fintype V
  let GS := G.induce (S : Set V)
  let S' := S \ T
  let GS' := G.induce (S' : Set V)
  let I : Finset (Sym2 V) :=
    (GS.incidenceFinset v).map (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map
  have hGS_card : #GS.edgeFinset = #(G.edgeFinset ∩ S.sym2) := by
    have h := congrArg Finset.card (G.map_edgeFinset_induce (s := (S : Set V)))
    rw [Finset.card_map, Finset.toFinset_coe] at h
    convert h
  have hGS'_card : #GS'.edgeFinset = #(G.edgeFinset ∩ S'.sym2) := by
    have h := congrArg Finset.card (G.map_edgeFinset_induce (s := (S' : Set V)))
    rw [Finset.card_map, Finset.toFinset_coe] at h
    convert h
  have hI_card : #I = GS.degree v := by
    simp [I, GS.card_incidenceFinset_eq_degree]
  have hS'_sub : G.edgeFinset ∩ S'.sym2 ⊆ G.edgeFinset ∩ S.sym2 := by
    intro e he
    rw [Finset.mem_inter, Finset.mem_sym2_iff] at he ⊢
    exact ⟨he.1, fun x hx ↦ (Finset.mem_sdiff.mp (he.2 x hx)).1⟩
  have hGS_map :
      GS.edgeFinset.map (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map =
        G.edgeFinset ∩ S.sym2 := by
    have h := G.map_edgeFinset_induce (s := (S : Set V))
    rw [Finset.toFinset_coe] at h
    convert h
  have hI_sub : I ⊆ G.edgeFinset ∩ S.sym2 := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    rw [← hGS_map]
    exact Finset.mem_map.mpr ⟨e₀, GS.incidenceFinset_subset v he₀, rfl⟩
  have hdisj : Disjoint (G.edgeFinset ∩ S'.sym2) I := by
    rw [Finset.disjoint_left]
    intro e heS' heI
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp heI
    have hv_e₀ : v ∈ e₀ := (GS.mem_incidenceFinset.mp he₀).2
    have hv_e : v.1 ∈ e₀.map (Function.Embedding.subtype (· ∈ (S : Set V))) :=
      Sym2.mem_map.mpr ⟨v, hv_e₀, rfl⟩
    have hvS' : v.1 ∈ S' :=
      Finset.mem_sym2_iff.mp (Finset.mem_inter.mp heS').2 v.1 hv_e
    exact (Finset.mem_sdiff.mp hvS').2 hvT
  have hle : #((G.edgeFinset ∩ S'.sym2) ∪ I) ≤ #(G.edgeFinset ∩ S.sym2) :=
    Finset.card_le_card (Finset.union_subset hS'_sub hI_sub)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  change #GS'.edgeFinset + GS.degree v ≤ #GS.edgeFinset
  omega

private lemma card_edgeFinset_induce_add_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (A : Finset V) (u : V) (huA : u ∉ A) :
    #(G.induce (A : Set V)).edgeFinset + G.degree u ≤ #G.edgeFinset := by
  classical
  let GA := G.induce (A : Set V)
  let I : Finset (Sym2 V) :=
    GA.edgeFinset.map (Function.Embedding.subtype (· ∈ (A : Set V))).sym2Map
  have hI_eq : I = G.edgeFinset ∩ A.sym2 := by
    have h := G.map_edgeFinset_induce (s := (A : Set V))
    rw [Finset.toFinset_coe] at h
    convert h
  have hI_card : #GA.edgeFinset = #(G.edgeFinset ∩ A.sym2) := by
    have h := congrArg Finset.card hI_eq
    rw [Finset.card_map] at h
    convert h
  have hinc_card : #(G.incidenceFinset u) = G.degree u := G.card_incidenceFinset_eq_degree u
  have hdisj : Disjoint (G.edgeFinset ∩ A.sym2) (G.incidenceFinset u) := by
    rw [Finset.disjoint_left]
    intro e heA heInc
    have hu_e : u ∈ e := (G.mem_incidenceFinset.mp heInc).2
    exact huA (Finset.mem_sym2_iff.mp (Finset.mem_inter.mp heA).2 u hu_e)
  have hsub : (G.edgeFinset ∩ A.sym2) ∪ G.incidenceFinset u ⊆ G.edgeFinset :=
    Finset.union_subset Finset.inter_subset_left (G.incidenceFinset_subset u)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  change #GA.edgeFinset + G.degree u ≤ #G.edgeFinset
  omega

private lemma exists_isNIndepSet_sdiff_of_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m q : ℕ}
    (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) (hq2 : 2 ≤ q) (hqm : q ≤ m)
    (S T : Finset V) (hS_card : S.card = k * q) (hT : G.IsNIndepSet k T) (hTS : T ⊆ S)
    (hS'_edge : #(G.induce ((S \ T : Finset V) : Set V)).edgeFinset ≤
      edgeBudget k m (q - 1)) :
    ∀ u ∈ S \ T, ∃ T' ⊆ S \ T, G.IsNIndepSet k T' ∧ u ∈ T' := by
  intro u hu
  by_contra hno
  push Not at hno
  let S' := S \ T
  let G' := G.induce (S' : Set V)
  let u' : ↥(S' : Set V) := ⟨u, hu⟩
  let A : Finset ↥(S' : Set V) := Finset.univ \ insert u' (G'.neighborFinset u')
  have hS'_card : Fintype.card ↥(S' : Set V) = k * (q - 1) := by
    have hkq : k ≤ k * q := Nat.le_mul_of_pos_right k (by omega)
    rw [card_coe_finset, Finset.card_sdiff_of_subset hTS, hS_card, hT.card_eq]
    zify [show 1 ≤ q by omega, hkq]
    ring
  have hsub_univ : insert u' (G'.neighborFinset u') ⊆ Finset.univ := Finset.subset_univ _
  have hu'_not : u' ∉ G'.neighborFinset u' := G'.notMem_neighborFinset_self u'
  have hA_card : A.card + (G'.degree u' + 1) = k * (q - 1) := by
    have h1 : (insert u' (G'.neighborFinset u')).card = G'.degree u' + 1 := by
      rw [Finset.card_insert_of_notMem hu'_not, G'.card_neighborFinset_eq_degree u']
    have h2 : A.card = Fintype.card ↥(S' : Set V) - (insert u' (G'.neighborFinset u')).card := by
      dsimp only [A]
      rw [Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ]
    have hdeg_lt : G'.degree u' < Fintype.card ↥(S' : Set V) := G'.degree_lt_card_verts u'
    omega
  let s : ℕ := A.card
  let GA := G'.induce (A : Set ↥(S' : Set V))
  have hfree : GA.IndepSetFree (k - 1) := by
    intro J hJ
    let J' : Finset V := (J.map (.subtype (· ∈ (A : Set ↥(S' : Set V))))).map
      (.subtype (· ∈ (S' : Set V)))
    have hJ'_sub : J' ⊆ S' := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have hJ'_card : J'.card = k - 1 := by
      dsimp only [J']
      rw [Finset.card_map, Finset.card_map, hJ.card_eq]
    have hu_not_J' : u ∉ J' := by
      intro huJ'
      obtain ⟨y, hy, hyu⟩ := Finset.mem_map.mp huJ'
      have hy_eq : y = u' := Subtype.ext hyu
      subst hy_eq
      obtain ⟨z, _, hzy⟩ := Finset.mem_map.mp hy
      have hu'A : u' ∈ A := hzy ▸ z.2
      exact (Finset.mem_sdiff.mp hu'A).2 (Finset.mem_insert_self _ _)
    have hJ'_ind : G.IsIndepSet (J' : Set V) := by
      intro x hx y hy hxy hadj
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨x'', hx'', rfl⟩ := Finset.mem_map.mp hx'
      obtain ⟨y'', hy'', rfl⟩ := Finset.mem_map.mp hy'
      exact hJ.isIndepSet hx'' hy'' (fun h ↦ hxy (congrArg (fun t ↦ t.1.1) h)) hadj
    have hu_no_adj : ∀ w ∈ J', ¬ G.Adj u w := by
      intro w hw hadj
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨x'', _, rfl⟩ := Finset.mem_map.mp hx'
      have hxA : x''.1 ∈ A := x''.2
      have hnot_mem := (Finset.mem_sdiff.mp hxA).2
      apply hnot_mem
      exact Finset.mem_insert_of_mem ((G'.mem_neighborFinset u' x''.1).mpr hadj)
    have hT'_ind : G.IsIndepSet ((insert u J' : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab hadj
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact hab rfl
      · exact hu_no_adj b hb' hadj
      · exact hu_no_adj a ha' hadj.symm
      · exact hJ'_ind ha' hb' hab hadj
    have hT'_sub : insert u J' ⊆ S' := Finset.insert_subset_iff.mpr ⟨hu, hJ'_sub⟩
    have hT'_card : (insert u J').card = k := by
      rw [Finset.card_insert_of_notMem hu_not_J', hJ'_card]
      omega
    exact hno (insert u J') hT'_sub ⟨hT'_ind, hT'_card⟩ (Finset.mem_insert_self u J')
  have hcf : GAᶜ.CliqueFree ((k - 2) + 1) := by
    rw [cliqueFree_compl, show (k - 2) + 1 = k - 1 by omega]
    exact hfree
  have htur := hcf.card_edgeFinset_le
  rw [card_coe_finset] at htur
  have hcompl := card_edgeFinset_add_compl GA
  rw [card_coe_finset] at hcompl
  have hs_bound := le_choose_two_sub_turanNumber_add (s := s) (r := k - 2) (by omega)
  have hs_le : s ≤ #GA.edgeFinset + (k - 2) := by
    have : turanNumber s (k - 2) ≤ s.choose 2 := by
      simpa only [Fintype.card_fin] using (turanGraph s (k - 2)).card_edgeFinset_le_card_choose_two
    dsimp only [s] at hs_bound this
    omega
  have hu'_not_A : u' ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have hGA_le := card_edgeFinset_induce_add_degree_le (G := G') A u' hu'_not_A
  have hG'_lb : k * q - 2 * k + 1 ≤ #G'.edgeFinset := by
    have hmul : k * q - 2 * k + 1 + (k - 2) = k * (q - 1) - 1 := by
      have hk2 : 2 ≤ k := by omega
      have h2k : 2 * k ≤ k * q := by nlinarith
      have hkq1 : 1 ≤ k * (q - 1) := by nlinarith
      zify [hk2, show 1 ≤ q by omega, h2k, hkq1]
      ring
    change s + (G'.degree u' + 1) = k * (q - 1) at hA_card
    change #GA.edgeFinset + G'.degree u' ≤ #G'.edgeFinset at hGA_le
    omega
  have hgap := edgeBudget_gap hk hm hq2 hqm
  exact absurd (hG'_lb.trans hS'_edge) (Nat.not_le_of_gt hgap)

private lemma equitablyColorable_induce_insert_of_sdiff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k q : ℕ} (hq1 : 1 ≤ q) (S T : Finset V)
    (hTS : T ⊆ S) (hT : G.IsNIndepSet k T) (hS_card : S.card = k * q)
    (hcol : (G.induce ((S \ T : Finset V) : Set V)).EquitablyColorable (q - 1)) :
    (G.induce (S : Set V)).EquitablyColorable q := by
  classical
  let S' := S \ T
  have hS'_card : Fintype.card ↥(S' : Set V) = (q - 1) * k := by
    have hkq : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
    rw [card_coe_finset, Finset.card_sdiff_of_subset hTS, hS_card, hT.card_eq]
    zify [hq1, hkq]
    ring
  obtain ⟨c', hc'⟩ := (equitablyColorable_iff_exists_card_fiber_eq hS'_card).mp hcol
  let col : ↥(S : Set V) → Fin q := fun x ↦
    if hx : x.1 ∈ T then ⟨q - 1, by omega⟩
    else ⟨(c' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val, by omega⟩
  have hvalid : ∀ {x y : ↥(S : Set V)}, (G.induce (S : Set V)).Adj x y → col x ≠ col y := by
    intro x y hadj heq
    by_cases hx : x.1 ∈ T <;> by_cases hy : y.1 ∈ T
    · exact hT.isIndepSet hx hy (Subtype.coe_ne_coe.mpr hadj.ne) hadj
    · have h1 : (col x).val = q - 1 := by simp [col, hx]
      have h2 : (col y).val < q - 1 := by
        simp only [col, hy, ↓reduceDIte]
        exact (c' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).isLt
      have hval := congrArg Fin.val heq
      omega
    · have h1 : (col x).val < q - 1 := by
        simp only [col, hx, ↓reduceDIte]
        exact (c' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).isLt
      have h2 : (col y).val = q - 1 := by simp [col, hy]
      have hval := congrArg Fin.val heq
      omega
    · have hadj' : (G.induce (S' : Set V)).Adj
          ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩ := hadj
      have hval : (c' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val =
          (c' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val := by
        have := congrArg Fin.val heq
        simpa [col, hx, hy] using this
      exact c'.valid hadj' (Fin.ext hval)
  let c : (G.induce (S : Set V)).Coloring (Fin q) := Coloring.mk col hvalid
  have hS_fintype : Fintype.card ↥(S : Set V) = q * k := by
    rw [card_coe_finset, hS_card, mul_comm]
  refine (equitablyColorable_iff_exists_card_fiber_eq hS_fintype).mpr ⟨c, fun i ↦ ?_⟩
  by_cases hi : i.val = q - 1
  · have hcard_fib : #(c.fiber i) = T.card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
      · rw [Coloring.mem_fiber] at hx
        by_contra hyT
        have hlt : (col x).val < q - 1 := by
          simp only [col, hyT, ↓reduceDIte]
          exact (c' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hyT⟩⟩).isLt
        have heq : col x = i := hx
        rw [heq, hi] at hlt
        exact Nat.lt_irrefl _ hlt
      · refine ⟨⟨y, hTS hy⟩, ?_, rfl⟩
        rw [Coloring.mem_fiber]
        change col ⟨y, hTS hy⟩ = i
        exact Fin.ext (by simp [col, hy, hi])
    rw [hcard_fib, hT.card_eq]
  · have hi_lt : i.val < q - 1 := by omega
    let i' : Fin (q - 1) := ⟨i.val, hi_lt⟩
    have hx_notT : ∀ x ∈ c.fiber i, x.1 ∉ T := fun x hx hxT ↦ by
      rw [Coloring.mem_fiber] at hx
      have hval : (col x).val = q - 1 := by simp [col, hxT]
      have heq : col x = i := hx
      rw [heq] at hval
      exact hi hval
    have hcard_fib : #(c.fiber i) = #(c'.fiber i') := by
      refine Finset.card_bij (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx_notT x hx⟩⟩)
        (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(S' : Set V) → V) h))
        (fun y hy ↦ ?_)
      · have hnotT := hx_notT x hx
        rw [Coloring.mem_fiber] at hx ⊢
        have heq : col x = i := hx
        have hval : (col x).val = i.val := congrArg Fin.val heq
        simp only [col, hnotT, ↓reduceDIte] at hval
        exact Fin.ext hval
      · refine ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_, Subtype.ext rfl⟩
        rw [Coloring.mem_fiber] at hy ⊢
        have hy_notT : y.1 ∉ T := (Finset.mem_sdiff.mp y.2).2
        have hval : (c' y).val = i.val := congrArg Fin.val hy
        change col ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ = i
        exact Fin.ext (by simpa [col, hy_notT] using hval)
    rw [hcard_fib, hc' i']

private lemma equitablyColorable_induce_of_budget {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    ∀ q : ℕ, 1 ≤ q → q ≤ m → ∀ S : Finset V,
      S.card = k * q →
      #(G.induce (S : Set V)).edgeFinset ≤ edgeBudget k m q →
      (∀ u ∈ S, ∃ T ⊆ S, G.IsNIndepSet k T ∧ u ∈ T) →
      (G.induce (S : Set V)).EquitablyColorable q := by
  classical
  intro q
  induction q with
  | zero =>
    intro hq
    omega
  | succ q ih =>
    intro hq1 hqm S hS_card hS_edge hS_indep
    rcases eq_or_lt_of_le hq1 with hq_eq | hq2
    · have hq0 : q = 0 := by omega
      subst hq0
      rw [equitablyColorable_one_iff]
      ext x y
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      intro hadj
      obtain ⟨T, hTS, hT, hxT⟩ := hS_indep x.1 x.2
      have hTS_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [hT.card_eq, hS_card]; omega)
      subst hTS_eq
      exact hT.isIndepSet x.2 y.2 hadj.ne hadj
    · by_cases hΔ : (G.induce (S : Set V)).maxDegree ≤ q
      · exact equitablyColorable_succ_of_maxDegree_le hΔ
      · push Not at hΔ
        have hS_pos : 0 < S.card := by rw [hS_card]; nlinarith
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hS_pos
        have hne : Nonempty ↥(S : Set V) := ⟨⟨u₀, hu₀⟩⟩
        obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_maximal_degree_vertex
        have hv_deg : q + 1 ≤ (G.induce (S : Set V)).degree v := by omega
        obtain ⟨T, hTS, hT, hvT⟩ := hS_indep v.1 v.2
        have hS'_edge : #(G.induce ((S \ T : Finset V) : Set V)).edgeFinset ≤
            edgeBudget k m q := by
          have hdrop := card_edgeFinset_induce_sdiff_add_degree_le (G := G) S T v hvT
          exact edgeBudget_pred (by omega) hqm (by omega)
        have hS'_card : (S \ T).card = k * q := by
          rw [Finset.card_sdiff_of_subset hTS, hS_card, hT.card_eq, mul_add_one,
            Nat.add_sub_cancel]
        have hS'_indep : ∀ u ∈ S \ T, ∃ T' ⊆ S \ T, G.IsNIndepSet k T' ∧ u ∈ T' :=
          exists_isNIndepSet_sdiff_of_induce hk hm (by omega) hqm S T hS_card hT hTS hS'_edge
        have hcol' : (G.induce ((S \ T : Finset V) : Set V)).EquitablyColorable q :=
          ih (by omega) (by omega) (S \ T) hS'_card hS'_edge hS'_indep
        exact equitablyColorable_induce_insert_of_sdiff (by omega) S T hTS hT hS_card hcol'

/-- If `3 ≤ k`, `2 * k - 1 ≤ m`, `|V| = k * m`, `G.edgeFinset.card ≤ k * m - 2`, and every
vertex of `G` belongs to an independent `k`-set, then `G` is equitably `m`-colorable. -/
theorem equitablyColorable_of_card_edgeFinset_le_of_forall_mem_isNIndepSet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hedge : G.edgeFinset.card ≤ k * m - 2)
    (hindep : ∀ v : V, ∃ T : Finset V, G.IsNIndepSet k T ∧ v ∈ T) :
    G.EquitablyColorable m := by
  classical
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have huniv_card : (Finset.univ : Finset V).card = k * m := by
    rw [Finset.card_univ, hcard]
  have huniv_edge : #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset ≤
      edgeBudget k m m := by
    rw [e.card_edgeFinset_eq]
    simpa [edgeBudget] using hedge
  have huniv_indep : ∀ u ∈ (Finset.univ : Finset V),
      ∃ T ⊆ Finset.univ, G.IsNIndepSet k T ∧ u ∈ T := fun u _ ↦
    let ⟨T, hT, huT⟩ := hindep u
    ⟨T, Finset.subset_univ T, hT, huT⟩
  have hcol := equitablyColorable_induce_of_budget hk hm m (by omega) le_rfl
    Finset.univ huniv_card huniv_edge huniv_indep
  exact e.equitablyColorable_iff.mp hcol

/-- Partition form of the sparse-graph decomposition: under the same hypotheses, `V` can be
partitioned into `m` pairwise disjoint independent `k`-sets of `G`. -/
theorem exists_indepSet_partition_of_card_edgeFinset_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hedge : G.edgeFinset.card ≤ k * m - 2)
    (hindep : ∀ v : V, ∃ T : Finset V, G.IsNIndepSet k T ∧ v ∈ T) :
    ∃ P : Fin m → Finset V,
      (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (P i : Set V)) ∧
      (⋃ i : Fin m, (P i : Set V)) = Set.univ ∧
      ∀ i : Fin m, G.IsNIndepSet k (P i) := by
  have heq := equitablyColorable_of_card_edgeFinset_le_of_forall_mem_isNIndepSet
    hk hm hcard hedge hindep
  obtain ⟨c, hc⟩ := (equitablyColorable_iff_exists_card_fiber_eq
    (by rw [hcard, mul_comm])).mp heq
  refine ⟨c.fiber, fun i _ j _ hij ↦ ?_, ?_, fun i ↦ ⟨c.isIndepSet_fiber i, hc i⟩⟩
  · change Disjoint (c.fiber i : Set V) (c.fiber j : Set V)
    rw [Finset.disjoint_coe]
    exact c.disjoint_fiber hij
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Coloring.mem_fiber, Set.mem_univ, iff_true]
    exact ⟨c v, rfl⟩

end ClaimOne

/-! ### 3. Structural Dichotomy for Sparse-Complement Graphs -/

section StructuralDichotomy

/-- On a finite vertex type, `n ≤ G.indepNum` holds if and only if `G` contains an
independent set of size `n`. -/
theorem le_indepNum_iff_exists_isNIndepSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} :
    n ≤ G.indepNum ↔ ∃ I : Finset V, G.IsNIndepSet n I := by
  constructor
  · intro hn
    obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨I, hIJ, hI_card⟩ :=
      Finset.exists_subset_card_eq (s := J) (n := n) (by rw [hJ.card_eq]; exact hn)
    exact ⟨I, ⟨hJ.isIndepSet.mono (Finset.coe_subset.mpr hIJ), hI_card⟩⟩
  · rintro ⟨I, hI⟩
    calc
      n = I.card := hI.card_eq.symm
      _ ≤ G.indepNum := hI.isIndepSet.card_le_indepNum

/-- **Structural dichotomy** for sparse-complement graphs without a $K_k$-factor:
if `3 ≤ k`, `2 * k - 1 ≤ m`, `|V| = k * m`, `¬ HasCliqueFactor G k`, and
`Gᶜ.edgeFinset.card ≤ k * m - 2`, then either `m + 1 ≤ G.indepNum` or some vertex of `G` belongs
to no $k$-clique. -/
theorem structural_dichotomy
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype Gᶜ.edgeSet]
    {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hnofac : ¬ HasCliqueFactor G k)
    (hedge : Gᶜ.edgeFinset.card ≤ k * m - 2) :
    m + 1 ≤ G.indepNum ∨ ∃ v : V, ∀ s : Finset V, G.IsNClique k s → v ∉ s := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨_, hall⟩ := hnot
  push Not at hall
  have hindep : ∀ v : V, ∃ T : Finset V, Gᶜ.IsNIndepSet k T ∧ v ∈ T := by
    intro v
    obtain ⟨s, hs, hvs⟩ := hall v
    exact ⟨s, G.isNIndepSet_compl.mpr hs, hvs⟩
  have hcol := equitablyColorable_of_card_edgeFinset_le_of_forall_mem_isNIndepSet
    hk hm hcard hedge hindep
  exact hnofac ((hasCliqueFactor_iff_equitablyColorable_compl (by omega) hcard).mpr hcol)

/-- Independent-set formulation of the structural dichotomy: under the same hypotheses, either `G`
contains an independent set of size `m + 1` or some vertex of `G` belongs to no $k$-clique. -/
theorem structural_dichotomy_isNIndepSet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype Gᶜ.edgeSet]
    {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hnofac : ¬ HasCliqueFactor G k)
    (hedge : Gᶜ.edgeFinset.card ≤ k * m - 2) :
    (∃ I : Finset V, G.IsNIndepSet (m + 1) I) ∨
      ∃ v : V, ∀ s : Finset V, G.IsNClique k s → v ∉ s := by
  rcases structural_dichotomy hk hm hcard hnofac hedge with hα | hv
  · exact Or.inl (le_indepNum_iff_exists_isNIndepSet.mp hα)
  · exact Or.inr hv

end StructuralDichotomy

end Papers.arxiv_2609_21529
