module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Vu, "V-numbers of symbolic powers of
   cover ideals of graphs", arXiv:2608.15268, https://arxiv.org/abs/2608.15268. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2608_15268.BipartiteLocal
public import Papers.arxiv_2608_15268.NonBipartiteLocal

/-!
# Global V-Numbers of Symbolic Powers of Cover Ideals

This module proves the global asymptotic results of Section 3 of the paper: the identity
$\tau(G) = \min_P \gamma_{1,P}$ for non-empty graphs, Lemma `lem:2` (linearity of
$v(J(G)^{(t)})$ for $t \ge n - 2$ when $G$ is bipartite), and Lemma `lem:3` (period-$2$
quasi-linearity of $v(J(G)^{(t)})$ for $t \ge 4n - 5$ when $G$ is non-bipartite), together with
concrete non-vacuity witnesses on `SimpleGraph.pathGraph 4` and `SimpleGraph.cycleGraph 5`.

## Main declarations

* `Papers.«arxiv-2608.15268».vertexCoverNum_eq_iInf_gamma`: $\tau(G) = \min_P \gamma_{1,P}$ for
  any finite graph `G ≠ ⊥`.
* `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite`
  (Lemma `lem:2`): for a finite bipartite graph `G ≠ ⊥` on `n` vertices, `v(J(G)^{(t)})` is
  linear in `t` for all `t ≥ max 1 (n - 2)`.
* `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_quasiLinear_of_not_isBipartite`
  (Lemma `lem:3`): for a finite non-bipartite graph `G` on `n` vertices, `v(J(G)^{(t)})` is
  quasi-linear of period `2` for all `t ≥ 4n - 5`.
* `Papers.«arxiv-2608.15268».pathGraph_four_witness`,
  `Papers.«arxiv-2608.15268».cycleGraph_five_witness`: non-vacuity witnesses showing the standing
  and theorem hypotheses are jointly inhabited on genuine non-degenerate graphs.

## Source correspondence

* `vNumberSymbolic.tex:536` (Section 3): `vertexCoverNum_eq_iInf_gamma`.
* `vNumberSymbolic.tex:531-543` (Lemma `lem:2`):
  `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite`,
  `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite_no_isolated`.
* `vNumberSymbolic.tex:550-564` (Lemma `lem:3`):
  `vNumber_minimalSymbolicPow_coverIdeal_quasiLinear_of_not_isBipartite`.
-/

public section

namespace Papers.arxiv_2608_15268

/-! ### 1. Minimum of gamma_1 equals the vertex cover number -/

section TauGamma

/-- A nonempty graph with no isolated vertices has at least one edge (`G ≠ ⊥`). -/
theorem ne_bot_of_nonempty_not_isIsolated {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : G ≠ ⊥ := by
  intro hbot
  obtain ⟨v⟩ := ‹Nonempty V›
  apply hiso v
  intro w hadj
  rw [hbot, SimpleGraph.bot_adj] at hadj
  exact hadj

/-- Every edge `G.Adj i j` gives `G.vertexCoverNum ≤ gamma 1 G i j`. -/
theorem vertexCoverNum_le_gamma_one {V : Type*} [Fintype V] {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) :
    G.vertexCoverNum ≤ (gamma 1 G i j : ℕ∞) := by
  classical
  obtain ⟨b, hb_tight, hsum⟩ := exists_isPTightCover_sum_eq_gamma (G := G) hij.ne 1
  have hb_cov : IsTCover G 1 b := (isPTightCover_iff.mp hb_tight).1
  let W : Set V := { v : V | 1 ≤ b v }
  have hW_vc : G.IsVertexCover W := by
    intro u v hadj
    have h1 := isTCover_iff.mp hb_cov hadj
    by_cases hu : 1 ≤ b u
    · exact Or.inl hu
    · exact Or.inr (show 1 ≤ b v by omega)
  have hle_enc : G.vertexCoverNum ≤ W.encard := hW_vc.vertexCoverNum_le
  have hW_card : W.encard = ((W.toFinite.toFinset.card : ℕ) : ℕ∞) :=
    W.toFinite.encard_eq_coe_toFinset_card
  have hcard_le : W.toFinite.toFinset.card ≤ ∑ v : V, b v := by
    calc
      W.toFinite.toFinset.card
          = ∑ _ ∈ W.toFinite.toFinset, 1 := by simp
      _ ≤ ∑ v ∈ W.toFinite.toFinset, b v := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          simpa [W] using (Set.Finite.mem_toFinset _).mp hv
      _ ≤ ∑ v : V, b v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [← hsum]
  exact hle_enc.trans (hW_card ▸ Nat.cast_le.mpr hcard_le)

/-- For any finite graph `G ≠ ⊥`, there is an edge `G.Adj i j` achieving
`(gamma 1 G i j : ℕ∞) = G.vertexCoverNum`. -/
theorem exists_adj_gamma_one_eq_vertexCoverNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) :
    ∃ i j : V, G.Adj i j ∧ (gamma 1 G i j : ℕ∞) = G.vertexCoverNum := by
  classical
  obtain ⟨W, hW_card, hW_vc⟩ := G.vertexCoverNum_exists
  have hG_edge : ∃ u v : V, G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    simp [hall u v]
  obtain ⟨u₀, v₀, huv₀⟩ := hG_edge
  have hW_ne : W.Nonempty := by
    rcases hW_vc huv₀ with hu | hv
    · exact ⟨u₀, hu⟩
    · exact ⟨v₀, hv⟩
  obtain ⟨i, hiW⟩ := hW_ne
  have hnot_vc : ¬ G.IsVertexCover (W \ {i}) := by
    intro hvc
    have hle := hvc.vertexCoverNum_le
    have hlt : (W \ {i}).encard < W.encard := by
      have hfin : W.Finite := Set.toFinite W
      have hssub : W \ {i} ⊂ W := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hiW).2 rfl⟩
      rw [hfin.encard_eq_coe_toFinset_card,
        (hfin.subset Set.sdiff_subset).encard_eq_coe_toFinset_card, Nat.cast_lt]
      exact Finset.card_lt_card (Set.Finite.toFinset_ssubset_toFinset.mpr hssub)
    exact not_lt_of_ge (hW_card ▸ hle) hlt
  rw [SimpleGraph.IsVertexCover] at hnot_vc
  push Not at hnot_vc
  obtain ⟨u, v, huv, hu_not, hv_not⟩ := hnot_vc
  have huv_cases : (u = i ∧ v ∉ W) ∨ (v = i ∧ u ∉ W) := by
    rcases hW_vc huv with huW | hvW
    · have hui : u = i := by_contra fun hne_ui ↦ hu_not ⟨huW, hne_ui⟩
      have hv_notW : v ∉ W := fun hvW ↦ hv_not ⟨hvW, fun hvi ↦ huv.ne (hui.trans hvi.symm)⟩
      exact Or.inl ⟨hui, hv_notW⟩
    · have hvi : v = i := by_contra fun hne_vi ↦ hv_not ⟨hvW, hne_vi⟩
      have hu_notW : u ∉ W := fun huW ↦ hu_not ⟨huW, fun hui ↦ huv.ne (hui.trans hvi.symm)⟩
      exact Or.inr ⟨hvi, hu_notW⟩
  obtain ⟨j, hij, hj_notW⟩ : ∃ j : V, G.Adj i j ∧ j ∉ W := by
    rcases huv_cases with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · exact ⟨v, huv, hv⟩
    · exact ⟨u, huv.symm, hu⟩
  let b : V → ℕ := fun w ↦ if w ∈ W then 1 else 0
  have hb_tight : IsPTightCover G i j 1 b := by
    refine isPTightCover_iff.mpr ⟨isTCover_iff.mpr fun x y hxy ↦ ?_, ?_⟩
    · rcases hW_vc hxy with hx | hy
      · have hbx : b x = 1 := by simp [b, hx]
        omega
      · have hby : b y = 1 := by simp [b, hy]
        omega
    · simp [b, hiW, hj_notW]
  have hb_sum : ((∑ w : V, b w : ℕ) : ℕ∞) = G.vertexCoverNum := by
    have hsum_eq : ∑ w : V, b w = W.toFinite.toFinset.card := by
      simp only [b, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp
    rw [hsum_eq, ← W.toFinite.encard_eq_coe_toFinset_card, hW_card]
  refine ⟨i, j, hij, le_antisymm ?_ (vertexCoverNum_le_gamma_one hij)⟩
  rw [← hb_sum]
  exact Nat.cast_le.mpr (gamma_le_of_isPTightCover hb_tight)

/-- For any finite graph `G ≠ ⊥`, $\tau(G) = \min_{P \in E(G)} \gamma_{1,P}(G)$. -/
theorem vertexCoverNum_eq_iInf_gamma {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) :
    G.vertexCoverNum = ⨅ (i : V) (j : V) (_ : G.Adj i j), (gamma 1 G i j : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_
    exact vertexCoverNum_le_gamma_one hij
  · obtain ⟨i, j, hij, heq⟩ := exists_adj_gamma_one_eq_vertexCoverNum hne
    rw [← heq]
    exact iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij))

end TauGamma

/-! ### 2. Global v-number bounds and Lemma `lem:2` (bipartite graphs) -/

section BipartiteGlobal

private lemma localVNumber_coverIdeal_le_card_sub_two {V k : Type*} [Field k] [Fintype V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) ≤
      ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
  classical
  let a : V → ℕ := fun v ↦ if v = i ∨ v = j then 0 else 1
  have ha : IsPAlmostCover G i j 1 a := by
    refine isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩
    · simp [a]
    · by_cases hu : u = i ∨ u = j
      · have hv : ¬ (v = i ∨ v = j) := by
          intro hv
          apply hne
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv.ne rfl).elim
        simp [a, hv]
      · simp [a, hu]
  have hsum : ∑ v : V, a v = Fintype.card V - 2 := by
    have hcard_pair : ({i, j} : Finset V).card = 2 := Finset.card_pair hij.ne
    have hsum_eq : ∑ v : V, a v = (Finset.univ \ ({i, j} : Finset V)).card := by
      have ha_ite : ∀ v : V, a v = if ¬ (v = i ∨ v = j) then 1 else 0 := fun v ↦ by
        by_cases hv : v = i ∨ v = j <;> simp [a, hv]
      simp_rw [ha_ite, ← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun v : V ↦ ¬ (v = i ∨ v = j)) =
          Finset.univ \ ({i, j} : Finset V) := by
        ext v
        simp
      rw [hfil, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_pair]
  have hle := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij (le_refl 1) ha
  rw [minimalSymbolicPow_one_coverIdeal, hsum] at hle
  exact hle

private lemma one_le_localVNumber_coverIdeal_of_ne_edge {V k : Type*} [Field k] [Finite V]
    {G : SimpleGraph V} {i j u v : V} (hij : G.Adj i j) (huv : G.Adj u v)
    (hne : s(u, v) ≠ s(i, j)) :
    (1 : ℕ∞) ≤ localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨a, ha, hasum⟩ := exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij (le_refl 1)
  rw [minimalSymbolicPow_one_coverIdeal] at hasum
  rw [← hasum]
  have ha2 := (isPAlmostCover_iff.mp ha).2 huv hne
  have hle : a u + a v ≤ ∑ w : V, a w := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 : a u + a v = ∑ w ∈ ({u, v} : Finset V), a w := by
      rw [Finset.sum_pair huv.ne]
    rw [hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  exact Nat.cast_le.mpr (ha2.trans hle)

private lemma localVNumber_coverIdeal_nat_eq {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    ((localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat :
        ℕ∞) =
      localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) := by
  have hne := localVNumber_minimalSymbolicPow_coverIdeal_ne_top (k := k) G hij (le_refl 1)
  rw [minimalSymbolicPow_one_coverIdeal] at hne
  exact ENat.natCast_toNat hne

/-- **Lemma `lem:2` (`vNumberSymbolic.tex:531-533`)**:
Let `G ≠ ⊥` be a finite bipartite graph on `n` vertices. Then
`vNumber ((G.coverIdeal k).minimalSymbolicPow t)` becomes a linear function of `t` for all
`t ≥ max 1 (n - 2)`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite {V k : Type*} [Field k]
    [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) (hne : G ≠ ⊥) :
    ∃ a b : ℤ, ∀ t : ℕ, 1 ≤ t → Fintype.card V - 2 ≤ t →
      ∃ m : ℕ, vNumber ((G.coverIdeal k).minimalSymbolicPow t) = m ∧ (m : ℤ) = a * t + b := by
  classical
  let τ : ℕ := G.vertexCoverNum.toNat
  have hτ_coe : (τ : ℕ∞) = G.vertexCoverNum := ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite
  let S : Set ℕ :=
    { m : ℕ | ∃ i j : V, G.Adj i j ∧ gamma 1 G i j = τ ∧
      (m : ℕ∞) = localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) }
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, j₀, hij₀, hγ₀⟩ := exists_adj_gamma_one_eq_vertexCoverNum hne
    have hγ_nat : gamma 1 G i₀ j₀ = τ := Nat.cast_injective (hγ₀.trans hτ_coe.symm)
    refine ⟨(localVNumber (G.coverIdeal k)
        (MvPolynomial.coordVarIdeal k ({i₀, j₀} : Set V))).toNat, i₀, j₀, hij₀, hγ_nat, ?_⟩
    exact localVNumber_coverIdeal_nat_eq G hij₀
  obtain ⟨i₀, j₀, hij₀, hγ₀, hm₀⟩ := Nat.sInf_mem hS_ne
  let m₀ : ℕ := sInf S
  refine ⟨(τ : ℤ), (m₀ : ℤ) - (τ : ℤ), fun t ht htn ↦ ?_⟩
  refine ⟨m₀ + (t - 1) * τ, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · have hP₀_ass : MvPolynomial.coordVarIdeal k ({i₀, j₀} : Set V) ∈
          ((G.coverIdeal k).minimalSymbolicPow t).associatedPrimes := by
        rw [associatedPrimes_minimalSymbolicPow_coverIdeal G ht, associatedPrimes_coverIdeal]
        exact ⟨i₀, j₀, hij₀, rfl⟩
      have hle := vNumber_le_localVNumber hP₀_ass
      rw [localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite hG hij₀ ht, ← hm₀, hγ₀] at hle
      simpa using hle
    · rw [le_vNumber_iff]
      intro P hP
      rw [associatedPrimes_minimalSymbolicPow_coverIdeal G ht, associatedPrimes_coverIdeal] at hP
      obtain ⟨i, j, hij, rfl⟩ := hP
      rw [localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite hG hij ht]
      let mP : ℕ := (localVNumber (G.coverIdeal k)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat
      have hmP : (mP : ℕ∞) =
          localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) :=
        localVNumber_coverIdeal_nat_eq G hij
      rw [← hmP]
      have hτ_le : τ ≤ gamma 1 G i j := by
        have h := vertexCoverNum_le_gamma_one hij
        rw [← hτ_coe] at h
        exact Nat.cast_le.mp h
      by_cases hγeq : gamma 1 G i j = τ
      · have hmP_mem : mP ∈ S := ⟨i, j, hij, hγeq, hmP⟩
        have hm0_le : m₀ ≤ mP := Nat.sInf_le hmP_mem
        have hmul_le : (t - 1) * τ ≤ (t - 1) * gamma 1 G i j := by rw [hγeq]
        exact_mod_cast Nat.add_le_add hm0_le hmul_le
      · have hγ_gt : τ + 1 ≤ gamma 1 G i j := by omega
        have hne_edge : s(i, j) ≠ s(i₀, j₀) := by
          intro hpair
          apply hγeq
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hγ₀
          · rw [gamma_comm]; exact hγ₀
        have hmP_ge1 : 1 ≤ mP := by
          have h1 := one_le_localVNumber_coverIdeal_of_ne_edge (k := k) hij hij₀ hne_edge.symm
          rw [← hmP] at h1
          exact Nat.cast_le.mp h1
        have hm0_le : m₀ ≤ Fintype.card V - 2 := by
          have h2 := localVNumber_coverIdeal_le_card_sub_two (k := k) G hij₀
          rw [← hm₀] at h2
          exact Nat.cast_le.mp h2
        have hmul_le : (t - 1) * (τ + 1) ≤ (t - 1) * gamma 1 G i j :=
          Nat.mul_le_mul_left (t - 1) hγ_gt
        have hstep : m₀ + (t - 1) * τ ≤ mP + (t - 1) * gamma 1 G i j := by
          have hlin : (t - 1) * (τ + 1) = (t - 1) * τ + (t - 1) := by ring
          omega
        exact_mod_cast hstep
  · have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    zify [ht]
    ring

/-- Variant of Lemma `lem:2` under the paper's standing hypothesis that `V` is nonempty and `G`
has no isolated vertices. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite_no_isolated {V k : Type*}
    [Field k] [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ a b : ℤ, ∀ t : ℕ, 1 ≤ t → Fintype.card V - 2 ≤ t →
      ∃ m : ℕ, vNumber ((G.coverIdeal k).minimalSymbolicPow t) = m ∧ (m : ℤ) = a * t + b :=
  vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite hG
    (ne_bot_of_nonempty_not_isIsolated hiso)

end BipartiteGlobal

/-! ### 3. Lemma `lem:3` (non-bipartite graphs) -/

section NonBipartiteGlobal

private lemma isBipartite_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 2) : G.IsBipartite := by
  classical
  by_cases hne : IsEmpty V
  · exact SimpleGraph.IsBipartiteWith.isBipartite (s := ∅) (t := ∅)
      ⟨Set.disjoint_left.mpr fun _ h ↦ h.elim, fun {u} _ ↦ (IsEmpty.false u).elim⟩
  · rw [not_isEmpty_iff] at hne
    obtain ⟨v₀⟩ := hne
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {v₀}) (t := ({v₀} : Set V)ᶜ) ⟨disjoint_compl_right, fun {u w} hadj ↦ ?_⟩
    by_cases hu : u = v₀
    · refine Or.inl ⟨hu, fun hw ↦ hadj.ne (hu.trans hw.symm)⟩
    · by_cases hw : w = v₀
      · exact Or.inr ⟨hu, hw⟩
      · exfalso
        have h3 : ({v₀, u, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hcard3 : ({v₀, u, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hadj.ne]
          simp [Ne.symm hu, Ne.symm hw]
        omega

private lemma localVNumber_minimalSymbolicPow_two_coverIdeal_le {V k : Type*} [Field k] [Fintype V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow 2)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) ≤
      ((2 * Fintype.card V - 3 : ℕ) : ℕ∞) := by
  classical
  let b : V → ℕ := fun v ↦ if v = i then 1 else if v = j then 0 else 2
  have hb : IsPAlmostCover G i j 2 b := by
    refine isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩
    · simp [b, hij.ne.symm]
    · by_cases huj : u = j
      · have hv_ne_i : v ≠ i := by
          intro hvi
          apply hne
          rw [huj, hvi]
          exact Sym2.eq_swap
        have hv_ne_j : v ≠ j := fun hvj ↦ huv.ne (huj.trans hvj.symm)
        simp [b, hv_ne_i, hv_ne_j]
      · by_cases hvj : v = j
        · have hu_ne_i : u ≠ i := by
            intro hui
            apply hne
            rw [hui, hvj]
          have hu_ne_j : u ≠ j := fun huj' ↦ huv.ne (huj'.trans hvj.symm)
          simp [b, hu_ne_i, hu_ne_j]
        · have hbu : 1 ≤ b u := by by_cases hui : u = i <;> simp [b, hui, huj]
          have hbv : 1 ≤ b v := by by_cases hvi : v = i <;> simp [b, hvi, hvj]
          omega
  have hcard2 : 2 ≤ Fintype.card V := by
    have hpair : ({i, j} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_pair hij.ne] at hpair
  have hsum : ∑ v : V, b v = 2 * Fintype.card V - 3 := by
    have hdecomp : ∑ v : V, b v =
        b i + b j + ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v := by
      have hsub : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub, Finset.sum_pair hij.ne]
      ring
    have hrest : ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v = 2 * (Fintype.card V - 2) := by
      have hconst : ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v =
          ∑ _ ∈ Finset.univ \ ({i, j} : Finset V), 2 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hmem := (Finset.mem_sdiff.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        simp [b, hmem.1, hmem.2]
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_pair hij.ne]
      ring
    have hbij : b i + b j = 1 := by simp [b, hij.ne.symm]
    rw [hdecomp, hbij, hrest]
    omega
  have hle := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij (by decide) hb
  rwa [hsum] at hle

private lemma localVNumber_minimalSymbolicPow_three_coverIdeal_le {V k : Type*} [Field k]
    [Fintype V] (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow 3)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) ≤
      ((2 * Fintype.card V - 2 : ℕ) : ℕ∞) := by
  classical
  let b : V → ℕ := fun v ↦ if v = i ∨ v = j then 1 else 2
  have hb : IsPAlmostCover G i j 3 b := by
    refine isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩
    · simp [b]
    · by_cases hu : u = i ∨ u = j
      · have hv : ¬ (v = i ∨ v = j) := by
          intro hv
          apply hne
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv.ne rfl).elim
        simp [b, hu, hv]
      · have hbv : 1 ≤ b v := by by_cases hv : v = i ∨ v = j <;> simp [b, hv]
        have hbu : b u = 2 := by simp [b, hu]
        omega
  have hcard2 : 2 ≤ Fintype.card V := by
    have hpair : ({i, j} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_pair hij.ne] at hpair
  have hsum : ∑ v : V, b v = 2 * Fintype.card V - 2 := by
    have hdecomp : ∑ v : V, b v =
        b i + b j + ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v := by
      have hsub : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub, Finset.sum_pair hij.ne]
      ring
    have hrest : ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v = 2 * (Fintype.card V - 2) := by
      have hconst : ∑ v ∈ Finset.univ \ ({i, j} : Finset V), b v =
          ∑ _ ∈ Finset.univ \ ({i, j} : Finset V), 2 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hmem := (Finset.mem_sdiff.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        simp [b, hmem.1, hmem.2]
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_pair hij.ne]
      ring
    have hbij : b i + b j = 2 := by simp [b]
    rw [hdecomp, hbij, hrest]
    omega
  have hle := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij (by decide) hb
  rwa [hsum] at hle

private lemma sub_one_le_localVNumber_minimalSymbolicPow {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) :
    ((t - 1 : ℕ) : ℕ∞) ≤
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨a, ha, hasum⟩ := exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij ht
  rw [← hasum]
  have ha1 := (isPAlmostCover_iff.mp ha).1
  have hle : a i + a j ≤ ∑ v : V, a v := by
    classical
    rw [← Finset.sum_pair hij.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  exact Nat.cast_le.mpr (ha1 ▸ hle)

private lemma localVNumber_minimalSymbolicPow_nat_eq {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) :
    ((localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat : ℕ∞) =
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) :=
  ENat.natCast_toNat (localVNumber_minimalSymbolicPow_coverIdeal_ne_top (k := k) G hij ht)

/-- **Lemma `lem:3` (`vNumberSymbolic.tex:550-552`)**:
Let `G` be a finite non-bipartite graph on `n` vertices. Then
`vNumber ((G.coverIdeal k).minimalSymbolicPow t)` becomes a quasi-linear function of `t` with period
two for all `t ≥ 4n - 5` (both in explicit `ℚ`-valued periodic-intercept linear form with shared
leading coefficient `d / 2`, and as a period-2 integer progression
`v(J(G)^{(t+2)}) = v(J(G)^{(t)}) + d`). -/
theorem vNumber_minimalSymbolicPow_coverIdeal_quasiLinear_of_not_isBipartite {V k : Type*}
    [Field k] [Fintype V] {G : SimpleGraph V} (hnb : ¬ G.IsBipartite) :
    (∃ c b₀ b₁ : ℚ, ∀ t : ℕ, 4 * Fintype.card V - 5 ≤ t →
      ∃ m : ℕ, vNumber ((G.coverIdeal k).minimalSymbolicPow t) = m ∧
        (m : ℚ) = c * t + (if t % 2 = 0 then b₀ else b₁)) ∧
    (∃ d : ℕ, ∀ t : ℕ, 4 * Fintype.card V - 5 ≤ t →
      vNumber ((G.coverIdeal k).minimalSymbolicPow (t + 2)) =
        vNumber ((G.coverIdeal k).minimalSymbolicPow t) + (d : ℕ∞)) := by
  classical
  have hne : G ≠ ⊥ := fun hbot ↦ hnb (hbot ▸ SimpleGraph.IsBipartite.bot V)
  have hcard3 : 3 ≤ Fintype.card V := by
    by_contra! hlt
    exact hnb (isBipartite_of_card_le_two G (Nat.lt_succ_iff.mp hlt))
  have hG_edge : ∃ i j : V, G.Adj i j := by
    by_contra! hall
    apply hne
    ext u v
    simp [hall u v]
  let Γ : Set ℕ := { g : ℕ | ∃ i j : V, G.Adj i j ∧ gamma 2 G i j = g }
  have hΓ_ne : Γ.Nonempty := by
    obtain ⟨i, j, hij⟩ := hG_edge
    exact ⟨gamma 2 G i j, i, j, hij, rfl⟩
  let d : ℕ := sInf Γ
  have hd_le : ∀ {i j : V}, G.Adj i j → d ≤ gamma 2 G i j := fun {i j} hij ↦
    Nat.sInf_le ⟨i, j, hij, rfl⟩
  let S₀ : Set ℕ :=
    { m : ℕ | ∃ i j : V, G.Adj i j ∧ gamma 2 G i j = d ∧
      (m : ℕ∞) = localVNumber ((G.coverIdeal k).minimalSymbolicPow 2)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) }
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨i, j, hij, hγ⟩ := Nat.sInf_mem hΓ_ne
    refine ⟨(localVNumber ((G.coverIdeal k).minimalSymbolicPow 2)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat, i, j, hij, hγ, ?_⟩
    exact localVNumber_minimalSymbolicPow_nat_eq G hij (by decide)
  obtain ⟨i₀, j₀, hij₀, hγ₀, hm₀⟩ := Nat.sInf_mem hS₀_ne
  let m₀ : ℕ := sInf S₀
  let S₁ : Set ℕ :=
    { m : ℕ | ∃ i j : V, G.Adj i j ∧ gamma 2 G i j = d ∧
      (m : ℕ∞) = localVNumber ((G.coverIdeal k).minimalSymbolicPow 3)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) }
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨i, j, hij, hγ⟩ := Nat.sInf_mem hΓ_ne
    refine ⟨(localVNumber ((G.coverIdeal k).minimalSymbolicPow 3)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat, i, j, hij, hγ, ?_⟩
    exact localVNumber_minimalSymbolicPow_nat_eq G hij (by decide)
  obtain ⟨i₁, j₁, hij₁, hγ₁, hm₁⟩ := Nat.sInf_mem hS₁_ne
  let m₁ : ℕ := sInf S₁
  have hm₀_le : m₀ ≤ 2 * Fintype.card V - 3 := by
    have hle := localVNumber_minimalSymbolicPow_two_coverIdeal_le (k := k) G hij₀
    rw [← hm₀] at hle
    exact Nat.cast_le.mp hle
  have hm₁_le : m₁ ≤ 2 * Fintype.card V - 2 := by
    have hle := localVNumber_minimalSymbolicPow_three_coverIdeal_le (k := k) G hij₁
    rw [← hm₁] at hle
    exact Nat.cast_le.mp hle
  have hformula : ∀ t : ℕ, 4 * Fintype.card V - 5 ≤ t →
      vNumber ((G.coverIdeal k).minimalSymbolicPow t) =
        ((if t % 2 = 0 then m₀ + ((t - 2) / 2) * d else m₁ + ((t - 3) / 2) * d : ℕ) : ℕ∞) := by
    intro t ht_ge
    have ht7 : 7 ≤ t := by omega
    by_cases hev : t % 2 = 0
    · simp only [hev, ↓reduceIte]
      let q : ℕ := (t - 2) / 2
      have ht_eq : t = 2 + 2 * q := by omega
      have hq_ge : 2 * Fintype.card V - 3 ≤ q := by omega
      change vNumber ((G.coverIdeal k).minimalSymbolicPow t) = ((m₀ + q * d : ℕ) : ℕ∞)
      refine le_antisymm ?_ ?_
      · have hP₀_ass : MvPolynomial.coordVarIdeal k ({i₀, j₀} : Set V) ∈
            ((G.coverIdeal k).minimalSymbolicPow t).associatedPrimes := by
          rw [associatedPrimes_minimalSymbolicPow_coverIdeal G (by omega),
            associatedPrimes_coverIdeal]
          exact ⟨i₀, j₀, hij₀, rfl⟩
        have hle := vNumber_le_localVNumber hP₀_ass
        rw [ht_eq, localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul hij₀ (le_refl 2) q,
          ← hm₀, hγ₀, ← ht_eq] at hle
        exact_mod_cast hle
      · rw [le_vNumber_iff]
        intro P hP
        rw [associatedPrimes_minimalSymbolicPow_coverIdeal G (by omega),
          associatedPrimes_coverIdeal] at hP
        obtain ⟨i, j, hij, rfl⟩ := hP
        rw [ht_eq, localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul hij (le_refl 2) q]
        let mP : ℕ := (localVNumber ((G.coverIdeal k).minimalSymbolicPow 2)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat
        have hmP : (mP : ℕ∞) = localVNumber ((G.coverIdeal k).minimalSymbolicPow 2)
            (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) :=
          localVNumber_minimalSymbolicPow_nat_eq G hij (by decide)
        rw [← hmP]
        have hdg := hd_le hij
        by_cases hγeq : gamma 2 G i j = d
        · have hm0_leP : m₀ ≤ mP := Nat.sInf_le ⟨i, j, hij, hγeq, hmP⟩
          have hmul : q * d ≤ q * gamma 2 G i j := by rw [hγeq]
          exact_mod_cast Nat.add_le_add hm0_leP hmul
        · have hγ_gt : d + 1 ≤ gamma 2 G i j := by omega
          have hmP_ge1 : 1 ≤ mP := by
            have h1 := sub_one_le_localVNumber_minimalSymbolicPow (k := k) G hij (by decide : 1 ≤ 2)
            rw [← hmP] at h1
            exact Nat.cast_le.mp h1
          have hmul : q * (d + 1) ≤ q * gamma 2 G i j := Nat.mul_le_mul_left q hγ_gt
          have hstep : m₀ + q * d ≤ mP + q * gamma 2 G i j := by
            have hlin : q * (d + 1) = q * d + q := by ring
            omega
          exact_mod_cast hstep
    · simp only [hev, ↓reduceIte]
      let q : ℕ := (t - 3) / 2
      have ht_eq : t = 3 + 2 * q := by omega
      have hq_ge : 2 * Fintype.card V - 4 ≤ q := by omega
      change vNumber ((G.coverIdeal k).minimalSymbolicPow t) = ((m₁ + q * d : ℕ) : ℕ∞)
      refine le_antisymm ?_ ?_
      · have hP₁_ass : MvPolynomial.coordVarIdeal k ({i₁, j₁} : Set V) ∈
            ((G.coverIdeal k).minimalSymbolicPow t).associatedPrimes := by
          rw [associatedPrimes_minimalSymbolicPow_coverIdeal G (by omega),
            associatedPrimes_coverIdeal]
          exact ⟨i₁, j₁, hij₁, rfl⟩
        have hle := vNumber_le_localVNumber hP₁_ass
        rw [ht_eq, localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul hij₁ (by decide) q,
          ← hm₁, hγ₁, ← ht_eq] at hle
        exact_mod_cast hle
      · rw [le_vNumber_iff]
        intro P hP
        rw [associatedPrimes_minimalSymbolicPow_coverIdeal G (by omega),
          associatedPrimes_coverIdeal] at hP
        obtain ⟨i, j, hij, rfl⟩ := hP
        rw [ht_eq, localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul hij (by decide) q]
        let mP : ℕ := (localVNumber ((G.coverIdeal k).minimalSymbolicPow 3)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V))).toNat
        have hmP : (mP : ℕ∞) = localVNumber ((G.coverIdeal k).minimalSymbolicPow 3)
            (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) :=
          localVNumber_minimalSymbolicPow_nat_eq G hij (by decide)
        rw [← hmP]
        have hdg := hd_le hij
        by_cases hγeq : gamma 2 G i j = d
        · have hm1_leP : m₁ ≤ mP := Nat.sInf_le ⟨i, j, hij, hγeq, hmP⟩
          have hmul : q * d ≤ q * gamma 2 G i j := by rw [hγeq]
          exact_mod_cast Nat.add_le_add hm1_leP hmul
        · have hγ_gt : d + 1 ≤ gamma 2 G i j := by omega
          have hmP_ge2 : 2 ≤ mP := by
            have h2 := sub_one_le_localVNumber_minimalSymbolicPow (k := k) G hij (by decide : 1 ≤ 3)
            rw [← hmP] at h2
            exact Nat.cast_le.mp h2
          have hmul : q * (d + 1) ≤ q * gamma 2 G i j := Nat.mul_le_mul_left q hγ_gt
          have hstep : m₁ + q * d ≤ mP + q * gamma 2 G i j := by
            have hlin : q * (d + 1) = q * d + q := by ring
            omega
          exact_mod_cast hstep
  refine ⟨⟨(d : ℚ) / 2, (m₀ : ℚ) - (d : ℚ), (m₁ : ℚ) - 3 * (d : ℚ) / 2, fun t ht_ge ↦ ?_⟩,
      ⟨d, fun t ht_ge ↦ ?_⟩⟩
  · have ht7 : 7 ≤ t := by omega
    by_cases hev : t % 2 = 0
    · refine ⟨m₀ + ((t - 2) / 2) * d, ?_, ?_⟩
      · simpa [hev] using hformula t ht_ge
      · have ht2 : 2 ≤ t := by omega
        have hdiv : 2 * ((t - 2) / 2) = t - 2 := by omega
        have hdiv_q : (((t - 2) / 2 : ℕ) : ℚ) = ((t : ℚ) - 2) / 2 := by
          have := congrArg (Nat.cast (R := ℚ)) hdiv
          push_cast [ht2] at this
          linarith
        simp only [hev, ↓reduceIte]
        push_cast
        rw [hdiv_q]
        ring
    · refine ⟨m₁ + ((t - 3) / 2) * d, ?_, ?_⟩
      · simpa [hev] using hformula t ht_ge
      · have ht3 : 3 ≤ t := by omega
        have hdiv : 2 * ((t - 3) / 2) = t - 3 := by omega
        have hdiv_q : (((t - 3) / 2 : ℕ) : ℚ) = ((t : ℚ) - 3) / 2 := by
          have := congrArg (Nat.cast (R := ℚ)) hdiv
          push_cast [ht3] at this
          linarith
        simp only [hev, ↓reduceIte]
        push_cast
        rw [hdiv_q]
        ring
  · have ht7 : 7 ≤ t := by omega
    have h1 := hformula t ht_ge
    have h2 := hformula (t + 2) (by omega)
    rw [h1, h2]
    have hmod : (t + 2) % 2 = t % 2 := by omega
    by_cases hev : t % 2 = 0
    · have hev2 : (t + 2) % 2 = 0 := by omega
      have hdiv : (t + 2 - 2) / 2 = (t - 2) / 2 + 1 := by omega
      simp only [hev, hev2, ↓reduceIte, hdiv]
      norm_cast
      ring
    · have hev2 : (t + 2) % 2 ≠ 0 := by omega
      have hdiv : (t + 2 - 3) / 2 = (t - 3) / 2 + 1 := by omega
      simp only [hev, hev2, ↓reduceIte, hdiv]
      norm_cast
      ring

end NonBipartiteGlobal

/-! ### 4. Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete bipartite non-vacuity witness on `P_4` (`SimpleGraph.pathGraph 4` over `ℚ`):
bipartite, non-empty, no isolated vertices, and `v(J(P_4)^{(3)}) = 5`. -/
theorem pathGraph_four_witness :
    (SimpleGraph.pathGraph 4).IsBipartite ∧
      (SimpleGraph.pathGraph 4) ≠ ⊥ ∧
      (∀ v : Fin 4, ¬ (SimpleGraph.pathGraph 4).IsIsolated v) ∧
      vNumber (((SimpleGraph.pathGraph 4).coverIdeal ℚ).minimalSymbolicPow 3) = (5 : ℕ∞) := by
  refine ⟨isBipartite_pathGraph 4, ?_, ?_, ?_⟩
  · intro hbot
    have hadj : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
    rw [hbot, SimpleGraph.bot_adj] at hadj
    exact hadj
  · intro v hiso
    fin_cases v
    · exact hiso 1 (by decide)
    · exact hiso 0 (by decide)
    · exact hiso 1 (by decide)
    · exact hiso 2 (by decide)
  · simpa using vNumber_minimalSymbolicPow_coverIdeal_pathGraph (k := ℚ) (n := 4) (t := 3)
      (by decide) (by decide)

/-- Concrete non-bipartite non-vacuity witness on `C_5` (`SimpleGraph.cycleGraph 5` over `ℚ`):
non-bipartite on 5 vertices with `v(J(C_5)^{(4)}) = 10` and `v(J(C_5)^{(5)}) = 12`. -/
theorem cycleGraph_five_witness :
    ¬ (SimpleGraph.cycleGraph 5).IsBipartite ∧
      vNumber (((SimpleGraph.cycleGraph 5).coverIdeal ℚ).minimalSymbolicPow 4) = (10 : ℕ∞) ∧
      vNumber (((SimpleGraph.cycleGraph 5).coverIdeal ℚ).minimalSymbolicPow 5) = (12 : ℕ∞) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbip
    obtain ⟨U, W, hUW⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
    have h01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    have h12 : (SimpleGraph.cycleGraph 5).Adj 1 2 := by decide
    have h23 : (SimpleGraph.cycleGraph 5).Adj 2 3 := by decide
    have h34 : (SimpleGraph.cycleGraph 5).Adj 3 4 := by decide
    have h40 : (SimpleGraph.cycleGraph 5).Adj 4 0 := by decide
    rcases hUW.mem_of_adj h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have h2 := hUW.symm.mem_of_mem_adj h1 h12
      have h3 := hUW.mem_of_mem_adj h2 h23
      have h4 := hUW.symm.mem_of_mem_adj h3 h34
      have h0' := hUW.mem_of_mem_adj h4 h40
      exact Set.disjoint_left.mp hUW.disjoint h0 h0'
    · have h2 := hUW.mem_of_mem_adj h1 h12
      have h3 := hUW.symm.mem_of_mem_adj h2 h23
      have h4 := hUW.mem_of_mem_adj h3 h34
      have h0' := hUW.symm.mem_of_mem_adj h4 h40
      exact Set.disjoint_left.mp hUW.disjoint h0' h0
  · simpa using vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even (k := ℚ) (m := 2)
      (q := 2) (by decide) (by decide)
  · simpa using vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd (k := ℚ) (m := 2)
      (q := 2) (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2608_15268

end
