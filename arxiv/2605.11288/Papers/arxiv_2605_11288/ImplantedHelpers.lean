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

/-!
# Auxiliary Subgraphs for Finding Implanted $4$-Cycles

Formalization of Section 5.2 Lemma 9 (`lm:covervtxs`) and Lemma 10 (`lm:closeC4`) of
Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), inside
`namespace Papers.arxiv_2605_11288` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Covering vertices with dense-$C_4$ edges (`exists_subgraph_cover_manyC4`)**:
   given $T \subseteq S$ with $|T| \ge n^{1 - \eta}$ such that distinct vertices in $S$ share
   at least $n^{1 - \zeta} + 1$ common neighbors, constructs a subgraph $G' \le G$ with
   $d_{G'}(v) \ge n^{1 - 2\zeta}$ for all $v \in S$ and $|M_{G,\zeta}(e) \cap T| \ge n^{1 - 2\eta}$
   for all $e \in E(G')$.
2. **Closing edges with many $C_4$'s into edge sets (`exists_subgraph_close_manyC4`)**:
   given pairwise disjoint edge sets $E_1, \dots, E_\ell \subseteq E(G)$ with
   $\ell \ge n^{1-3\eta}/2$ and $|S \setminus M_{G,\zeta}(E_i)| \le n^{1-\eta}$, finds an
   exceptional set $B \subseteq S$ of size at most $2 n^{1-\eta}$ and a subgraph $G' \le G$
   with $d_{G'}(v) \ge n^{1-2\zeta}$ for all $v \in S \setminus B$ such that every $e \in E(G')$
   forms a $C_4$ with at least $n^{1-4\eta}$ edges of $\bigcup_i E_i$.

## Main declarations

- `Papers.arxiv_2605_11288.exists_subgraph_cover_manyC4`
- `Papers.arxiv_2605_11288.exists_subgraph_close_manyC4`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.2, Lemma 9 (`lm:covervtxs`, `main.tex:856-887`),
  - Section 5.2, Lemma 10 (`lm:closeC4`, `main.tex:890-922`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set SimpleGraph

namespace Papers.arxiv_2605_11288

/-! ### Section 1: Asymptotic Power Bounds and Counting Helpers -/

section Helpers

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

private lemma ncard_diff_singleton_add_one {α : Type*} [Finite α] (A : Set α) (x : α) :
    A.ncard ≤ (A \ {x}).ncard + 1 := by
  have hsub : A ⊆ insert x (A \ {x}) := by
    intro y hy
    by_cases hyx : y = x
    · exact hyx ▸ mem_insert y _
    · exact mem_insert_of_mem x ⟨hy, hyx⟩
  exact (ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_insert_le x (A \ {x}))

private lemma two_le_ncard_exists_ne {α : Type*} [Finite α] {T : Set α} (hT : 2 ≤ T.ncard)
    (v : α) : ∃ w ∈ T, w ≠ v := by
  by_contra h
  push Not at h
  have hsub : T ⊆ {v} := fun w hw ↦ h w hw
  have hle : T.ncard ≤ 1 := (ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  omega

end Helpers

/-! ### Section 2: Lemma 9 (`lm:covervtxs`) -/

section CoverManyC4

private lemma exists_subgraph_cover_manyC4_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S T : Set V} {ζ : ℝ} (v u : V) (hvS : v ∈ S) (huG : u ∈ G.neighborSet v)
    (hTS : T ⊆ S)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤ ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ)) :
    ((G.neighborSet u ∩ T).ncard : ℝ) - 1 ≤ ((manyC4Verts G ζ s(u, v) ∩ T).ncard : ℝ) := by
  have hadj_uv : G.Adj u v := huG.symm
  have hedge_uv : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj_uv
  have hsub : (G.neighborSet u ∩ T) \ {v} ⊆ manyC4Verts G ζ s(u, v) ∩ T := by
    intro z hz
    rcases hz with ⟨⟨hzu, hzT⟩, hzv⟩
    have hadj_uz : G.Adj u z := hzu
    have hzu_ne : z ≠ u := hadj_uz.ne'
    refine ⟨mem_manyC4Verts_iff.mpr ⟨hedge_uv, ?_, ?_⟩, hzT⟩
    · simp only [Sym2.mem_iff, not_or]
      exact ⟨hzu_ne, hzv⟩
    · have hc := hcommon v hvS z (hTS hzT) (Ne.symm hzv)
      have hsub_w : (G.neighborSet v ∩ G.neighborSet z) \ {u} ⊆
          {w : V | FormsC4 G s(u, v) s(z, w)} := by
        intro w hw
        rcases hw with ⟨⟨hwv, hwz⟩, hwu⟩
        have hadj_vw : G.Adj v w := hwv
        have hadj_zw : G.Adj z w := hwz
        refine formsC4_mk_iff.mpr ⟨hadj_uv, hadj_zw, ?_, .inr ⟨hadj_vw, hadj_uz.symm⟩⟩
        rw [disjointEdges_mk_iff]
        exact ⟨hzu_ne.symm, Ne.symm hwu, Ne.symm hzv, hadj_vw.ne⟩
      have hcard_diff : (Fintype.card V : ℝ) ^ (1 - ζ) ≤
          (((G.neighborSet v ∩ G.neighborSet z) \ {u}).ncard : ℝ) := by
        have hnat := ncard_diff_singleton_add_one (G.neighborSet v ∩ G.neighborSet z) u
        have hreal : ((G.neighborSet v ∩ G.neighborSet z).ncard : ℝ) ≤
            (((G.neighborSet v ∩ G.neighborSet z) \ {u}).ncard : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      have hle_forms : (((G.neighborSet v ∩ G.neighborSet z) \ {u}).ncard : ℝ) ≤
          ({w : V | FormsC4 G s(u, v) s(z, w)}.ncard : ℝ) := by
        exact_mod_cast ncard_le_ncard hsub_w (Set.toFinite _)
      exact hcard_diff.trans hle_forms
  have hnat_diff : (G.neighborSet u ∩ T).ncard ≤ ((G.neighborSet u ∩ T) \ {v}).ncard + 1 :=
    ncard_diff_singleton_add_one (G.neighborSet u ∩ T) v
  have hnat_sub : ((G.neighborSet u ∩ T) \ {v}).ncard ≤ (manyC4Verts G ζ s(u, v) ∩ T).ncard :=
    ncard_le_ncard hsub (Set.toFinite _)
  have hreal : ((G.neighborSet u ∩ T).ncard : ℝ) ≤
      ((manyC4Verts G ζ s(u, v) ∩ T).ncard : ℝ) + 1 := by
    exact_mod_cast hnat_diff.trans (Nat.add_le_add_right hnat_sub 1)
  linarith

/-- Given $0 < 1/n \ll \zeta \le \eta / 2 < 1/4$ and subsets $T \subseteq S \subseteq V(G)$
with $|T| \ge n^{1-\eta}$ such that every pair of distinct vertices in $S$ has at least
$n^{1-\zeta} + 1$ common neighbors, there exists a subgraph $G' \le G$ with
$d_{G'}(v) \ge n^{1-2\zeta}$ for every $v \in S$ and $|M_{G,\zeta}(e) \cap T| \ge n^{1-2\eta}$
for every $e \in E(G')$. -/
theorem exists_subgraph_cover_manyC4 (ζ η : ℝ) (hζ0 : 0 < ζ) (hζη : ζ ≤ η / 2)
    (hη : η < 1 / 2) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (S T : Set V),
      n₀ ≤ Fintype.card V →
      T ⊆ S →
      (Fintype.card V : ℝ) ^ (1 - η) ≤ (T.ncard : ℝ) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤
          ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) →
      ∃ G' : SimpleGraph V,
        G' ≤ G ∧
        (∀ v ∈ S, (Fintype.card V : ℝ) ^ (1 - 2 * ζ) ≤ ((G'.neighborSet v).ncard : ℝ)) ∧
        (∀ e ∈ G'.edgeSet,
          (Fintype.card V : ℝ) ^ (1 - 2 * η) ≤ ((manyC4Verts G ζ e ∩ T).ncard : ℝ)) := by
  have hη0 : 0 < η := by linarith
  have h1η : 0 < 1 - η := by linarith
  have h12η : 0 < 1 - 2 * η := by linarith
  have h12ζ : 0 ≤ 1 - 2 * ζ := by linarith
  have hα₁ : 0 < ζ * (1 - 2 * η) := mul_pos hζ0 h12η
  have hα₂ : 0 < (1 - η) * (1 - 2 * ζ) - (1 - 2 * η) := by nlinarith
  obtain ⟨n₁, hn₁_pos, hn₁⟩ := exists_nat_rpow_ge h1η 2
  obtain ⟨n₂, _, hn₂⟩ := exists_nat_rpow_ge hζ0 2
  obtain ⟨n₃, _, hn₃⟩ := exists_nat_rpow_ge hα₁ 2
  obtain ⟨n₄, _, hn₄⟩ := exists_nat_rpow_ge hα₂ 2
  refine ⟨max n₁ (max n₂ (max n₃ n₄)), ?_⟩
  intro V _ G S T hn hTS hTcard hcommon
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le hn₁_pos ((le_max_left _ _).trans hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow1η : (2 : ℝ) ≤ (n : ℝ) ^ (1 - η) := hn₁ n ((le_max_left _ _).trans hn)
  have hpowζ : (2 : ℝ) ≤ (n : ℝ) ^ ζ :=
    hn₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hpowα₁ : (2 : ℝ) ≤ (n : ℝ) ^ (ζ * (1 - 2 * η)) :=
    hn₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hpowα₂ : (2 : ℝ) ≤ (n : ℝ) ^ ((1 - η) * (1 - 2 * ζ) - (1 - 2 * η)) :=
    hn₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hT2 : 2 ≤ T.ncard := by
    have h2r : (2 : ℝ) ≤ (T.ncard : ℝ) := hpow1η.trans hTcard
    exact_mod_cast h2r
  have hTpos : (0 : ℝ) < (T.ncard : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hT2
  let N : V → Set V := fun v ↦
    {u ∈ G.neighborSet v | (T.ncard : ℝ) ^ (1 - 2 * ζ) ≤ ((G.neighborSet u ∩ T).ncard : ℝ)}
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ (v ∈ S ∧ u ∈ N v) ∨ (u ∈ S ∧ v ∈ N u)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h1 | h2
        · exact .inr h1
        · exact .inl h2⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨_, hu⟩ | ⟨_, hu⟩
        · exact G.loopless.irrefl u hu.1
        · exact G.loopless.irrefl u hu.1⟩ }
  have hG'G : G' ≤ G := by
    intro u v h
    rcases h with ⟨_, hu, _⟩ | ⟨_, hv, _⟩
    · exact hu.symm
    · exact hv
  refine ⟨G', hG'G, ?_, ?_⟩
  · intro v hvS
    have hdouble : ∑ w ∈ T.toFinset, (G.neighborSet w ∩ G.neighborSet v).ncard =
        ∑ u ∈ (G.neighborSet v).toFinset, (G.neighborSet u ∩ T).ncard := by
      have hL : ∀ w : V, (G.neighborSet w ∩ G.neighborSet v).ncard =
          ∑ u ∈ (G.neighborSet v).toFinset, if G.Adj u w then 1 else 0 := by
        intro w
        have hset : (↑((G.neighborSet v).toFinset.filter fun u ↦ G.Adj u w) : Set V) =
            G.neighborSet w ∩ G.neighborSet v := by
          ext u
          simp [SimpleGraph.adj_comm, and_comm]
        rw [← hset, ncard_coe_finset, Finset.card_filter]
      have hR : ∀ u : V, (G.neighborSet u ∩ T).ncard =
          ∑ w ∈ T.toFinset, if G.Adj u w then 1 else 0 := by
        intro u
        have hset : (↑(T.toFinset.filter fun w ↦ G.Adj u w) : Set V) =
            G.neighborSet u ∩ T := by
          ext w
          simp [and_comm]
        rw [← hset, ncard_coe_finset, Finset.card_filter]
      simp_rw [hL, hR]
      exact Finset.sum_comm
    have hw_lower : ∀ w ∈ T.toFinset,
        (n : ℝ) ^ (1 - ζ) ≤ ((G.neighborSet w ∩ G.neighborSet v).ncard : ℝ) := by
      intro w hw
      rw [mem_toFinset] at hw
      by_cases hwv : w = v
      · obtain ⟨w', hw'T, hw'ne⟩ := two_le_ncard_exists_ne hT2 v
        have hc := hcommon w' (hTS hw'T) v hvS hw'ne
        have hsub : G.neighborSet w' ∩ G.neighborSet v ⊆ G.neighborSet w ∩ G.neighborSet v := by
          intro x hx
          exact ⟨hwv ▸ hx.2, hx.2⟩
        have hle : ((G.neighborSet w' ∩ G.neighborSet v).ncard : ℝ) ≤
            ((G.neighborSet w ∩ G.neighborSet v).ncard : ℝ) := by
          exact_mod_cast ncard_le_ncard hsub (Set.toFinite _)
        linarith
      · have hc := hcommon w (hTS hw) v hvS hwv
        linarith
    have hLHS_lower : (T.ncard : ℝ) * (n : ℝ) ^ (1 - ζ) ≤
        ∑ w ∈ T.toFinset, ((G.neighborSet w ∩ G.neighborSet v).ncard : ℝ) := by
      calc
        (T.ncard : ℝ) * (n : ℝ) ^ (1 - ζ) = ∑ _w ∈ T.toFinset, (n : ℝ) ^ (1 - ζ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card']
        _ ≤ ∑ w ∈ T.toFinset, ((G.neighborSet w ∩ G.neighborSet v).ncard : ℝ) :=
          Finset.sum_le_sum hw_lower
    have hNv_sub : N v ⊆ G'.neighborSet v := fun u hu ↦ .inr ⟨hvS, hu⟩
    have hNv_le : ((N v).ncard : ℝ) ≤ ((G'.neighborSet v).ncard : ℝ) := by
      exact_mod_cast ncard_le_ncard hNv_sub (Set.toFinite _)
    have hRHS_upper : ∑ u ∈ (G.neighborSet v).toFinset, ((G.neighborSet u ∩ T).ncard : ℝ) ≤
        ((G'.neighborSet v).ncard : ℝ) * (T.ncard : ℝ) +
          (n : ℝ) * (T.ncard : ℝ) ^ (1 - 2 * ζ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (G.neighborSet v).toFinset (· ∈ N v)]
      have hpart1 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ N v),
            ((G.neighborSet u ∩ T).ncard : ℝ) ≤
          ((G'.neighborSet v).ncard : ℝ) * (T.ncard : ℝ) := by
        have hsum1 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ N v),
              ((G.neighborSet u ∩ T).ncard : ℝ) ≤
            ∑ _u ∈ (G.neighborSet v).toFinset.filter (· ∈ N v), (T.ncard : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          exact_mod_cast ncard_le_ncard inter_subset_right (Set.toFinite _)
        have hfilt_le : (((G.neighborSet v).toFinset.filter (· ∈ N v)).card : ℝ) ≤
            ((N v).ncard : ℝ) := by
          have hsub1 : (↑((G.neighborSet v).toFinset.filter (· ∈ N v)) : Set V) ⊆ N v := by
            intro u hu
            simp only [Finset.coe_filter, mem_ofPred_eq] at hu
            exact hu.2
          have hnc : ((G.neighborSet v).toFinset.filter (· ∈ N v)).card ≤ (N v).ncard := by
            rw [← ncard_coe_finset]
            exact ncard_le_ncard hsub1 (Set.toFinite _)
          exact_mod_cast hnc
        calc
          ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ N v),
              ((G.neighborSet u ∩ T).ncard : ℝ) ≤
            (((G.neighborSet v).toFinset.filter (· ∈ N v)).card : ℝ) * (T.ncard : ℝ) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using hsum1
          _ ≤ ((N v).ncard : ℝ) * (T.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right hfilt_le hTpos.le
          _ ≤ ((G'.neighborSet v).ncard : ℝ) * (T.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right hNv_le hTpos.le
      have hpart2 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ N v),
            ((G.neighborSet u ∩ T).ncard : ℝ) ≤
          (n : ℝ) * (T.ncard : ℝ) ^ (1 - 2 * ζ) := by
        have hsum2 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ N v),
              ((G.neighborSet u ∩ T).ncard : ℝ) ≤
            ∑ _u ∈ (G.neighborSet v).toFinset.filter (· ∉ N v),
              (T.ncard : ℝ) ^ (1 - 2 * ζ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          simp only [Finset.mem_filter, mem_toFinset] at hu
          have hnot : ¬ (T.ncard : ℝ) ^ (1 - 2 * ζ) ≤
              ((G.neighborSet u ∩ T).ncard : ℝ) := fun hge ↦ hu.2 ⟨hu.1, hge⟩
          exact le_of_not_ge hnot
        have hcard2 : (((G.neighborSet v).toFinset.filter (· ∉ N v)).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        have hpow_nn : 0 ≤ (T.ncard : ℝ) ^ (1 - 2 * ζ) := Real.rpow_nonneg hTpos.le _
        calc
          ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ N v),
              ((G.neighborSet u ∩ T).ncard : ℝ) ≤
            (((G.neighborSet v).toFinset.filter (· ∉ N v)).card : ℝ) *
              (T.ncard : ℝ) ^ (1 - 2 * ζ) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using hsum2
          _ ≤ (n : ℝ) * (T.ncard : ℝ) ^ (1 - 2 * ζ) :=
            mul_le_mul_of_nonneg_right hcard2 hpow_nn
      exact add_le_add hpart1 hpart2
    have hcomb : (T.ncard : ℝ) * (n : ℝ) ^ (1 - ζ) ≤
        ((G'.neighborSet v).ncard : ℝ) * (T.ncard : ℝ) +
          (n : ℝ) * (T.ncard : ℝ) ^ (1 - 2 * ζ) := by
      have hd_real : ∑ w ∈ T.toFinset, ((G.neighborSet w ∩ G.neighborSet v).ncard : ℝ) =
          ∑ u ∈ (G.neighborSet v).toFinset, ((G.neighborSet u ∩ T).ncard : ℝ) := by
        exact_mod_cast hdouble
      linarith
    have hTsplit : (T.ncard : ℝ) ^ (1 - 2 * ζ) =
        (T.ncard : ℝ) * (T.ncard : ℝ) ^ (-2 * ζ) := by
      rw [show (1 - 2 * ζ : ℝ) = 1 + (-2 * ζ) by ring, Real.rpow_add hTpos, Real.rpow_one]
    have hcancel : (n : ℝ) ^ (1 - ζ) ≤
        ((G'.neighborSet v).ncard : ℝ) + (n : ℝ) * (T.ncard : ℝ) ^ (-2 * ζ) := by
      rw [hTsplit] at hcomb
      have hmul : (n : ℝ) ^ (1 - ζ) * (T.ncard : ℝ) ≤
          (((G'.neighborSet v).ncard : ℝ) + (n : ℝ) * (T.ncard : ℝ) ^ (-2 * ζ)) *
            (T.ncard : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hTpos
    have hTneg : (T.ncard : ℝ) ^ (-2 * ζ) ≤ (n : ℝ) ^ ((1 - η) * (-2 * ζ)) := by
      have h1 : (T.ncard : ℝ) ^ (-2 * ζ) ≤ ((n : ℝ) ^ (1 - η)) ^ (-2 * ζ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_rpos _) hTcard (by linarith)
      rwa [← Real.rpow_mul hn_rpos.le] at h1
    have hrem : (n : ℝ) * (T.ncard : ℝ) ^ (-2 * ζ) ≤ (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) := by
      calc
        (n : ℝ) * (T.ncard : ℝ) ^ (-2 * ζ) ≤ (n : ℝ) * (n : ℝ) ^ ((1 - η) * (-2 * ζ)) :=
          mul_le_mul_of_nonneg_left hTneg hn_rpos.le
        _ = (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) := by
          rw [show (1 - 2 * ζ + 2 * ζ * η : ℝ) = 1 + (1 - η) * (-2 * ζ) by ring,
            Real.rpow_add hn_rpos, Real.rpow_one]
    have hhalf1 : (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ (1 - ζ) / 2 := by
      have hpow : 2 * (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ (1 - ζ) := by
        calc
          2 * (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ ζ * (n : ℝ) ^ (1 - 2 * ζ) :=
            mul_le_mul_of_nonneg_right hpowζ (Real.rpow_nonneg hn_rpos.le _)
          _ = (n : ℝ) ^ (1 - ζ) := by
            rw [← Real.rpow_add hn_rpos, show ζ + (1 - 2 * ζ) = 1 - ζ by ring]
      linarith
    have hhalf2 : (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) ≤ (n : ℝ) ^ (1 - ζ) / 2 := by
      have hpow : 2 * (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) ≤ (n : ℝ) ^ (1 - ζ) := by
        calc
          2 * (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) ≤
              (n : ℝ) ^ (ζ * (1 - 2 * η)) * (n : ℝ) ^ (1 - 2 * ζ + 2 * ζ * η) :=
            mul_le_mul_of_nonneg_right hpowα₁ (Real.rpow_nonneg hn_rpos.le _)
          _ = (n : ℝ) ^ (1 - ζ) := by
            rw [← Real.rpow_add hn_rpos,
              show ζ * (1 - 2 * η) + (1 - 2 * ζ + 2 * ζ * η) = 1 - ζ by ring]
      linarith
    linarith
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hedge_bound : ∀ {v u : V}, v ∈ S → u ∈ N v →
        (n : ℝ) ^ (1 - 2 * η) ≤ ((manyC4Verts G ζ s(u, v) ∩ T).ncard : ℝ) := by
      intro v u hvS huNv
      have h1 : ((G.neighborSet u ∩ T).ncard : ℝ) - 1 ≤
          ((manyC4Verts G ζ s(u, v) ∩ T).ncard : ℝ) :=
        exists_subgraph_cover_manyC4_aux G v u hvS huNv.1 hTS hcommon
      have h2 : ((n : ℝ) ^ (1 - η)) ^ (1 - 2 * ζ) ≤ (T.ncard : ℝ) ^ (1 - 2 * ζ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn_rpos.le _) hTcard h12ζ
      rw [← Real.rpow_mul hn_rpos.le] at h2
      have h3 : (n : ℝ) ^ (1 - 2 * η) + 1 ≤ (n : ℝ) ^ ((1 - η) * (1 - 2 * ζ)) := by
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * η) :=
          Real.one_le_rpow hn_ge1 h12η.le
        have hpow : 2 * (n : ℝ) ^ (1 - 2 * η) ≤ (n : ℝ) ^ ((1 - η) * (1 - 2 * ζ)) := by
          calc
            2 * (n : ℝ) ^ (1 - 2 * η) ≤
                (n : ℝ) ^ ((1 - η) * (1 - 2 * ζ) - (1 - 2 * η)) * (n : ℝ) ^ (1 - 2 * η) :=
              mul_le_mul_of_nonneg_right hpowα₂ (Real.rpow_nonneg hn_rpos.le _)
            _ = (n : ℝ) ^ ((1 - η) * (1 - 2 * ζ)) := by
              rw [← Real.rpow_add hn_rpos,
                show ((1 - η) * (1 - 2 * ζ) - (1 - 2 * η)) + (1 - 2 * η) =
                  (1 - η) * (1 - 2 * ζ) by ring]
        linarith
      have h4 : (T.ncard : ℝ) ^ (1 - 2 * ζ) ≤ ((G.neighborSet u ∩ T).ncard : ℝ) := huNv.2
      linarith
    rcases he with ⟨hyS, hxNy⟩ | ⟨hxS, hyNx⟩
    · exact hedge_bound hyS hxNy
    · rw [Sym2.eq_swap]
      exact hedge_bound hxS hyNx

end CoverManyC4

/-! ### Section 3: Lemma 10 (`lm:closeC4`) -/

section CloseManyC4

/-- Given $0 < 1/n \ll \zeta < \eta < 1/4$, a vertex set $S \subseteq V(G)$, and pairwise
disjoint edge sets $E_1, \dots, E_\ell \subseteq E(G)$ with $\ell \ge n^{1-3\eta}/2$ and
$|S \setminus M_{G,\zeta}(E_i)| \le n^{1-\eta}$ for all $i$, there exist $G' \le G$ and
$B \subseteq S$ with $|B| \le 2n^{1-\eta}$, $d_{G'}(v) \ge n^{1-2\zeta}$ for all
$v \in S \setminus B$, and every $e \in E(G')$ forming a $C_4$ with at least $n^{1-4\eta}$
edges of $\bigcup_i E_i$. -/
theorem exists_subgraph_close_manyC4 (ζ η : ℝ) (hζ0 : 0 < ζ) (hζη : ζ < η)
    (hη : η < 1 / 4) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
      {ℓ : ℕ} (E : Fin ℓ → Set (Sym2 V)),
      n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ (1 - 3 * η) / 2 ≤ (ℓ : ℝ) →
      (∀ i, E i ⊆ G.edgeSet) →
      Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
      (∀ i, ((S \ manyC4SetVerts G ζ (E i)).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η)) →
      ∃ G' : SimpleGraph V, ∃ B : Set V,
        G' ≤ G ∧
        B ⊆ S ∧
        (B.ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 - η) ∧
        (∀ v ∈ S \ B, (Fintype.card V : ℝ) ^ (1 - 2 * ζ) ≤ ((G'.neighborSet v).ncard : ℝ)) ∧
        (∀ e ∈ G'.edgeSet,
          (Fintype.card V : ℝ) ^ (1 - 4 * η) ≤
            (({e' ∈ ⋃ i, E i | FormsC4 G e e'}).ncard : ℝ)) := by
  have hηζ : 0 < η - ζ := by linarith
  obtain ⟨n₁, hn₁_pos, hn₁⟩ := exists_nat_rpow_ge hζ0 4
  obtain ⟨n₂, _, hn₂⟩ := exists_nat_rpow_ge hηζ 8
  refine ⟨max n₁ n₂, ?_⟩
  intro V _ G S ℓ E hn hℓ _hE hdisj hmiss
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le hn₁_pos ((le_max_left _ _).trans hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h13η : 0 < 1 - 3 * η := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hpow13η : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 3 * η) := Real.one_le_rpow hn_ge1 h13η.le
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hpowζ : (4 : ℝ) ≤ (n : ℝ) ^ ζ := hn₁ n ((le_max_left _ _).trans hn)
  have hpowηζ : (8 : ℝ) ≤ (n : ℝ) ^ (η - ζ) := hn₂ n ((le_max_right _ _).trans hn)
  let B : Set V :=
    {v ∈ S | (ℓ : ℝ) / 2 ≤ (({i : Fin ℓ | v ∉ manyC4SetVerts G ζ (E i)}).ncard : ℝ)}
  let Nvi : V → Fin ℓ → Set V := fun v i ↦
    {u ∈ G.neighborSet v | ∃ e ∈ E i, FormsC4 G s(u, v) e}
  let Nv : V → Set V := fun v ↦
    {u ∈ G.neighborSet v | (n : ℝ) ^ (1 - 4 * η) ≤ (({i : Fin ℓ | u ∈ Nvi v i}).ncard : ℝ)}
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ (v ∈ S \ B ∧ u ∈ Nv v) ∨ (u ∈ S \ B ∧ v ∈ Nv u)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h1 | h2
        · exact .inr h1
        · exact .inl h2⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨_, hu⟩ | ⟨_, hu⟩
        · exact G.loopless.irrefl u hu.1
        · exact G.loopless.irrefl u hu.1⟩ }
  have hG'G : G' ≤ G := by
    intro u v h
    rcases h with ⟨_, hu, _⟩ | ⟨_, hv, _⟩
    · exact hu.symm
    · exact hv
  have hBS : B ⊆ S := fun _ hv ↦ hv.1
  have hBcard : (B.ncard : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) := by
    have hdoubleB :
        ∑ v ∈ B.toFinset, (Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card =
          ∑ i : Fin ℓ, (B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hBL : (B.ncard : ℝ) * ((ℓ : ℝ) / 2) ≤
        ∑ v ∈ B.toFinset,
          ((Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) := by
      have hterm : ∀ v ∈ B.toFinset, (ℓ : ℝ) / 2 ≤
          ((Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) := by
        intro v hv
        rw [mem_toFinset] at hv
        have heq : {i : Fin ℓ | v ∉ manyC4SetVerts G ζ (E i)} =
            ↑(Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)) := by
          ext i
          simp
        have hnc : ({i : Fin ℓ | v ∉ manyC4SetVerts G ζ (E i)}).ncard =
            (Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card := by
          rw [heq, ncard_coe_finset]
        rw [← hnc]
        exact hv.2
      calc
        (B.ncard : ℝ) * ((ℓ : ℝ) / 2) = ∑ _v ∈ B.toFinset, ((ℓ : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card']
        _ ≤ ∑ v ∈ B.toFinset,
            ((Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) :=
          Finset.sum_le_sum hterm
    have hBR : ∑ i : Fin ℓ,
          ((B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) ≤
        (ℓ : ℝ) * (n : ℝ) ^ (1 - η) := by
      have hterm : ∀ i : Fin ℓ,
          ((B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) ≤
            (n : ℝ) ^ (1 - η) := by
        intro i
        have hsub : (↑(B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)) : Set V) ⊆
            S \ manyC4SetVerts G ζ (E i) := by
          intro v hv
          simp only [Finset.coe_filter, mem_ofPred_eq, mem_toFinset] at hv
          exact ⟨hBS hv.1, hv.2⟩
        have hnc : (B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card ≤
            (S \ manyC4SetVerts G ζ (E i)).ncard := by
          rw [← ncard_coe_finset]
          exact ncard_le_ncard hsub (Set.toFinite _)
        exact le_trans (by exact_mod_cast hnc) (hmiss i)
      calc
        ∑ i : Fin ℓ, ((B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) ≤
            ∑ _i : Fin ℓ, (n : ℝ) ^ (1 - η) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (ℓ : ℝ) * (n : ℝ) ^ (1 - η) := by simp
    have hd_real : ∑ v ∈ B.toFinset,
          ((Finset.univ.filter fun i : Fin ℓ ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) =
        ∑ i : Fin ℓ, ((B.toFinset.filter fun v ↦ v ∉ manyC4SetVerts G ζ (E i)).card : ℝ) := by
      exact_mod_cast hdoubleB
    have hprod : (B.ncard : ℝ) * ((ℓ : ℝ) / 2) ≤ (2 * (n : ℝ) ^ (1 - η)) * ((ℓ : ℝ) / 2) := by
      linarith
    exact le_of_mul_le_mul_right hprod (div_pos hℓ_rpos (by norm_num))
  refine ⟨G', B, hG'G, hBS, hBcard, ?_, ?_⟩
  · intro v hvSB
    rcases hvSB with ⟨hvS, hvnotB⟩
    let Igood : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ v ∈ manyC4SetVerts G ζ (E i)
    let Ibad : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ v ∉ manyC4SetVerts G ζ (E i)
    have hIbad_lt : (Ibad.card : ℝ) < (ℓ : ℝ) / 2 := by
      have heq : {i : Fin ℓ | v ∉ manyC4SetVerts G ζ (E i)} = ↑Ibad := by
        ext i
        simp [Ibad]
      have hnc : ({i : Fin ℓ | v ∉ manyC4SetVerts G ζ (E i)}).ncard = Ibad.card := by
        rw [heq, ncard_coe_finset]
      have hnot : ¬ (ℓ : ℝ) / 2 ≤ (Ibad.card : ℝ) := by
        intro hge
        rw [← hnc] at hge
        exact hvnotB ⟨hvS, hge⟩
      exact lt_of_not_ge hnot
    have hIgood_ge : (ℓ : ℝ) / 2 ≤ (Igood.card : ℝ) := by
      have hsum_nat : Igood.card + Ibad.card = ℓ := by
        dsimp only [Igood, Ibad]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin ℓ,
            (if v ∈ manyC4SetVerts G ζ (E i) then 1 else 0) +
              (if v ∉ manyC4SetVerts G ζ (E i) then 1 else 0) = 1 := fun i ↦ by
          by_cases hi : v ∈ manyC4SetVerts G ζ (E i) <;> simp [hi]
        simp_rw [h1]
        simp
      have hsum_real : (Igood.card : ℝ) + (Ibad.card : ℝ) = (ℓ : ℝ) := by
        exact_mod_cast hsum_nat
      linarith
    have hNvi_good : ∀ i ∈ Igood, (n : ℝ) ^ (1 - ζ) ≤ ((Nvi v i).ncard : ℝ) := by
      intro i hi
      simp only [Igood, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases mem_manyC4SetVerts_iff.mp hi with ⟨e, heEi, hv_many⟩
      rcases mem_manyC4Verts_iff.mp hv_many with ⟨_, _, hcard_w⟩
      have hsub_w : {w : V | FormsC4 G e s(v, w)} ⊆ Nvi v i := by
        intro w hw
        have hw_symm : FormsC4 G s(v, w) e := hw.symm
        have he_vw : s(v, w) ∈ G.edgeSet := (formsC4_def G s(v, w) e).mp hw_symm |>.1
        have hadj_vw : G.Adj v w := G.mem_edgeSet.mp he_vw
        refine ⟨hadj_vw, e, heEi, ?_⟩
        rw [Sym2.eq_swap]
        exact hw_symm
      have hle_w : ({w : V | FormsC4 G e s(v, w)}.ncard : ℝ) ≤ ((Nvi v i).ncard : ℝ) := by
        exact_mod_cast ncard_le_ncard hsub_w (Set.toFinite _)
      exact hcard_w.trans hle_w
    have hsum_lower : ((ℓ : ℝ) / 2) * (n : ℝ) ^ (1 - ζ) ≤
        ∑ i : Fin ℓ, ((Nvi v i).ncard : ℝ) := by
      have h1 : ((ℓ : ℝ) / 2) * (n : ℝ) ^ (1 - ζ) ≤ (Igood.card : ℝ) * (n : ℝ) ^ (1 - ζ) :=
        mul_le_mul_of_nonneg_right hIgood_ge (Real.rpow_nonneg hn_rpos.le _)
      have h2 : (Igood.card : ℝ) * (n : ℝ) ^ (1 - ζ) ≤ ∑ i ∈ Igood, ((Nvi v i).ncard : ℝ) := by
        calc
          (Igood.card : ℝ) * (n : ℝ) ^ (1 - ζ) = ∑ _i ∈ Igood, (n : ℝ) ^ (1 - ζ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Igood, ((Nvi v i).ncard : ℝ) := Finset.sum_le_sum hNvi_good
      have h3 : ∑ i ∈ Igood, ((Nvi v i).ncard : ℝ) ≤ ∑ i : Fin ℓ, ((Nvi v i).ncard : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Igood) fun _ _ _ ↦ by positivity
      exact h1.trans (h2.trans h3)
    have hdouble_v : ∑ i : Fin ℓ, (Nvi v i).ncard =
        ∑ u ∈ (G.neighborSet v).toFinset,
          (Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card := by
      have hL : ∀ i : Fin ℓ, (Nvi v i).ncard =
          ∑ u ∈ (G.neighborSet v).toFinset, if u ∈ Nvi v i then 1 else 0 := by
        intro i
        have hset : (↑((G.neighborSet v).toFinset.filter fun u ↦ u ∈ Nvi v i) : Set V) =
            Nvi v i := by
          ext u
          simp only [Finset.coe_filter, mem_ofPred_eq, mem_toFinset]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
        conv_lhs => rw [← hset]
        rw [ncard_coe_finset, Finset.card_filter]
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_filter]
    have hNv_sub : Nv v ⊆ G'.neighborSet v := fun u hu ↦ .inr ⟨⟨hvS, hvnotB⟩, hu⟩
    have hNv_le : ((Nv v).ncard : ℝ) ≤ ((G'.neighborSet v).ncard : ℝ) := by
      exact_mod_cast ncard_le_ncard hNv_sub (Set.toFinite _)
    have hsum_upper : ∑ i : Fin ℓ, ((Nvi v i).ncard : ℝ) ≤
        ((G'.neighborSet v).ncard : ℝ) * (ℓ : ℝ) + (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) := by
      have hd_real : ∑ i : Fin ℓ, ((Nvi v i).ncard : ℝ) =
          ∑ u ∈ (G.neighborSet v).toFinset,
            ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) := by
        exact_mod_cast hdouble_v
      rw [hd_real, ← Finset.sum_filter_add_sum_filter_not (G.neighborSet v).toFinset (· ∈ Nv v)]
      have hpart1 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ Nv v),
            ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
          ((G'.neighborSet v).ncard : ℝ) * (ℓ : ℝ) := by
        have hsum1 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ Nv v),
              ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
            ∑ _u ∈ (G.neighborSet v).toFinset.filter (· ∈ Nv v), (ℓ : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          exact_mod_cast (Finset.card_le_univ _ : _ ≤ Fintype.card (Fin ℓ)).trans
            (by rw [Fintype.card_fin])
        have hfilt_le : (((G.neighborSet v).toFinset.filter (· ∈ Nv v)).card : ℝ) ≤
            ((Nv v).ncard : ℝ) := by
          have hsub1 : (↑((G.neighborSet v).toFinset.filter (· ∈ Nv v)) : Set V) ⊆ Nv v := by
            intro u hu
            simp only [Finset.coe_filter, mem_ofPred_eq] at hu
            exact hu.2
          have hnc : ((G.neighborSet v).toFinset.filter (· ∈ Nv v)).card ≤ (Nv v).ncard := by
            rw [← ncard_coe_finset]
            exact ncard_le_ncard hsub1 (Set.toFinite _)
          exact_mod_cast hnc
        calc
          ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∈ Nv v),
              ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
            (((G.neighborSet v).toFinset.filter (· ∈ Nv v)).card : ℝ) * (ℓ : ℝ) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using hsum1
          _ ≤ ((Nv v).ncard : ℝ) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hfilt_le hℓ_rpos.le
          _ ≤ ((G'.neighborSet v).ncard : ℝ) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hNv_le hℓ_rpos.le
      have hpart2 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ Nv v),
            ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
          (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) := by
        have hsum2 : ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ Nv v),
              ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
            ∑ _u ∈ (G.neighborSet v).toFinset.filter (· ∉ Nv v), (n : ℝ) ^ (1 - 4 * η) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          simp only [Finset.mem_filter, mem_toFinset] at hu
          have heq : {i : Fin ℓ | u ∈ Nvi v i} =
              ↑(Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i) := by
            ext i
            simp
          have hnc : ({i : Fin ℓ | u ∈ Nvi v i}).ncard =
              (Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card := by
            rw [heq, ncard_coe_finset]
          have hnot : ¬ (n : ℝ) ^ (1 - 4 * η) ≤
              ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) := by
            intro hge
            rw [← hnc] at hge
            exact hu.2 ⟨hu.1, hge⟩
          exact le_of_not_ge hnot
        have hcard2 : (((G.neighborSet v).toFinset.filter (· ∉ Nv v)).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        have hpow_nn : 0 ≤ (n : ℝ) ^ (1 - 4 * η) := Real.rpow_nonneg hn_rpos.le _
        calc
          ∑ u ∈ (G.neighborSet v).toFinset.filter (· ∉ Nv v),
              ((Finset.univ.filter fun i : Fin ℓ ↦ u ∈ Nvi v i).card : ℝ) ≤
            (((G.neighborSet v).toFinset.filter (· ∉ Nv v)).card : ℝ) *
              (n : ℝ) ^ (1 - 4 * η) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using hsum2
          _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) :=
            mul_le_mul_of_nonneg_right hcard2 hpow_nn
      exact add_le_add hpart1 hpart2
    have hrem_bound : (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) ≤ 2 * (ℓ : ℝ) * (n : ℝ) ^ (1 - η) := by
      have hsplit : (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) =
          (n : ℝ) ^ (1 - 3 * η) * (n : ℝ) ^ (1 - η) := by
        calc
          (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 4 * η) := by
            rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 - 3 * η) + (1 - η)) := by
            rw [← Real.rpow_add hn_rpos, show 1 + (1 - 4 * η) = (1 - 3 * η) + (1 - η) by ring]
          _ = (n : ℝ) ^ (1 - 3 * η) * (n : ℝ) ^ (1 - η) := Real.rpow_add hn_rpos _ _
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_rpos.le _)
    have hq1 : (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ (1 - ζ) / 4 := by
      have hpow : 4 * (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ (1 - ζ) := by
        calc
          4 * (n : ℝ) ^ (1 - 2 * ζ) ≤ (n : ℝ) ^ ζ * (n : ℝ) ^ (1 - 2 * ζ) :=
            mul_le_mul_of_nonneg_right hpowζ (Real.rpow_nonneg hn_rpos.le _)
          _ = (n : ℝ) ^ (1 - ζ) := by
            rw [← Real.rpow_add hn_rpos, show ζ + (1 - 2 * ζ) = 1 - ζ by ring]
      linarith
    have hq2 : 2 * (n : ℝ) ^ (1 - η) ≤ (n : ℝ) ^ (1 - ζ) / 4 := by
      have hpow : 8 * (n : ℝ) ^ (1 - η) ≤ (n : ℝ) ^ (1 - ζ) := by
        calc
          8 * (n : ℝ) ^ (1 - η) ≤ (n : ℝ) ^ (η - ζ) * (n : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right hpowηζ (Real.rpow_nonneg hn_rpos.le _)
          _ = (n : ℝ) ^ (1 - ζ) := by
            rw [← Real.rpow_add hn_rpos, show (η - ζ) + (1 - η) = 1 - ζ by ring]
      linarith
    have hcomb_mul : (n : ℝ) ^ (1 - 2 * ζ) * (ℓ : ℝ) + (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) ≤
        ((G'.neighborSet v).ncard : ℝ) * (ℓ : ℝ) + (n : ℝ) * (n : ℝ) ^ (1 - 4 * η) := by
      have hmul_sum : (n : ℝ) ^ (1 - 2 * ζ) * (ℓ : ℝ) + 2 * (ℓ : ℝ) * (n : ℝ) ^ (1 - η) ≤
          ((ℓ : ℝ) / 2) * (n : ℝ) ^ (1 - ζ) := by
        have hstep := mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) hℓ_rpos.le
        linarith
      linarith
    exact le_of_mul_le_mul_right (by linarith) hℓ_rpos
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hedge_bound : ∀ {v u : V}, v ∈ S \ B → u ∈ Nv v →
        (n : ℝ) ^ (1 - 4 * η) ≤ (({e' ∈ ⋃ i, E i | FormsC4 G s(u, v) e'}).ncard : ℝ) := by
      intro v u _ huNv
      let I : Set (Fin ℓ) := {i : Fin ℓ | u ∈ Nvi v i}
      have hIcard : (n : ℝ) ^ (1 - 4 * η) ≤ (I.ncard : ℝ) := huNv.2
      have hex : ∀ i : I, ∃ e' ∈ E i.1, FormsC4 G s(u, v) e' := fun i ↦ i.2.2
      choose f hfE hfC4 using hex
      let g : Fin ℓ → Sym2 V := fun i ↦ if hi : i ∈ I then f ⟨i, hi⟩ else s(u, v)
      have hinj : InjOn g I := by
        intro i hi j hj hij
        by_contra hne
        have hdisj_ij : Disjoint (E i) (E j) := hdisj hne
        have hgi : g i ∈ E i := by simpa [g, hi] using hfE ⟨i, hi⟩
        have hgj : g j ∈ E j := by simpa [g, hj] using hfE ⟨j, hj⟩
        exact Set.disjoint_left.mp hdisj_ij hgi (hij ▸ hgj)
      have himg_sub : g '' I ⊆ {e' ∈ ⋃ i, E i | FormsC4 G s(u, v) e'} := by
        rintro e' ⟨i, hi, rfl⟩
        refine ⟨mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
        · simpa [g, hi] using hfE ⟨i, hi⟩
        · simpa [g, hi] using hfC4 ⟨i, hi⟩
      have hnc_le : I.ncard ≤ {e' ∈ ⋃ i, E i | FormsC4 G s(u, v) e'}.ncard := by
        rw [← hinj.ncard_image]
        exact ncard_le_ncard himg_sub (Set.toFinite _)
      exact hIcard.trans (by exact_mod_cast hnc_le)
    rcases he with ⟨hySB, hxNy⟩ | ⟨hxSB, hyNx⟩
    · exact hedge_bound hySB hxNy
    · rw [Sym2.eq_swap]
      exact hedge_bound hxSB hyNx

end CloseManyC4

end Papers.arxiv_2605_11288
