module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hritiz Gogoi, "Social Optimality Does Not
   Imply Coalitional Stability in Unweighted Max-k-Cut Games", arXiv:2610.04948,
   https://arxiv.org/abs/2610.04948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04948.CounterexampleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# Multipartite Conflict Gap, Anchor Rigidity, and Allowed Core Colors

This module formalizes the first part of Section 2.3 of Gogoi
(`arXiv:2610.04948`): Lemma 3, anchor rigidity when $M(\rho) < 25$,
and Lemma 4 together with its iterated termination.

## Main declarations

- `Papers.arxiv_2610_04948.isOptimalColoring_completeMultipartiteGraph_iff_monoEdgeCount_eq_zero`,
  `Papers.arxiv_2610_04948.completeMultipartiteGraph_isOptimalColoring_or_monoEdgeCount_ge`:
  Lemma 3, showing that every $k$-coloring of the balanced complete
  $k$-partite graph with part size $n \ge 1$ is either optimal (zero monochromatic edges) or has
  at least $n$ monochromatic edges.
- `Papers.arxiv_2610_04948.monoEdgeCount_comp_equiv`,
  `Papers.arxiv_2610_04948.anchor_equiv_of_monoEdgeCount_lt_25`:
  anchor rigidity and color-permutation invariance, proving that any $k$-coloring of $G_k$ with
  fewer than $25$ monochromatic edges assigns distinct constant colors to the $k$ anchor sets
  $R_1, \ldots, R_k$.
- `Papers.arxiv_2610_04948.isAllowedColor`,
  `Papers.arxiv_2610_04948.exists_allowed_recoloring_monoEdgeCount_lt`,
  `Papers.arxiv_2610_04948.exists_all_allowed_monoEdgeCount_le`:
  Lemma 4 and its iterated termination, showing that when $R_j$
  has color $j$, any core vertex using a forbidden color can be recolored with an allowed color
  $\{\sigma(v), \tau(v)\}$ to strictly reduce $M(\rho)$.

## Source correspondence

- Section 2.3: Lemma 3, anchor
  rigidity (`M(\rho) < 25`), allowed vs. forbidden colors, and Lemma 4.
-/

public section

namespace Papers.arxiv_2610_04948

open scoped Finset

section CompleteMultipartiteGap

/-- In the balanced complete `k`-partite graph with `n ≥ 1` vertices per part, a `k`-coloring is
optimal if and only if it has zero monochromatic edges. -/
theorem isOptimalColoring_completeMultipartiteGraph_iff_monoEdgeCount_eq_zero
    {k n : ℕ} (hn : 1 ≤ n) (ρ : (Σ _ : Fin k, Fin n) → Fin k) :
    IsOptimalColoring (SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)) k ρ ↔
      monoEdgeCount (SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)) ρ = 0 := by
  let H := SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)
  let ρ₀ : (Σ _ : Fin k, Fin n) → Fin k := fun u ↦ u.1
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have _ : Fin n := ⟨0, hnpos⟩
  have hzero : monoEdgeCount H ρ₀ = 0 := by
    rw [monoEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hmono
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : u.1 ≠ v.1 := SimpleGraph.mem_edgeFinset.mp he
      have heq : u.1 = v.1 := (isMonochromaticEdge_sdiff H ρ₀ u v).mp hmono
      exact hadj heq
  rw [isOptimalColoring_iff_forall_monoEdgeCount_le]
  constructor
  · intro hopt
    exact Nat.eq_zero_of_le_zero ((hopt ρ₀).trans_eq hzero)
  · intro hm τ
    rw [hm]
    exact Nat.zero_le _

/-- **Lemma 3**: every `k`-coloring of the complete `k`-partite graph
with `n ≥ 1` vertices in each part is either optimal or has at least `n` monochromatic edges. -/
theorem completeMultipartiteGraph_isOptimalColoring_or_monoEdgeCount_ge
    {k n : ℕ} (hn : 1 ≤ n) (ρ : (Σ _ : Fin k, Fin n) → Fin k) :
    IsOptimalColoring (SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)) k ρ ∨
      n ≤ monoEdgeCount (SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)) ρ := by
  let H := SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin n)
  by_cases hlt : monoEdgeCount H ρ < n
  · left
    rw [isOptimalColoring_completeMultipartiteGraph_iff_monoEdgeCount_eq_zero hn ρ]
    let Emono := H.edgeFinset.filter (isMonochromaticEdge H ρ)
    have hEcard : #Emono < n := by
      simpa [Emono, monoEdgeCount_def] using hlt
    let bad (i : Fin k) : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun m ↦
        ∃ e ∈ Emono, (⟨i, m⟩ : Σ _ : Fin k, Fin n) ∈ e
    have hbad_le : ∀ i : Fin k, #(bad i) ≤ #Emono := by
      intro i
      classical
      have hex : ∀ m ∈ bad i, ∃ e ∈ Emono, (⟨i, m⟩ : Σ _ : Fin k, Fin n) ∈ e := fun m hm ↦
        (Finset.mem_filter.mp hm).2
      choose f hf_mem hf_in using hex
      refine Finset.card_le_card_of_injOn
        (fun m ↦ if hm : m ∈ bad i then f m hm else s(⟨i, m⟩, ⟨i, m⟩))
        (fun m hm ↦ by
          dsimp only
          rw [dite_eq_left (Finset.mem_coe.mp hm)]
          exact hf_mem m _) fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
      dsimp only at heq
      rw [dite_eq_left (Finset.mem_coe.mp hm₁),
        dite_eq_left (Finset.mem_coe.mp hm₂)] at heq
      have h1 : (⟨i, m₁⟩ : Σ _ : Fin k, Fin n) ∈ f m₁ (Finset.mem_coe.mp hm₁) :=
        hf_in m₁ (Finset.mem_coe.mp hm₁)
      have h2 : (⟨i, m₂⟩ : Σ _ : Fin k, Fin n) ∈ f m₁ (Finset.mem_coe.mp hm₁) :=
        heq ▸ hf_in m₂ (Finset.mem_coe.mp hm₂)
      have hedge : f m₁ (Finset.mem_coe.mp hm₁) ∈ H.edgeFinset :=
        (Finset.mem_filter.mp (hf_mem m₁ (Finset.mem_coe.mp hm₁))).1
      generalize f m₁ (Finset.mem_coe.mp hm₁) = e at h1 h2 hedge
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : u.1 ≠ v.1 := SimpleGraph.mem_edgeFinset.mp hedge
        simp only [Sym2.mem_iff] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact congrArg Sigma.snd (h1.trans h2.symm)
        · rw [← h1, ← h2] at hadj; exact False.elim (hadj rfl)
        · rw [← h2, ← h1] at hadj; exact False.elim (hadj rfl)
        · exact congrArg Sigma.snd (h1.trans h2.symm)
    have hex_good : ∀ i : Fin k, ∃ m : Fin n, ∀ e ∈ Emono,
        (⟨i, m⟩ : Σ _ : Fin k, Fin n) ∉ e := by
      intro i
      have hcard_lt : #(bad i) < #(Finset.univ : Finset (Fin n)) := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (hbad_le i) hEcard
      obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨m, fun e he hmem ↦ hm.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨e, he, hmem⟩⟩)⟩
    choose v hv using hex_good
    have hv_ne : ∀ {i j : Fin k} (m : Fin n), i ≠ j →
        ρ ⟨i, v i⟩ ≠ ρ ⟨j, m⟩ := by
      intro i j m hij heq
      have hedge : s((⟨i, v i⟩ : Σ _ : Fin k, Fin n), ⟨j, m⟩) ∈ H.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr hij
      have hmono : isMonochromaticEdge H ρ s(⟨i, v i⟩, ⟨j, m⟩) :=
        (isMonochromaticEdge_sdiff H ρ _ _).mpr heq
      exact hv i _ (Finset.mem_filter.mpr ⟨hedge, hmono⟩) (Sym2.mem_mk_left _ _)
    let g : Fin k → Fin k := fun i ↦ ρ ⟨i, v i⟩
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      exact hv_ne (v j) hne hij
    have hgsurj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩ |>.2
    have hconst : ∀ (j : Fin k) (m : Fin n), ρ ⟨j, m⟩ = g j := by
      intro j m
      obtain ⟨i, hi⟩ := hgsurj (ρ ⟨j, m⟩)
      have hij : i = j := by
        by_contra hne
        exact hv_ne m hne hi
      subst hij
      exact hi.symm
    rw [monoEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hmono
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : u.1 ≠ w.1 := SimpleGraph.mem_edgeFinset.mp he
      have heq : ρ u = ρ w := (isMonochromaticEdge_sdiff H ρ u w).mp hmono
      rw [hconst u.1 u.2, hconst w.1 w.2] at heq
      exact hadj (hginj heq)
  · right
    change n ≤ monoEdgeCount H ρ
    omega

end CompleteMultipartiteGap

section AnchorRigidity

/-- Permuting the color labels preserves the monochromatic edge count. -/
theorem monoEdgeCount_comp_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂]
    (π : κ₁ ≃ κ₂) (ρ : V → κ₁) :
    monoEdgeCount G (fun v ↦ π (ρ v)) = monoEdgeCount G ρ := by
  rw [monoEdgeCount_def, monoEdgeCount_def]
  congr 1
  ext e
  induction e using Sym2.ind
  simp

/-- Any `k`-coloring of `G_k` with fewer than `25` monochromatic edges assigns each anchor set
`R_{j+1}` a constant color `π j` for some permutation `π : Fin k ≃ Fin k`. -/
theorem anchor_equiv_of_monoEdgeCount_lt_25 {k : ℕ}
    (ρ : CounterexampleVertex k → Fin k)
    (hlt : monoEdgeCount (counterexampleGraph k) ρ < 25) :
    ∃ π : Fin k ≃ Fin k, ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = π j := by
  let H := SimpleGraph.completeMultipartiteGraph (fun _ : Fin k ↦ Fin 25)
  let emb : (Σ _ : Fin k, Fin 25) ↪ CounterexampleVertex k :=
    ⟨fun u ↦ Sum.inr (u.1, u.2), fun u w h ↦ by
      have hp := Sum.inr.inj h
      exact Sigma.ext (Prod.mk.inj hp).1 (heq_of_eq (Prod.mk.inj hp).2)⟩
  let ρanc : (Σ _ : Fin k, Fin 25) → Fin k := fun u ↦ ρ (emb u)
  have hanc_le : monoEdgeCount H ρanc ≤ monoEdgeCount (counterexampleGraph k) ρ := by
    rw [monoEdgeCount_def, monoEdgeCount_def]
    refine Finset.card_le_card_of_injOn (Sym2.map emb) ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u w =>
        have he' := Finset.mem_filter.mp he
        have hadj : u.1 ≠ w.1 := SimpleGraph.mem_edgeFinset.mp he'.1
        have hmono : ρ (emb u) = ρ (emb w) := (isMonochromaticEdge_sdiff H ρanc u w).mp he'.2
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
        · exact (counterexampleGraph_adj_anchor_anchor k (u.1, u.2) (w.1, w.2)).mpr hadj
        · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ (emb u) (emb w)).mpr hmono
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective emb.injective h
  have hopt : IsOptimalColoring H k ρanc := by
    rcases completeMultipartiteGraph_isOptimalColoring_or_monoEdgeCount_ge
        (by omega : 1 ≤ 25) ρanc with hopt | hge
    · exact hopt
    · change 25 ≤ monoEdgeCount H ρanc at hge
      omega
  have hzero : monoEdgeCount H ρanc = 0 :=
    (isOptimalColoring_completeMultipartiteGraph_iff_monoEdgeCount_eq_zero
      (by omega : 1 ≤ 25) ρanc).mp hopt
  have hno_mono : ∀ u w : (Σ _ : Fin k, Fin 25), u.1 ≠ w.1 → ρanc u ≠ ρanc w := by
    intro u w hne heq
    have hedge : s(u, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hne
    have hmono : isMonochromaticEdge H ρanc s(u, w) :=
      (isMonochromaticEdge_sdiff H ρanc u w).mpr heq
    have hmem : s(u, w) ∈ H.edgeFinset.filter (isMonochromaticEdge H ρanc) :=
      Finset.mem_filter.mpr ⟨hedge, hmono⟩
    rw [monoEdgeCount_def, Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    exact Finset.notMem_empty _ hmem
  let m₀ : Fin 25 := ⟨0, by omega⟩
  let f : Fin k → Fin k := fun j ↦ ρanc ⟨j, m₀⟩
  have hfinj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    exact hno_mono ⟨j₁, m₀⟩ ⟨j₂, m₀⟩ hne heq
  let π : Fin k ≃ Fin k :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨π, fun j m ↦ ?_⟩
  obtain ⟨j', hj'⟩ := π.surjective (ρ (Sum.inr (j, m)))
  have hjj' : j' = j := by
    by_contra hne
    exact hno_mono ⟨j', m₀⟩ ⟨j, m⟩ hne hj'
  subst hjj'
  exact hj'.symm

end AnchorRigidity

section AllowedColors

/-- A color `c` is allowed for a core vertex `v` if `c ∈ {σ(v), τ(v)}`. -/
def isAllowedColor {k : ℕ} (hk : 3 ≤ k) (v : CoreVertex) (c : Fin k) : Prop :=
  c = sigmaColoring k hk (Sum.inl v) ∨ c = tauColoring k hk (Sum.inl v)

@[simp]
theorem isAllowedColor_iff {k : ℕ} (hk : 3 ≤ k) (v : CoreVertex) (c : Fin k) :
    isAllowedColor hk v c ↔
      c = sigmaColoring k hk (Sum.inl v) ∨ c = tauColoring k hk (Sum.inl v) :=
  Iff.rfl

/-- Decidability of `isAllowedColor`. -/
instance instDecidableIsAllowedColor {k : ℕ} (hk : 3 ≤ k) (v : CoreVertex) (c : Fin k) :
    Decidable (isAllowedColor hk v c) :=
  decidable_of_iff (c = sigmaColoring k hk (Sum.inl v) ∨ c = tauColoring k hk (Sum.inl v))
    (isAllowedColor_iff hk v c).symm

private lemma card_anchor_col_eq' {k : ℕ} (g : CoreGroup) (c : Fin k) :
    #(Finset.univ.filter fun y : AnchorVertex k ↦
      y.2.1 < anchorThreshold g y.1 ∧ y.1 = c) = anchorThreshold g c := by
  have ht25 : anchorThreshold g c ≤ 25 :=
    le_trans (anchorThreshold_le_six g c) (by omega)
  have hcard : #(Finset.univ.filter fun y : AnchorVertex k ↦
      y.2.1 < anchorThreshold g y.1 ∧ y.1 = c) =
      #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < anchorThreshold g c) := by
    refine Finset.card_bij (fun y _ ↦ y.2) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_)
      (fun m hm ↦ ?_)
    · obtain ⟨hm, rfl⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    · obtain ⟨_, hj₁⟩ := (Finset.mem_filter.mp hy₁).2
      obtain ⟨_, hj₂⟩ := (Finset.mem_filter.mp hy₂).2
      exact Prod.ext (hj₁.trans hj₂.symm) h
    · refine ⟨(c, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hm).2, rfl⟩, rfl⟩
  rw [hcard]
  have hfin : #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < anchorThreshold g c) =
      #(Finset.univ : Finset (Fin (anchorThreshold g c))) := by
    refine Finset.card_bij
      (fun m hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin (anchorThreshold g c)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
  simpa using hfin

/-- Under any coloring assigning each anchor set `R_{j+1}` color `j`, the number of color-`c`
neighbors of a core vertex `v` splits into its core color-`c` neighbors plus
`anchorThreshold v.1 c`. -/
theorem colorNeighborCount_inl_eq {k : ℕ} (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (v : CoreVertex) (c : Fin k) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v) c =
      #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y ∧ ρ (Sum.inl y) = c) +
        anchorThreshold v.1 c := by
  rw [colorNeighborCount_def]
  have hsplit : #(((counterexampleGraph k).neighborFinset (Sum.inl v)).filter fun w ↦ ρ w = c) =
      #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y ∧ ρ (Sum.inl y) = c) +
        #(Finset.univ.filter fun y : AnchorVertex k ↦
          y.2.1 < anchorThreshold v.1 y.1 ∧ ρ (Sum.inr y) = c) := by
    have hdisj : Disjoint
        ((Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y ∧ ρ (Sum.inl y) = c).map
          Function.Embedding.inl)
        ((Finset.univ.filter fun y : AnchorVertex k ↦
          y.2.1 < anchorThreshold v.1 y.1 ∧ ρ (Sum.inr y) = c).map
          Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      simp
    have hunion : ((counterexampleGraph k).neighborFinset (Sum.inl v)).filter (fun w ↦ ρ w = c) =
        ((Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y ∧ ρ (Sum.inl y) = c).map
          Function.Embedding.inl).disjUnion
        ((Finset.univ.filter fun y : AnchorVertex k ↦
          y.2.1 < anchorThreshold v.1 y.1 ∧ ρ (Sum.inr y) = c).map
          Function.Embedding.inr) hdisj := by
      ext w
      rcases w with y | y <;> simp
    rw [hunion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]
  rw [hsplit]
  congr 1
  have hpred : (Finset.univ.filter fun y : AnchorVertex k ↦
      y.2.1 < anchorThreshold v.1 y.1 ∧ ρ (Sum.inr y) = c) =
      (Finset.univ.filter fun y : AnchorVertex k ↦
        y.2.1 < anchorThreshold v.1 y.1 ∧ y.1 = c) := by
    ext ⟨j, m⟩
    simp [hanc j m]
  rw [hpred, card_anchor_col_eq']

private lemma anchorThreshold_forbidden_eq_six {k : ℕ} (hk : 3 ≤ k)
    (v : CoreVertex) (c : Fin k) (hforb : ¬ isAllowedColor hk v c) :
    anchorThreshold v.1 c = 6 := by
  rw [isAllowedColor_iff, not_or] at hforb
  rcases v with ⟨g, i⟩
  cases g <;> simp only [sigmaColoring_inl_A, sigmaColoring_inl_B, sigmaColoring_inl_C,
    sigmaColoring_inl_D, tauColoring_inl_A, tauColoring_inl_B, tauColoring_inl_C,
    tauColoring_inl_D, Fin.ext_iff] at hforb
  · rcases Nat.lt_trichotomy c.1 1 with h0 | h1 | hgt1
    · omega
    · exact anchorThreshold_one .A c h1
    · rcases Nat.lt_trichotomy c.1 2 with hlt2 | h2 | hgt2
      · omega
      · omega
      · exact anchorThreshold_of_three_le .A c (by omega)
  · rcases Nat.lt_trichotomy c.1 1 with h0 | h1 | hgt1
    · omega
    · omega
    · rcases Nat.lt_trichotomy c.1 2 with hlt2 | h2 | hgt2
      · omega
      · exact anchorThreshold_two .B c h2
      · exact anchorThreshold_of_three_le .B c (by omega)
  · rcases Nat.lt_trichotomy c.1 1 with h0 | h1 | hgt1
    · exact anchorThreshold_zero .C c (by omega)
    · omega
    · rcases Nat.lt_trichotomy c.1 2 with hlt2 | h2 | hgt2
      · omega
      · omega
      · exact anchorThreshold_of_three_le .C c (by omega)
  · rcases Nat.lt_trichotomy c.1 1 with h0 | h1 | hgt1
    · omega
    · omega
    · rcases Nat.lt_trichotomy c.1 2 with hlt2 | h2 | hgt2
      · omega
      · exact anchorThreshold_two .D c h2
      · exact anchorThreshold_of_three_le .D c (by omega)

private lemma core_degree_le_eight (v : CoreVertex) :
    #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y) ≤
      match v.1 with | .A => 8 | .B => 8 | .C => 3 | .D => 7 := by
  rcases v with ⟨g, i⟩
  have hsum : #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj (g, i) y) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.A, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.B, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.C, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.D, j)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change ∑ g' ∈ ({.A, .B, .C, .D} : Finset CoreGroup), _ = _
    simp [Finset.card_filter, add_assoc]
  rw [hsum]
  cases g <;> simp only [coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D,
    coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D,
    coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D,
    coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D] <;>
    fin_cases i <;> decide

private lemma sum_allowed_colorNeighborCount_le_eleven {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j) (v : CoreVertex) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v)
        (sigmaColoring k hk (Sum.inl v)) +
      colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v)
        (tauColoring k hk (Sum.inl v)) ≤ 11 := by
  rw [colorNeighborCount_inl_eq ρ hanc, colorNeighborCount_inl_eq ρ hanc]
  have hne : sigmaColoring k hk (Sum.inl v) ≠ tauColoring k hk (Sum.inl v) :=
    (tauColoring_ne_sigmaColoring_of_mem hk (inl_mem_coreCoalition k v)).symm
  have hcore_le :
      #(Finset.univ.filter fun y : CoreVertex ↦
          coreAdj v y ∧ ρ (Sum.inl y) = sigmaColoring k hk (Sum.inl v)) +
        #(Finset.univ.filter fun y : CoreVertex ↦
          coreAdj v y ∧ ρ (Sum.inl y) = tauColoring k hk (Sum.inl v)) ≤
        #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj v y) := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_union.mp hy with hy | hy <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    · rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hne ((Finset.mem_filter.mp hy₁).2.2.symm.trans (Finset.mem_filter.mp hy₂).2.2)
  have hdeg := core_degree_le_eight v
  rcases v with ⟨g, i⟩
  cases g <;>
    (simp only [sigmaColoring_inl_A, sigmaColoring_inl_B, sigmaColoring_inl_C,
        sigmaColoring_inl_D, tauColoring_inl_A, tauColoring_inl_B, tauColoring_inl_C,
        tauColoring_inl_D, anchorThreshold_zero, anchorThreshold_one, anchorThreshold_two]
      at hcore_le hdeg ⊢
     omega)

/-- **Lemma 4**: if each anchor set `R_{j+1}` has color `j` and a
core vertex `v` uses a forbidden color, recoloring `v` with an allowed color strictly reduces
the total number of monochromatic edges. -/
theorem exists_allowed_recoloring_monoEdgeCount_lt {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (v : CoreVertex) (hforb : ¬ isAllowedColor hk v (ρ (Sum.inl v))) :
    ∃ a : Fin k, isAllowedColor hk v a ∧
      monoEdgeCount (counterexampleGraph k) (Function.update ρ (Sum.inl v) a) <
        monoEdgeCount (counterexampleGraph k) ρ := by
  have hcur_ge : 6 ≤ colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v) (ρ (Sum.inl v)) := by
    rw [colorNeighborCount_inl_eq ρ hanc, anchorThreshold_forbidden_eq_six hk v _ hforb]
    omega
  have hsum_le := sum_allowed_colorNeighborCount_le_eleven hk ρ hanc v
  set α := sigmaColoring k hk (Sum.inl v)
  set β := tauColoring k hk (Sum.inl v)
  have hchoice : colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v) α ≤ 5 ∨
      colorNeighborCount (counterexampleGraph k) ρ (Sum.inl v) β ≤ 5 := by
    omega
  rcases hchoice with hα | hβ
  · refine ⟨α, Or.inl rfl, ?_⟩
    have hdiff := monoEdgeCount_update_sub_monoEdgeCount (counterexampleGraph k) ρ (Sum.inl v) α
    omega
  · refine ⟨β, Or.inr rfl, ?_⟩
    have hdiff := monoEdgeCount_update_sub_monoEdgeCount (counterexampleGraph k) ρ (Sum.inl v) β
    omega

/-- Repeatedly applying Lemma 4 produces a coloring with all core vertices using allowed colors,
without altering the anchor colors and without increasing `M(ρ)`. -/
theorem exists_all_allowed_monoEdgeCount_le {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j) :
    ∃ ρ' : CounterexampleVertex k → Fin k,
      (∀ (j : Fin k) (m : Fin 25), ρ' (Sum.inr (j, m)) = j) ∧
        (∀ v : CoreVertex, isAllowedColor hk v (ρ' (Sum.inl v))) ∧
        monoEdgeCount (counterexampleGraph k) ρ' ≤ monoEdgeCount (counterexampleGraph k) ρ := by
  generalize hn :
      #(Finset.univ.filter fun v : CoreVertex ↦ ¬ isAllowedColor hk v (ρ (Sum.inl v))) = n
  induction n using Nat.strong_induction_on generalizing ρ with
  | ind n ih =>
    by_cases hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))
    · exact ⟨ρ, hanc, hall, le_rfl⟩
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      obtain ⟨a, ha, hlt⟩ := exists_allowed_recoloring_monoEdgeCount_lt hk ρ hanc v hv
      let ρ₁ := Function.update ρ (Sum.inl v) a
      have hanc₁ : ∀ (j : Fin k) (m : Fin 25), ρ₁ (Sum.inr (j, m)) = j := by
        intro j m
        simp [ρ₁, hanc j m]
      have hsub : (Finset.univ.filter fun u : CoreVertex ↦ ¬ isAllowedColor hk u (ρ₁ (Sum.inl u))) ⊂
          (Finset.univ.filter fun u : CoreVertex ↦ ¬ isAllowedColor hk u (ρ (Sum.inl u))) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
        · have hu' := (Finset.mem_filter.mp hu).2
          by_cases huv : u = v
          · rw [huv] at hu'
            simp [ρ₁] at hu'
            rcases ha with rfl | rfl <;> simp at hu'
          · simp only [ρ₁, Function.update_of_ne (Sum.inl_injective.ne huv)] at hu'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'⟩
        · have hvmem : v ∈ Finset.univ.filter fun u : CoreVertex ↦
              ¬ isAllowedColor hk u (ρ (Sum.inl u)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          rw [← heq] at hvmem
          have hv' := (Finset.mem_filter.mp hvmem).2
          simp [ρ₁] at hv'
          rcases ha with rfl | rfl <;> simp at hv'
      have hcard₁ :
          #(Finset.univ.filter fun u : CoreVertex ↦ ¬ isAllowedColor hk u (ρ₁ (Sum.inl u))) < n :=
        hn ▸ Finset.card_lt_card hsub
      obtain ⟨ρ', hanc', hall', hle'⟩ := ih _ hcard₁ ρ₁ hanc₁ rfl
      exact ⟨ρ', hanc', hall', le_trans hle' (le_of_lt hlt)⟩

end AllowedColors

end Papers.arxiv_2610_04948
