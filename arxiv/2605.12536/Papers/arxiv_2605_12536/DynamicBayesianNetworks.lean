module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.BayesianNetworks

/-!
# Dynamic Bayesian Networks, Transition Entropy, and Trajectory Markov Measures

Formalization of Dynamic Bayesian Networks (`\label{DBN}`, `4_info_dev.tex:69-85`) and the
transition-network entropy reduction (`\label{transitionEnt}`, `4_info_dev.tex:270-282`) of
`arXiv:2605.12536v1`:

1. **Unrolled DBN graphs and deterministic transition entropy**:
   `dbnUnrolledDigraph`, `isAcyclic_dbnUnrolledDigraph`,
   `bayesianNetwork_transition_entropy_eq`, and `exists_bayesianNetwork_transition_entropy_eq`
   proving $\mathcal{H}(\mathcal{G}) = \sum_i \mathcal{H}(X_i^t) = \mathcal{H}(\bm{X}^t)$ when
   next-step nodes are deterministic functions of their parents.
2. **$T$-step DBN path ensembles and Markov network verification**:
   `dbnPathDist`, `dbnPathMeasure`, trajectory entropy chain rules
   `finiteShannonEntropy_dbnPathDist_succ`, `finiteShannonEntropy_dbnPathDist`, and
   `finiteShannonEntropy_dbnPathDist_stationary`, prefix marginalization `sum_dbnPathDist_prefix`,
   and full `IsBayesianNetwork` verification `isBayesianNetwork_dbnPathMeasure`.

## Main declarations

- `Papers.arxiv_2605_12536.dbnUnrolledDigraph`,
  `Papers.arxiv_2605_12536.isAcyclic_dbnUnrolledDigraph`,
  `Papers.arxiv_2605_12536.bayesianNetwork_transition_entropy_eq`,
  `Papers.arxiv_2605_12536.exists_bayesianNetwork_transition_entropy_eq`.
- `Papers.arxiv_2605_12536.dbnPathDist`, `Papers.arxiv_2605_12536.isProbDist_dbnPathDist`,
  `Papers.arxiv_2605_12536.dbnTimeMarginal`,
  `Papers.arxiv_2605_12536.finiteShannonEntropy_dbnPathDist`,
  `Papers.arxiv_2605_12536.finiteShannonEntropy_dbnPathDist_stationary`.
- `Papers.arxiv_2605_12536.dbnPathMeasure`,
  `Papers.arxiv_2605_12536.isProbabilityMeasure_dbnPathMeasure`,
  `Papers.arxiv_2605_12536.sum_dbnPathDist_prefix`,
  `Papers.arxiv_2605_12536.isBayesianNetwork_dbnPathMeasure`.

## Source correspondence

Corresponds to Section 4.1.1 and Section 4.2.1 of
`4-info-dev/4_info_dev.tex` in `arXiv:2605.12536v1`.

## Formalization notes

In `4-info-dev/4_info_dev.tex:78`, the source writes the $T$-step product as
$\prod_{t=1}^T \bm{P}(\bm{X}^t, \bm{X}^{t+1})$ instead of
$\prod_{t=0}^{T-1} \bm{P}(\bm{X}^t, \bm{X}^{t+1})$; this index shift is documented in
`Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory MeasureTheory ProbabilityTheory Relation Set

namespace Papers.arxiv_2605_12536

section TransitionUnrolledDBN

/-- Unrolled Dynamic Bayesian Network directed graph over `Fin (T + 1) × V` (`\label{DBN}`,
`4_info_dev.tex:70-85`): intra-slice edges at the initial time slice `t = 0` follow `G0`,
intra-slice edges at subsequent slices `t ≥ 1` follow `Gintra`, and inter-slice edges from time
`t` to `t + 1` follow `Gtrans`. -/
def dbnUnrolledDigraph {V : Type*} (T : ℕ) (G0 Gintra Gtrans : Digraph V) :
    Digraph (Fin (T + 1) × V) where
  Adj a b :=
    (a.1 = b.1 ∧ ((a.1.1 = 0 ∧ G0.Adj a.2 b.2) ∨ (0 < a.1.1 ∧ Gintra.Adj a.2 b.2))) ∨
      (a.1.1 + 1 = b.1.1 ∧ Gtrans.Adj a.2 b.2)

/-- Unfolding lemma for `dbnUnrolledDigraph`. -/
lemma dbnUnrolledDigraph_def {V : Type*} (T : ℕ) (G0 Gintra Gtrans : Digraph V) :
    dbnUnrolledDigraph T G0 Gintra Gtrans =
      ⟨fun a b ↦
        (a.1 = b.1 ∧ ((a.1.1 = 0 ∧ G0.Adj a.2 b.2) ∨ (0 < a.1.1 ∧ Gintra.Adj a.2 b.2))) ∨
          (a.1.1 + 1 = b.1.1 ∧ Gtrans.Adj a.2 b.2)⟩ := by rfl

@[simp]
lemma dbnUnrolledDigraph_adj {V : Type*} (T : ℕ) (G0 Gintra Gtrans : Digraph V)
    (a b : Fin (T + 1) × V) :
    (dbnUnrolledDigraph T G0 Gintra Gtrans).Adj a b ↔
      (a.1 = b.1 ∧ ((a.1.1 = 0 ∧ G0.Adj a.2 b.2) ∨ (0 < a.1.1 ∧ Gintra.Adj a.2 b.2))) ∨
        (a.1.1 + 1 = b.1.1 ∧ Gtrans.Adj a.2 b.2) := by rfl

/-- Unrolling acyclic initial intra-slice digraph `G0` and transition intra-slice digraph
`Gintra` along discrete time `Fin (T + 1)` yields an acyclic digraph regardless of cycles in the
inter-slice template `Gtrans`. -/
theorem isAcyclic_dbnUnrolledDigraph {V : Type*} (T : ℕ) {G0 Gintra : Digraph V}
    (hG0 : G0.IsAcyclic) (hGintra : Gintra.IsAcyclic) (Gtrans : Digraph V) :
    (dbnUnrolledDigraph T G0 Gintra Gtrans).IsAcyclic := by
  have hreach : ∀ {a b : Fin (T + 1) × V},
      Relation.TransGen (dbnUnrolledDigraph T G0 Gintra Gtrans).Adj a b →
        a.1 < b.1 ∨
          (a.1 = b.1 ∧
            ((a.1.1 = 0 ∧ Relation.TransGen G0.Adj a.2 b.2) ∨
              (0 < a.1.1 ∧ Relation.TransGen Gintra.Adj a.2 b.2))) := by
    intro a b hab
    induction hab with
    | single h =>
      rcases h with ⟨h1, ⟨hz, h2⟩ | ⟨hp, h2⟩⟩ | ⟨h1, _⟩
      · exact Or.inr ⟨h1, Or.inl ⟨hz, .single h2⟩⟩
      · exact Or.inr ⟨h1, Or.inr ⟨hp, .single h2⟩⟩
      · exact Or.inl (Fin.lt_def.mpr (by omega))
    | tail _ hbc ih =>
      rcases ih with hlt | ⟨heq, ⟨hz, hg⟩ | ⟨hp, hg⟩⟩
      · rcases hbc with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (h1 ▸ hlt)
        · exact Or.inl (lt_trans hlt (Fin.lt_def.mpr (by omega)))
      · rcases hbc with ⟨h1, ⟨_, h2⟩ | ⟨hp2, _⟩⟩ | ⟨h1, _⟩
        · exact Or.inr ⟨heq.trans h1, Or.inl ⟨hz, hg.tail h2⟩⟩
        · exfalso; rw [← heq] at hp2; omega
        · exact Or.inl (heq ▸ Fin.lt_def.mpr (by omega))
      · rcases hbc with ⟨h1, ⟨hz2, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩
        · exfalso; rw [← heq] at hz2; omega
        · exact Or.inr ⟨heq.trans h1, Or.inr ⟨hp, hg.tail h2⟩⟩
        · exact Or.inl (heq ▸ Fin.lt_def.mpr (by omega))
  intro a haa
  rcases hreach haa with hlt | ⟨_, ⟨_, hg⟩ | ⟨_, hg⟩⟩
  · exact lt_irrefl a.1 hlt
  · exact hG0 a.2 hg
  · exact hGintra a.2 hg

private lemma condEntropyRVReal_eq_zero_of_ae_comp {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) (f : Y → X) (hf : ∀ᵐ ω ∂P, U ω = f (V ω)) :
    condEntropyRVReal U V P = 0 := by
  have hmap : P.map (fun ω ↦ (U ω, V ω)) = P.map (fun ω ↦ ((f ∘ V) ω, V ω)) :=
    Measure.map_congr (hf.mono fun ω hω ↦ Prod.ext hω rfl)
  rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
  exact condEntropyRVReal_comp_self Measurable.of_discrete hV

private lemma condMutualInfoRVReal_eq_of_subsingleton_right {Ω X Y Z₁ Z₂ : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z₁] [MeasurableSpace Z₁] [MeasurableSingletonClass Z₁]
    [Fintype Z₂] [MeasurableSpace Z₂] [MeasurableSingletonClass Z₂]
    [Subsingleton Z₁] [Nonempty Z₁] [Subsingleton Z₂] [Nonempty Z₂]
    {U : Ω → X} {V : Ω → Y} (W₁ : Ω → Z₁) (W₂ : Ω → Z₂) {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW₁ : AEMeasurable W₁ P) :
    condMutualInfoRVReal U V W₂ P = condMutualInfoRVReal U V W₁ P := by
  obtain ⟨z₁⟩ := (inferInstance : Nonempty Z₁)
  obtain ⟨z₂⟩ := (inferInstance : Nonempty Z₂)
  let eZ : Z₁ ≃ᵐ Z₂ :=
    { toFun := fun _ ↦ z₂
      invFun := fun _ ↦ z₁
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hW : W₂ = eZ ∘ W₁ := funext fun _ ↦ Subsingleton.elim _ _
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, hW,
    condEntropyRVReal_comp_equiv_right eZ hU hW₁,
    condEntropyRVReal_comp_equiv_right eZ hV hW₁,
    condEntropyRVReal_comp_equiv_right eZ (hU.prodMk hV) hW₁]

/-- **Transition-network entropy identity (`4_info_dev.tex:270-282`)**:
for a 1-step unrolled Dynamic Bayesian Network `D = dbnUnrolledDigraph 1 ⊥ Gintra Gtrans` whose
target variables `X (1, j)` are almost surely deterministic functions of their parent variables,
Theorem 4.1 gives $\mathcal{H}(\mathcal{G}) = \sum_{i} \mathcal{H}(X_i^t) = \mathcal{H}(\bm{X}^t)$
(even in the presence of acyclic intra-slice dependencies `Gintra` at time `1`). -/
theorem bayesianNetwork_transition_entropy_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {α : (Fin 2 × V) → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {Gintra Gtrans : Digraph V} {X : ∀ v : Fin 2 × V, Ω → α v} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hbn : IsBayesianNetwork (dbnUnrolledDigraph 1 (⊥ : Digraph V) Gintra Gtrans) X P)
    (hdet : ∀ j : V, ∃ f : (∀ p : ↥(parentFinset
        (dbnUnrolledDigraph 1 (⊥ : Digraph V) Gintra Gtrans) (1, j)), α p.1) → α (1, j),
      ∀ᵐ ω ∂P, X (1, j) ω = f (fun p ↦ X p.1 ω)) :
    shannonEntropyRVReal (fun ω v ↦ X v ω) P = ∑ i : V, shannonEntropyRVReal (X (0, i)) P ∧
      shannonEntropyRVReal (fun ω v ↦ X v ω) P =
        shannonEntropyRVReal (fun ω (i : V) ↦ X (0, i) ω) P := by
  classical
  let D := dbnUnrolledDigraph 1 (⊥ : Digraph V) Gintra Gtrans
  have h0_prim : ∀ i : V, IsPrimaryNode D (0, i) := by
    intro i u hu
    rcases hu with ⟨h1, ⟨_, hbot⟩ | ⟨hp, _⟩⟩ | ⟨hstep, _⟩
    · exact hbot
    · change 0 < u.1.1 at hp
      have h0 : u.1.1 = (0 : Fin 2).1 := congrArg Fin.val h1
      omega
    · change u.1.1 + 1 = 0 at hstep
      omega
  have h1_zero : ∀ j : V, (1, j) ∈ primaryNodes D →
      shannonEntropyRVReal (X (1, j)) P = 0 := by
    intro j hj
    have hemp : ∀ p : ↥(parentFinset D (1, j)), False := fun p ↦ by
      have hp := Digraph.mem_inNeighborSet_iff.mp (mem_parentFinset_iff.mp p.2)
      exact (mem_primaryNodes_iff.mp hj) _ hp
    obtain ⟨f, hf⟩ := hdet j
    let g0 : ∀ p : ↥(parentFinset D (1, j)), α p.1 := fun p ↦ (hemp p).elim
    have hconst : ∀ᵐ ω ∂P, X (1, j) ω = f g0 :=
      hf.mono fun ω hω ↦ hω.trans (congrArg f (funext fun p ↦ (hemp p).elim))
    have hmap : P.map (X (1, j)) = P.map (fun _ ↦ f g0) := Measure.map_congr hconst
    rw [shannonEntropyRVReal_def, hmap, ← shannonEntropyRVReal_def, shannonEntropyRVReal_const]
  have hanc_zero : ∀ a ∈ ancillaryNodes D,
      condEntropyRVReal (X a) (fun ω (p : ↥(parentFinset D a)) ↦ X p.1 ω) P = 0 := by
    intro ⟨t, j⟩ ha
    have ht1 : t = 1 := by
      fin_cases t
      · exact absurd (mem_primaryNodes_iff.mpr (h0_prim j))
          (Finset.disjoint_right.mp (disjoint_primaryNodes_ancillaryNodes D) ha)
      · rfl
    subst ht1
    obtain ⟨f, hf⟩ := hdet j
    exact condEntropyRVReal_eq_zero_of_ae_comp
      (AEMeasurable.of_eval fun p ↦ hbn.aemeasurable p.1) f hf
  have hmain : shannonEntropyRVReal (fun ω v ↦ X v ω) P =
      ∑ i : V, shannonEntropyRVReal (X (0, i)) P := by
    rw [bayesianNetwork_entropy_eq hbn, Finset.sum_eq_zero hanc_zero, add_zero]
    let s0 : Finset (Fin 2 × V) := Finset.univ.image (fun i : V ↦ ((0 : Fin 2), i))
    have hs0_sub : s0 ⊆ primaryNodes D := fun v hv ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact mem_primaryNodes_iff.mpr (h0_prim i)
    rw [← Finset.sum_sdiff hs0_sub]
    have hdiff0 : ∑ v ∈ primaryNodes D \ s0, shannonEntropyRVReal (X v) P = 0 := by
      refine Finset.sum_eq_zero fun ⟨t, j⟩ hv ↦ ?_
      obtain ⟨hprim, hnot⟩ := Finset.mem_sdiff.mp hv
      have ht1 : t = 1 := by
        fin_cases t
        · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hnot
        · rfl
      subst ht1
      exact h1_zero j hprim
    rw [hdiff0, zero_add, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
  have hreach0 : ∀ {i u : V},
      Relation.ReflTransGen D.Adj ((0 : Fin 2), i) ((0 : Fin 2), u) → i = u := by
    have hgen : ∀ {a b : Fin 2 × V},
        Relation.ReflTransGen D.Adj a b → a.1 = 0 → b.1 = 0 → a = b := by
      intro a b hab
      induction hab with
      | refl => intro _ _; rfl
      | @tail x y _ hxy _ =>
        intro _ hb
        exfalso
        rcases hxy with ⟨h1, ⟨_, hbot⟩ | ⟨hp, _⟩⟩ | ⟨hx, _⟩
        · exact hbot
        · change 0 < x.1.1 at hp
          have hxv : x.1.1 = 0 := (congrArg Fin.val h1).trans (congrArg Fin.val hb)
          omega
        · change x.1.1 + 1 = y.1.1 at hx
          rw [hb] at hx
          omega
    intro i u hiu
    exact congrArg Prod.snd (hgen hiu rfl rfl)
  have hbn0 : IsBayesianNetwork (⊥ : Digraph V) (fun i ω ↦ X (0, i) ω) P := by
    refine ⟨Digraph.isAcyclic_bot, fun i ↦ hbn.aemeasurable (0, i), fun i ↦ ?_⟩
    have hsub : ∀ u : ↥(nonDescendantNonParentFinset (⊥ : Digraph V) i),
        ((0 : Fin 2), u.1) ∈ nonDescendantNonParentFinset D (0, i) := fun u ↦ by
      have hu := mem_nonDescendantNonParentFinset_iff.mp u.2
      rw [mem_nonDescendantNonParentFinset_iff]
      refine ⟨⟨Set.mem_univ _, fun hdesc ↦ ?_⟩, fun hp ↦
        h0_prim i _ (Digraph.mem_inNeighborSet_iff.mp hp)⟩
      obtain ⟨w, hw, hwu⟩ := Digraph.mem_descendantSet_iff.mp hdesc
      rw [Set.mem_singleton_iff] at hw; subst hw
      exact hu.1.2 (Digraph.mem_descendantSet_iff.mpr
        ⟨i, rfl, (hreach0 hwu) ▸ Relation.ReflTransGen.refl⟩)
    let fMid : (∀ u : ↥(nonDescendantNonParentFinset D (0, i)), α u.1) →
        (∀ u : ↥(nonDescendantNonParentFinset (⊥ : Digraph V) i), α (0, u.1)) :=
      fun g u ↦ g ⟨((0 : Fin 2), u.1), hsub u⟩
    have hV : AEMeasurable
        (fun ω (u : ↥(nonDescendantNonParentFinset D (0, i))) ↦ X u.1 ω) P :=
      AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1
    have hV' : AEMeasurable
        (fun ω (u : ↥(nonDescendantNonParentFinset (⊥ : Digraph V) i)) ↦ X (0, u.1) ω) P :=
      AEMeasurable.of_eval fun u ↦ hbn.aemeasurable (0, u.1)
    have hPar : AEMeasurable
        (fun ω (p : ↥(parentFinset D (0, i))) ↦ X p.1 ω) P :=
      AEMeasurable.of_eval fun p ↦ hbn.aemeasurable p.1
    have hmi1 : condMutualInfoRVReal (X (0, i))
        (fun ω (u : ↥(nonDescendantNonParentFinset (⊥ : Digraph V) i)) ↦ X (0, u.1) ω)
        (fun ω (p : ↥(parentFinset D (0, i))) ↦ X p.1 ω) P = 0 :=
      condMutualInfoRVReal_eq_zero_of_comp_mid (hbn.aemeasurable (0, i)) hV hV' hPar fMid rfl
        (hbn.localMarkov (0, i))
    have hempD : ∀ p : ↥(parentFinset D (0, i)), False := fun p ↦
      h0_prim i _ (Digraph.mem_inNeighborSet_iff.mp (mem_parentFinset_iff.mp p.2))
    have hempBot : ∀ p : ↥(parentFinset (⊥ : Digraph V) i), False := fun p ↦
      Digraph.mem_inNeighborSet_iff.mp (mem_parentFinset_iff.mp p.2)
    have : Subsingleton (∀ p : ↥(parentFinset D (0, i)), α p.1) :=
      ⟨fun _ _ ↦ funext fun p ↦ (hempD p).elim⟩
    have : Nonempty (∀ p : ↥(parentFinset D (0, i)), α p.1) :=
      ⟨fun p ↦ (hempD p).elim⟩
    have : Subsingleton (∀ p : ↥(parentFinset (⊥ : Digraph V) i), α (0, p.1)) :=
      ⟨fun _ _ ↦ funext fun p ↦ (hempBot p).elim⟩
    have : Nonempty (∀ p : ↥(parentFinset (⊥ : Digraph V) i), α (0, p.1)) :=
      ⟨fun p ↦ (hempBot p).elim⟩
    rw [condMutualInfoRVReal_eq_of_subsingleton_right
      (fun ω (p : ↥(parentFinset D (0, i))) ↦ X p.1 ω)
      (fun ω (p : ↥(parentFinset (⊥ : Digraph V) i)) ↦ X (0, p.1) ω)
      (hbn.aemeasurable (0, i)) hV' hPar]
    exact hmi1
  have hbot_ent : shannonEntropyRVReal (fun ω (i : V) ↦ X (0, i) ω) P =
      ∑ i : V, shannonEntropyRVReal (X (0, i)) P := by
    rw [bayesianNetwork_entropy_eq hbn0]
    have hp : primaryNodes (⊥ : Digraph V) = Finset.univ := by
      ext i
      rw [mem_primaryNodes_iff, isPrimaryNode_def]
      simp only [Finset.mem_univ, Digraph.bot_adj, not_false_eq_true, implies_true]
    have ha : ancillaryNodes (⊥ : Digraph V) = ∅ := by
      ext i
      rw [mem_ancillaryNodes_iff, isAncillaryNode_iff_exists_adj]
      simp only [Finset.notMem_empty, Digraph.bot_adj, exists_false]
    rw [hp, ha, Finset.sum_empty, add_zero]
  exact ⟨hmain, hmain.trans hbot_ent.symm⟩

end TransitionUnrolledDBN

section DBNTrajectories

/-- Dynamic Bayesian Network $T$-step trajectory distribution
$(\rho \times \bm{P}^T)(x_{0:T}) = \rho(x_0) \prod_{t=0}^{T-1} \bm{P}(x_t, x_{t+1})$
(`Basic.markovPathDist`, `4_info_dev.tex:78`). -/
abbrev dbnPathDist {X : Type*} (T : ℕ) (ρ : X → ℝ) (P : Matrix X X ℝ)
    (path : Fin (T + 1) → X) : ℝ :=
  markovPathDist T ρ P path

/-- Unfolding lemma for `dbnPathDist`. -/
lemma dbnPathDist_def {X : Type*} (T : ℕ) (ρ : X → ℝ) (P : Matrix X X ℝ)
    (path : Fin (T + 1) → X) :
    dbnPathDist T ρ P path =
      ρ (path 0) * ∏ t : Fin T, P (path t.castSucc) (path t.succ) := by rfl

private def dbnPathSplitEquiv (T : ℕ) (X : Type*) :
    (Fin (T + 2) → X) ≃ (Fin (T + 1) → X) × X where
  toFun x := (Fin.init x, x (Fin.last (T + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv _ := Prod.ext (by simp) (by simp)

private lemma dbnPathDist_succ_split {X : Type*} (T : ℕ) (ρ : X → ℝ) (P : Matrix X X ℝ)
    (x' : Fin (T + 1) → X) (y : X) :
    dbnPathDist (T + 1) ρ P ((dbnPathSplitEquiv T X).symm (x', y)) =
      dbnPathDist T ρ P x' * P (x' (Fin.last T)) y := by
  rw [dbnPathDist_def, dbnPathDist_def,
    show (dbnPathSplitEquiv T X).symm (x', y) = Fin.snoc x' y from rfl,
    Fin.snoc_apply_zero, Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; ring

/-- When $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, `dbnPathDist T ρ P`
is a probability distribution on $T$-step trajectories $X^{T+1}$. -/
theorem isProbDist_dbnPathDist {X : Type*} [Fintype X] (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsProbDist (dbnPathDist T ρ P) :=
  isProbDist_markovPathDist T hρ hP

/-- Step-wise trajectory entropy chain rule for Dynamic Bayesian Networks: for any nonnegative
initial distribution $\rho$ and row-stochastic transition matrix $\bm{P}$, appending one Markov
transition step adds the expected row entropy at the terminal state $x_T$. -/
theorem finiteShannonEntropy_dbnPathDist_succ {X : Type*} [Fintype X] (T : ℕ) {ρ : X → ℝ}
    {P : Matrix X X ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    finiteShannonEntropy (dbnPathDist (T + 1) ρ P) =
      finiteShannonEntropy (dbnPathDist T ρ P) +
        ∑ x : Fin (T + 1) → X, dbnPathDist T ρ P x * rowCondEntropy P (x (Fin.last T)) := by
  rw [finiteShannonEntropy_def, ← Equiv.sum_comp (dbnPathSplitEquiv T X).symm,
    Fintype.sum_prod_type, finiteShannonEntropy_def]
  have hrow : ∀ x' : Fin (T + 1) → X,
      (∑ y : X, dbnPathDist (T + 1) ρ P ((dbnPathSplitEquiv T X).symm (x', y)) *
          Real.log (dbnPathDist (T + 1) ρ P ((dbnPathSplitEquiv T X).symm (x', y)))) =
        dbnPathDist T ρ P x' * Real.log (dbnPathDist T ρ P x') -
          dbnPathDist T ρ P x' * rowCondEntropy P (x' (Fin.last T)) := fun x' ↦ by
    simp_rw [dbnPathDist_succ_split]
    by_cases hx : dbnPathDist T ρ P x' = 0
    · simp [hx]
    · have hnonneg : 0 ≤ dbnPathDist T ρ P x' := by
        rw [dbnPathDist_def]
        exact mul_nonneg (hρ _) (Finset.prod_nonneg fun t _ ↦ hP.nonneg _ _)
      have hx_pos : 0 < dbnPathDist T ρ P x' := lt_of_le_of_ne hnonneg (Ne.symm hx)
      have hterm : ∀ y : X,
          dbnPathDist T ρ P x' * P (x' (Fin.last T)) y *
              Real.log (dbnPathDist T ρ P x' * P (x' (Fin.last T)) y) =
            (dbnPathDist T ρ P x' * Real.log (dbnPathDist T ρ P x')) *
                P (x' (Fin.last T)) y +
              dbnPathDist T ρ P x' *
                (P (x' (Fin.last T)) y * Real.log (P (x' (Fin.last T)) y)) := fun y ↦ by
        by_cases hPy : P (x' (Fin.last T)) y = 0
        · simp [hPy]
        · have hPy_pos : 0 < P (x' (Fin.last T)) y :=
            lt_of_le_of_ne (hP.nonneg _ _) (Ne.symm hPy)
          rw [Real.log_mul hx_pos.ne' hPy_pos.ne']; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP.row_sum, mul_one, ← Finset.mul_sum,
        rowCondEntropy_def, finiteShannonEntropy_def]
      ring
  simp_rw [hrow, Finset.sum_sub_distrib]
  ring

/-- Time-$t$ marginal distribution $(\rho \bm{P}^t)$ of a homogeneous Dynamic Bayesian Network. -/
def dbnTimeMarginal {X : Type*} [Fintype X] (t : ℕ) (ρ : X → ℝ) (P : Matrix X X ℝ) : X → ℝ :=
  Nat.iterate (fun μ ↦ outputMarginal μ P) t ρ

@[simp]
lemma dbnTimeMarginal_zero {X : Type*} [Fintype X] (ρ : X → ℝ) (P : Matrix X X ℝ) :
    dbnTimeMarginal 0 ρ P = ρ := by rfl

@[simp]
lemma dbnTimeMarginal_succ {X : Type*} [Fintype X] (t : ℕ) (ρ : X → ℝ) (P : Matrix X X ℝ) :
    dbnTimeMarginal (t + 1) ρ P = outputMarginal (dbnTimeMarginal t ρ P) P :=
  Function.iterate_succ_apply' _ t ρ

private lemma sum_dbnPathDist_last_mul {X : Type*} [Fintype X] (T : ℕ) (ρ : X → ℝ)
    (P : Matrix X X ℝ) (f : X → ℝ) :
    (∑ x : Fin (T + 1) → X, dbnPathDist T ρ P x * f (x (Fin.last T))) =
      ∑ y : X, dbnTimeMarginal T ρ P y * f y := by
  induction T generalizing f with
  | zero =>
    simp_rw [dbnPathDist_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      dbnTimeMarginal_zero]
    exact Equiv.sum_comp (Equiv.funUnique (Fin 1) X) fun y ↦ ρ y * f y
  | succ T ih =>
    rw [← Equiv.sum_comp (dbnPathSplitEquiv T X).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit : ∀ (y : X) (x' : Fin (T + 1) → X),
        dbnPathDist (T + 1) ρ P ((dbnPathSplitEquiv T X).symm (x', y)) *
            f (((dbnPathSplitEquiv T X).symm (x', y)) (Fin.last (T + 1))) =
          dbnPathDist T ρ P x' * (P (x' (Fin.last T)) y * f y) := fun y x' ↦ by
      rw [dbnPathDist_succ_split,
        show ((dbnPathSplitEquiv T X).symm (x', y)) (Fin.last (T + 1)) = y from by
          dsimp [dbnPathSplitEquiv]; exact Fin.snoc_last _ _,
        mul_assoc]
    simp_rw [hsplit]
    rw [dbnTimeMarginal_succ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ih (fun z ↦ P z y * f y), outputMarginal_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Closed-form $T$-step Dynamic Bayesian Network trajectory entropy chain rule: for any
nonnegative initial distribution $\rho$ and row-stochastic transition matrix $\bm{P}$,
$$\mathcal{H}(\rho \times \bm{P}^T) = \mathcal{H}(\rho) + \sum_{t=0}^{T-1} h(\rho \bm{P}^t).$$ -/
theorem finiteShannonEntropy_dbnPathDist {X : Type*} [Fintype X] (T : ℕ) {ρ : X → ℝ}
    {P : Matrix X X ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    finiteShannonEntropy (dbnPathDist T ρ P) =
      finiteShannonEntropy ρ + ∑ t : Fin T, condPathEntropy (dbnTimeMarginal t.1 ρ P) P := by
  induction T with
  | zero =>
    rw [Fin.sum_univ_zero, add_zero, finiteShannonEntropy_def, finiteShannonEntropy_def]
    have h0 :
        (fun x : Fin (0 + 1) → X ↦
          dbnPathDist 0 ρ P x * Real.log (dbnPathDist 0 ρ P x)) =
        fun x : Fin 1 → X ↦ ρ (x 0) * Real.log (ρ (x 0)) := by
      funext x
      simp [dbnPathDist_def]
    rw [h0]
    congr 1
    exact Equiv.sum_comp (Equiv.funUnique (Fin 1) X) fun y ↦ ρ y * Real.log (ρ y)
  | succ T ih =>
    rw [finiteShannonEntropy_dbnPathDist_succ T hρ hP, ih,
      sum_dbnPathDist_last_mul T ρ P (rowCondEntropy P), ← condPathEntropy_def,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- On a stationary Dynamic Bayesian Network with nonnegative stationary distribution $\pi$
($\pi \bm{P} = \pi$), trajectory entropy grows linearly as
$\mathcal{H}(\pi \times \bm{P}^T) = \mathcal{H}(\pi) + T \cdot h(\pi)$. -/
theorem finiteShannonEntropy_dbnPathDist_stationary {X : Type*} [Fintype X] (T : ℕ)
    {π : X → ℝ} {P : Matrix X X ℝ} (hπ : ∀ x, 0 ≤ π x) (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) :
    finiteShannonEntropy (dbnPathDist T π P) =
      finiteShannonEntropy π + (T : ℝ) * condPathEntropy π P := by
  have hmarg : ∀ t : ℕ, dbnTimeMarginal t π P = π := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [dbnTimeMarginal_succ, ih, outputMarginal_eq_self_of_isStationaryMeasure hstat]
  rw [finiteShannonEntropy_dbnPathDist T hπ hP]
  simp_rw [hmarg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Probability measure on $T$-step trajectories $X^{T+1}$ induced by `dbnPathDist T ρ P`. -/
def dbnPathMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ} (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    Measure (Fin (T + 1) → X) :=
  (PMF.ofFintype (fun path ↦ ENNReal.ofReal (dbnPathDist T ρ P path)) (by
    have hp := isProbDist_dbnPathDist T hρ hP
    rw [← ENNReal.ofReal_sum_of_nonneg (fun path _ ↦ hp.nonneg path), hp.sum_eq_one,
      ENNReal.ofReal_one])).toMeasure

/-- `dbnPathMeasure T hρ hP` is a probability measure. -/
theorem isProbabilityMeasure_dbnPathMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsProbabilityMeasure (dbnPathMeasure T hρ hP) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma dbnPathMeasure_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (path : Fin (T + 1) → X) :
    (dbnPathMeasure T hρ hP).real {path} = dbnPathDist T ρ P path := by
  rw [dbnPathMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal ((isProbDist_dbnPathDist T hρ hP).nonneg path)]

private lemma dbnPathMeasure_real_set {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (s : Set (Fin (T + 1) → X))
    [DecidablePred (· ∈ s)] :
    (dbnPathMeasure T hρ hP).real s =
      ∑ path : Fin (T + 1) → X, if path ∈ s then dbnPathDist T ρ P path else 0 := by
  let Q := dbnPathMeasure T hρ hP
  have := isProbabilityMeasure_dbnPathMeasure T hρ hP
  rw [Measure.real]
  have hpart : Q s = ∑ path ∈ Finset.univ.filter (· ∈ s), Q {path} := by
    conv_lhs =>
      rw [show s = ⋃ path ∈ Finset.univ.filter (· ∈ s),
          ({path} : Set (Fin (T + 1) → X)) from by ext path; simp]
    exact MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      fun _ _ ↦ measurableSet_singleton _
  rw [hpart, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top Q _, Finset.sum_filter]
  exact Finset.sum_congr rfl fun path _ ↦ by
    split_ifs <;> [rw [← Measure.real, dbnPathMeasure_real_singleton]; rfl]

private lemma sum_dbnPathDist_prefix_add {X : Type*} [Fintype X] (k d : ℕ)
    (ρ : X → ℝ) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (f : (Fin (k + 1) → X) → ℝ) :
    (∑ path : Fin (k + d + 1) → X,
        dbnPathDist (k + d) ρ P path * f (fun i : Fin (k + 1) ↦ path ⟨i.1, by omega⟩)) =
      ∑ p : Fin (k + 1) → X, dbnPathDist k ρ P p * f p := by
  induction d with
  | zero => simp
  | succ d ih =>
    change (∑ path : Fin ((k + d) + 1 + 1) → X,
        dbnPathDist ((k + d) + 1) ρ P path * f (fun i : Fin (k + 1) ↦ path ⟨i.1, by omega⟩)) =
      ∑ p : Fin (k + 1) → X, dbnPathDist k ρ P p * f p
    rw [← Equiv.sum_comp (dbnPathSplitEquiv (k + d) X).symm, Fintype.sum_prod_type]
    have hstep : ∀ x' : Fin (k + d + 1) → X,
        (∑ y : X, dbnPathDist ((k + d) + 1) ρ P ((dbnPathSplitEquiv (k + d) X).symm (x', y)) *
            f (fun i : Fin (k + 1) ↦
              ((dbnPathSplitEquiv (k + d) X).symm (x', y)) ⟨i.1, by omega⟩)) =
          dbnPathDist (k + d) ρ P x' * f (fun i : Fin (k + 1) ↦ x' ⟨i.1, by omega⟩) :=
      fun x' ↦ by
      have hterm : ∀ y : X,
          dbnPathDist ((k + d) + 1) ρ P ((dbnPathSplitEquiv (k + d) X).symm (x', y)) *
              f (fun i : Fin (k + 1) ↦
                ((dbnPathSplitEquiv (k + d) X).symm (x', y)) ⟨i.1, by omega⟩) =
            (dbnPathDist (k + d) ρ P x' * f (fun i : Fin (k + 1) ↦ x' ⟨i.1, by omega⟩)) *
              P (x' (Fin.last (k + d))) y := fun y ↦ by
        rw [dbnPathDist_succ_split]
        have hfn : (fun i : Fin (k + 1) ↦
              ((dbnPathSplitEquiv (k + d) X).symm (x', y)) ⟨i.1, by omega⟩) =
            fun i : Fin (k + 1) ↦ x' ⟨i.1, by omega⟩ := by
          funext i
          dsimp [dbnPathSplitEquiv]
          have hcs : (⟨i.1, by omega⟩ : Fin ((k + d) + 1 + 1)) =
              Fin.castSucc (⟨i.1, by omega⟩ : Fin (k + d + 1)) := rfl
          rw [hcs, Fin.snoc_castSucc]
        rw [hfn]; ring
      simp_rw [hterm, ← Finset.mul_sum, hP.row_sum, mul_one]
    simp_rw [hstep]
    exact ih

/-- Prefix marginalization of the $T$-step DBN trajectory distribution down to step `k ≤ T`. -/
theorem sum_dbnPathDist_prefix {X : Type*} [Fintype X] {k T : ℕ} (hk : k ≤ T)
    (ρ : X → ℝ) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (f : (Fin (k + 1) → X) → ℝ) :
    (∑ path : Fin (T + 1) → X,
        dbnPathDist T ρ P path * f (fun i : Fin (k + 1) ↦ path ⟨i.1, by omega⟩)) =
      ∑ p : Fin (k + 1) → X, dbnPathDist k ρ P p * f p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact sum_dbnPathDist_prefix_add k d ρ hP f

/-- **Markov trajectory verification for Dynamic Bayesian Networks**:
the coordinate process `(t, ()) ↦ γ t` under `dbnPathMeasure T hρ hP` is a Bayesian network on the
unrolled Markov chain digraph
`dbnUnrolledDigraph T (⊥ : Digraph Unit) (⊥ : Digraph Unit) (⊤ : Digraph Unit)`. -/
theorem isBayesianNetwork_dbnPathMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsBayesianNetwork
      (dbnUnrolledDigraph T (⊥ : Digraph Unit) (⊥ : Digraph Unit) (⊤ : Digraph Unit))
      (fun v (γ : Fin (T + 1) → X) ↦ γ v.1) (dbnPathMeasure T hρ hP) := by
  classical
  let D := dbnUnrolledDigraph T (⊥ : Digraph Unit) (⊥ : Digraph Unit) (⊤ : Digraph Unit)
  have := isProbabilityMeasure_dbnPathMeasure T hρ hP
  have hreach_ge : ∀ {t : Fin (T + 1)} {u : Fin (T + 1) × Unit},
      u ∈ D.descendantSet {(t, ())} ↔ t.1 ≤ u.1.1 := by
    intro t ⟨s, su⟩
    cases su
    constructor
    · intro hdesc
      obtain ⟨w, hw, hwu⟩ := Digraph.mem_descendantSet_iff.mp hdesc
      rw [Set.mem_singleton_iff] at hw; subst hw
      have hgen : ∀ {a b : Fin (T + 1) × Unit},
          Relation.ReflTransGen D.Adj a b → a.1.1 ≤ b.1.1 := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | tail _ hxy ih =>
          rcases hxy with ⟨_, ⟨_, hbot⟩ | ⟨_, hbot⟩⟩ | ⟨h1, _⟩
          · exact False.elim hbot
          · exact False.elim hbot
          · exact ih.trans (by omega)
      exact hgen hwu
    · intro hle
      rw [Digraph.mem_descendantSet_iff]
      refine ⟨(t, ()), rfl, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hstep : ∀ (m : ℕ) (hm : t.1 + m < T + 1),
          Relation.ReflTransGen D.Adj (t, ()) (⟨t.1 + m, hm⟩, ()) := by
        intro m hm
        induction m with
        | zero =>
          have hfin : (⟨t.1 + 0, hm⟩ : Fin (T + 1)) = t := Fin.ext (by simp)
          rw [hfin]
        | succ m ih =>
          refine (ih (by omega)).tail ?_
          right
          exact ⟨rfl, trivial⟩
      have hfin : (⟨t.1 + d, by omega⟩ : Fin (T + 1)) = s := Fin.ext hd.symm
      simpa [hfin] using hstep d (by omega)
  refine ⟨isAcyclic_dbnUnrolledDigraph T Digraph.isAcyclic_bot Digraph.isAcyclic_bot _,
    fun v ↦ (measurable_pi_apply v.1).aemeasurable, fun ⟨t, tu⟩ ↦ ?_⟩
  cases tu
  have hU : AEMeasurable (fun γ : Fin (T + 1) → X ↦ γ t) (dbnPathMeasure T hρ hP) :=
    (measurable_pi_apply t).aemeasurable
  have hS : AEMeasurable (fun γ (u : ↥(nonDescendantNonParentFinset D (t, ()))) ↦ γ u.1.1)
      (dbnPathMeasure T hρ hP) :=
    AEMeasurable.of_eval fun u ↦ (measurable_pi_apply u.1.1).aemeasurable
  have hPar : AEMeasurable (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1)
      (dbnPathMeasure T hρ hP) :=
    AEMeasurable.of_eval fun p ↦ (measurable_pi_apply p.1.1).aemeasurable
  cases ht : t.1 with
  | zero =>
    have hnd : nonDescendantNonParentFinset D (t, ()) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hu1 := (mem_nonDescendantNonParentFinset_iff.mp hu).1.2
      exact hu1 (hreach_ge.mpr (by rw [ht]; exact Nat.zero_le _))
    have : Subsingleton (↥(nonDescendantNonParentFinset D (t, ())) → X) :=
      ⟨fun _ _ ↦ funext fun u ↦ False.elim (Finset.notMem_empty u.1 (hnd ▸ u.2))⟩
    exact condMutualInfoRVReal_eq_zero_of_subsingleton_mid hU hS hPar
  | succ k =>
    have hk_le : k + 1 ≤ T := by have := t.isLt; omega
    let kFin : Fin (T + 1) := ⟨k, by omega⟩
    have hk_par : (kFin, ()) ∈ parentFinset D (t, ()) := by
      rw [mem_parentFinset_iff, Digraph.mem_inNeighborSet_iff]
      right; exact ⟨by dsimp [kFin]; omega, trivial⟩
    have hpar_eq : ∀ p : ↥(parentFinset D (t, ())), p = ⟨(kFin, ()), hk_par⟩ := fun p ↦ by
      have hp := Digraph.mem_inNeighborSet_iff.mp (mem_parentFinset_iff.mp p.2)
      rcases hp with ⟨_, ⟨_, hbot⟩ | ⟨_, hbot⟩⟩ | ⟨h1, _⟩
      · exact False.elim hbot
      · exact False.elim hbot
      · dsimp only at h1
        exact Subtype.ext (Prod.ext (Fin.ext (by dsimp [kFin]; omega)) (Subsingleton.elim _ _))
    have hnd_iff : ∀ u : Fin (T + 1) × Unit,
        u ∈ nonDescendantNonParentFinset D (t, ()) ↔ u.1.1 < k := fun u ↦ by
      have hu_lt : u.1.1 < T + 1 := u.1.isLt
      rw [mem_nonDescendantNonParentFinset_iff]
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, hreach_ge, Digraph.mem_inNeighborSet_iff]
      dsimp only [D]
      constructor
      · rintro ⟨hnot_ge, hnot_par⟩
        have hlt : u.1.1 < k + 1 := by omega
        have hne : u.1.1 ≠ k := fun heq ↦
          hnot_par (Or.inr ⟨by dsimp only; omega, trivial⟩)
        omega
      · intro hlt
        refine ⟨by omega, fun hadj ↦ ?_⟩
        rcases hadj with ⟨_, ⟨_, hbot⟩ | ⟨_, hbot⟩⟩ | ⟨h1, _⟩
        · exact hbot
        · exact hbot
        · dsimp only at h1; omega
    rw [condMutualInfoRVReal_eq_zero_iff hU hS hPar]
    intro x y z
    simp_rw [dbnPathMeasure_real_set]
    let z0 : X := z ⟨(kFin, ()), hk_par⟩
    let yPrefix : Fin k → X := fun s ↦
      y ⟨(⟨s.1, by omega⟩, ()), (hnd_iff (⟨s.1, by omega⟩, ())).mpr s.isLt⟩
    let pathK : Fin (k + 1) → X := Fin.snoc yPrefix z0
    let pathK1 : Fin (k + 2) → X := Fin.snoc pathK x
    have hyz_iff : ∀ γ : Fin (T + 1) → X,
        ((fun u : ↥(nonDescendantNonParentFinset D (t, ())) ↦ γ u.1.1) = y ∧
          (fun p : ↥(parentFinset D (t, ())) ↦ γ p.1.1) = z) ↔
        (fun i : Fin (k + 1) ↦ γ ⟨i.1, by omega⟩) = pathK := fun γ ↦ by
      constructor
      · rintro ⟨hy, hz⟩
        funext i
        by_cases hik : i.1 < k
        · have hi_eq : (⟨i.1, by omega⟩ : Fin (T + 1)) = ⟨(⟨i.1, hik⟩ : Fin k).1, by omega⟩ :=
            Fin.ext rfl
          rw [hi_eq]
          have hyt := congrFun hy ⟨(⟨i.1, by omega⟩, ()),
            (hnd_iff (⟨i.1, by omega⟩, ())).mpr hik⟩
          have hics : i = Fin.castSucc (⟨i.1, hik⟩ : Fin k) := Fin.ext rfl
          have hsn : pathK i = yPrefix ⟨i.1, hik⟩ := by
            dsimp only [pathK]; conv_lhs => rw [hics]
            rw [Fin.snoc_castSucc]
          exact hyt.trans hsn.symm
        · have hik_eq : i.1 = k := by have := i.isLt; omega
          have hi_fin : i = Fin.last k := Fin.ext hik_eq
          have hzt := congrFun hz ⟨(kFin, ()), hk_par⟩
          have hfin : (⟨i.1, by omega⟩ : Fin (T + 1)) = kFin := Fin.ext hik_eq
          rw [hfin, hzt, hi_fin]
          dsimp only [pathK]
          rw [Fin.snoc_last]
      · intro hpath
        refine ⟨funext fun ⟨⟨s, su⟩, hs⟩ ↦ ?_, funext fun p ↦ ?_⟩
        · cases su
          have hslt : s.1 < k := (hnd_iff (s, ())).mp hs
          have h1 := congrFun hpath (Fin.castSucc (⟨s.1, hslt⟩ : Fin k))
          dsimp only [pathK] at h1
          rw [Fin.snoc_castSucc] at h1
          exact (congrArg γ (Fin.ext rfl)).trans h1
        · rw [hpar_eq p]
          have h1 := congrFun hpath (Fin.last k)
          dsimp only [pathK] at h1
          rw [Fin.snoc_last] at h1
          exact (congrArg γ (Fin.ext rfl)).trans h1
    have hxyz_iff : ∀ γ : Fin (T + 1) → X,
        (γ t = x ∧ (fun u : ↥(nonDescendantNonParentFinset D (t, ())) ↦ γ u.1.1) = y ∧
          (fun p : ↥(parentFinset D (t, ())) ↦ γ p.1.1) = z) ↔
        (fun i : Fin (k + 2) ↦ γ ⟨i.1, by omega⟩) = pathK1 := fun γ ↦ by
      constructor
      · rintro ⟨hx, hy, hz⟩
        have hK := (hyz_iff γ).mp ⟨hy, hz⟩
        funext i
        by_cases hik : i.1 < k + 1
        · have hics : i = Fin.castSucc (⟨i.1, hik⟩ : Fin (k + 1)) := Fin.ext rfl
          have hsn : pathK1 i = pathK ⟨i.1, hik⟩ := by
            dsimp only [pathK1]; conv_lhs => rw [hics]
            rw [Fin.snoc_castSucc]
          rw [hsn, ← congrFun hK ⟨i.1, hik⟩]
        · have hik_eq : i.1 = k + 1 := by have := i.isLt; omega
          have hi_fin : i = Fin.last (k + 1) := Fin.ext hik_eq
          have hfin : (⟨i.1, by omega⟩ : Fin (T + 1)) = t := Fin.ext (by simp [hik_eq, ht])
          rw [hfin, hi_fin]
          dsimp only [pathK1]
          rw [Fin.snoc_last, hx]
      · intro hpath
        have hx : γ t = x := by
          have h1 := congrFun hpath (Fin.last (k + 1))
          have ht_fin : t = ⟨(Fin.last (k + 1)).1, by omega⟩ := Fin.ext (by simp [ht])
          simpa [ht_fin, pathK1, Fin.snoc_last] using h1
        have hK : (fun i : Fin (k + 1) ↦ γ ⟨i.1, by omega⟩) = pathK := by
          funext i
          have h1 := congrFun hpath i.castSucc
          simpa [pathK1, Fin.snoc_castSucc] using h1
        exact ⟨hx, (hyz_iff γ).mpr hK⟩
    have hz_iff : ∀ γ : Fin (T + 1) → X,
        (fun p : ↥(parentFinset D (t, ())) ↦ γ p.1.1) = z ↔ γ kFin = z0 := fun γ ↦
      ⟨fun h ↦ congrFun h ⟨(kFin, ()), hk_par⟩,
       fun h ↦ funext fun p ↦ by rw [hpar_eq p]; exact h⟩
    have h4 : (∑ γ : Fin (T + 1) → X, if γ ∈ (fun γ ↦ γ t) ⁻¹' {x} ∩
          ((fun γ (u : ↥(nonDescendantNonParentFinset D (t, ()))) ↦ γ u.1.1) ⁻¹' {y} ∩
            (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z}) then
          dbnPathDist T ρ P γ else 0) = dbnPathDist k ρ P pathK * P z0 x := by
      have hite : ∀ γ : Fin (T + 1) → X,
          (if γ ∈ (fun γ ↦ γ t) ⁻¹' {x} ∩
              ((fun γ (u : ↥(nonDescendantNonParentFinset D (t, ()))) ↦ γ u.1.1) ⁻¹' {y} ∩
                (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z}) then
            dbnPathDist T ρ P γ else 0) =
          dbnPathDist T ρ P γ *
            if (fun i : Fin (k + 2) ↦ γ ⟨i.1, by omega⟩) = pathK1 then 1 else 0 := fun γ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hxyz_iff]
        split_ifs <;> simp
      simp_rw [hite]
      rw [sum_dbnPathDist_prefix hk_le ρ hP (fun p ↦ if p = pathK1 then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsp : pathK1 = (dbnPathSplitEquiv k X).symm (pathK, x) := rfl
      rw [hsp, dbnPathDist_succ_split]
      simp [pathK, Fin.snoc_last]
    have hyz : (∑ γ : Fin (T + 1) → X,
          if γ ∈ (fun γ (u : ↥(nonDescendantNonParentFinset D (t, ()))) ↦ γ u.1.1) ⁻¹' {y} ∩
              (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) = dbnPathDist k ρ P pathK := by
      have hite : ∀ γ : Fin (T + 1) → X,
          (if γ ∈ (fun γ (u : ↥(nonDescendantNonParentFinset D (t, ()))) ↦ γ u.1.1) ⁻¹' {y} ∩
              (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) =
          dbnPathDist T ρ P γ *
            if (fun i : Fin (k + 1) ↦ γ ⟨i.1, by omega⟩) = pathK then 1 else 0 := fun γ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hyz_iff]
        split_ifs <;> simp
      simp_rw [hite]
      rw [sum_dbnPathDist_prefix (Nat.le_of_succ_le hk_le) ρ hP
        (fun p ↦ if p = pathK then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hz_sum : (∑ γ : Fin (T + 1) → X,
          if γ ∈ (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) = dbnTimeMarginal k ρ P z0 := by
      have hite : ∀ γ : Fin (T + 1) → X,
          (if γ ∈ (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) =
          dbnPathDist T ρ P γ *
            if (fun i : Fin (k + 1) ↦ γ ⟨i.1, by omega⟩) (Fin.last k) = z0 then 1 else 0 :=
        fun γ ↦ by
        have hkfin : (⟨(Fin.last k).1, by omega⟩ : Fin (T + 1)) = kFin := Fin.ext rfl
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hz_iff, hkfin]
        split_ifs <;> simp
      simp_rw [hite]
      rw [sum_dbnPathDist_prefix (Nat.le_of_succ_le hk_le) ρ hP
        (fun p ↦ if p (Fin.last k) = z0 then 1 else 0)]
      rw [sum_dbnPathDist_last_mul k ρ P (fun u ↦ if u = z0 then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hxz_sum : (∑ γ : Fin (T + 1) → X,
          if γ ∈ (fun γ ↦ γ t) ⁻¹' {x} ∩
              (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) = dbnTimeMarginal k ρ P z0 * P z0 x := by
      have hite : ∀ γ : Fin (T + 1) → X,
          (if γ ∈ (fun γ ↦ γ t) ⁻¹' {x} ∩
              (fun γ (p : ↥(parentFinset D (t, ()))) ↦ γ p.1.1) ⁻¹' {z} then
            dbnPathDist T ρ P γ else 0) =
          dbnPathDist T ρ P γ *
            if (fun i : Fin (k + 2) ↦ γ ⟨i.1, by omega⟩) (Fin.last (k + 1)) = x ∧
                (fun i : Fin (k + 2) ↦ γ ⟨i.1, by omega⟩) ⟨k, by omega⟩ = z0 then 1 else 0 :=
        fun γ ↦ by
        have htfin : (⟨(Fin.last (k + 1)).1, by omega⟩ : Fin (T + 1)) = t :=
          Fin.ext (by simp [ht])
        have hkfin : (⟨k, by omega⟩ : Fin (T + 1)) = kFin := Fin.ext rfl
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hz_iff, htfin,
          hkfin]
        split_ifs <;> simp
      simp_rw [hite]
      rw [sum_dbnPathDist_prefix hk_le ρ hP
        (fun p ↦ if p (Fin.last (k + 1)) = x ∧ p ⟨k, by omega⟩ = z0 then 1 else 0)]
      rw [← Equiv.sum_comp (dbnPathSplitEquiv k X).symm, Fintype.sum_prod_type]
      have hstep : ∀ (p : Fin (k + 1) → X) (y : X),
          dbnPathDist (k + 1) ρ P ((dbnPathSplitEquiv k X).symm (p, y)) *
              (if ((dbnPathSplitEquiv k X).symm (p, y)) (Fin.last (k + 1)) = x ∧
                  ((dbnPathSplitEquiv k X).symm (p, y)) ⟨k, by omega⟩ = z0 then 1 else 0) =
            (if y = x then dbnPathDist k ρ P p *
                (if p (Fin.last k) = z0 then P z0 x else 0) else 0) := fun p y ↦ by
        rw [dbnPathDist_succ_split]
        dsimp [dbnPathSplitEquiv]
        have hcs : (⟨k, by omega⟩ : Fin (k + 2)) = Fin.castSucc (Fin.last k) := rfl
        simp only [Fin.snoc_last, hcs, Fin.snoc_castSucc]
        by_cases hy : y = x <;> by_cases hpz : p (Fin.last k) = z0 <;> simp [hy, hpz]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hterm : ∀ p : Fin (k + 1) → X,
          dbnPathDist k ρ P p * (if p (Fin.last k) = z0 then P z0 x else 0) =
            dbnPathDist k ρ P p * (if p (Fin.last k) = z0 then 1 else 0) * P z0 x := fun p ↦ by
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_mul,
        sum_dbnPathDist_last_mul k ρ P (fun u ↦ if u = z0 then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h4, hyz, hz_sum, hxz_sum]
    ring

/-- Unconditional non-degenerate joint-hypothesis witness for
`bayesianNetwork_transition_entropy_eq` on a 1-step binary Markov DBN (`T = 1`, `V = Unit`,
`X = Bool`) with non-uniform initial distribution `fun b ↦ if b then 1 / 4 else 3 / 4` and
deterministic negation transition, establishing `IsBayesianNetwork`, almost-sure parent
determinism, the collapsed entropy identity, and strictly positive total entropy. -/
theorem exists_bayesianNetwork_transition_entropy_eq :
    ∃ (ρ : Bool → ℝ) (P : Matrix Bool Bool ℝ) (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P),
      let D := dbnUnrolledDigraph 1 (⊥ : Digraph Unit) (⊥ : Digraph Unit) (⊤ : Digraph Unit)
      let μ := dbnPathMeasure 1 hρ hP
      let X : ∀ _ : Fin 2 × Unit, (Fin 2 → Bool) → Bool := fun v γ ↦ γ v.1
      IsBayesianNetwork D X μ ∧
      (∀ j : Unit, ∃ f : (↥(parentFinset D (1, j)) → Bool) → Bool,
        ∀ᵐ γ ∂μ, X (1, j) γ = f (fun p ↦ X p.1 γ)) ∧
      shannonEntropyRVReal (fun γ v ↦ X v γ) μ = shannonEntropyRVReal (X (0, ())) μ ∧
      0 < shannonEntropyRVReal (fun γ v ↦ X v γ) μ := by
  classical
  let ρ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let P : Matrix Bool Bool ℝ := fun x y ↦ if y = !x then 1 else 0
  have hρ : IsProbDist ρ := by
    rw [isProbDist_iff]
    refine ⟨fun b ↦ by cases b <;> norm_num [ρ], ?_⟩
    simp only [Fintype.sum_bool, ρ, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hP : IsStochasticMatrix P := by
    refine ⟨fun x y ↦ by cases x <;> cases y <;> norm_num [P], fun x ↦ ?_⟩
    cases x <;> simp [P]
  let D := dbnUnrolledDigraph 1 (⊥ : Digraph Unit) (⊥ : Digraph Unit) (⊤ : Digraph Unit)
  let μ := dbnPathMeasure 1 hρ hP
  let X : ∀ _ : Fin 2 × Unit, (Fin 2 → Bool) → Bool := fun v γ ↦ γ v.1
  have := isProbabilityMeasure_dbnPathMeasure 1 hρ hP
  have hbn : IsBayesianNetwork D X μ := isBayesianNetwork_dbnPathMeasure 1 hρ hP
  have hmem : ((0 : Fin 2), ()) ∈ parentFinset D (1, ()) := by
    rw [mem_parentFinset_iff, Digraph.mem_inNeighborSet_iff, dbnUnrolledDigraph_adj]
    right
    exact ⟨rfl, trivial⟩
  have hdet : ∀ j : Unit, ∃ f : (↥(parentFinset D (1, j)) → Bool) → Bool,
      ∀ᵐ γ ∂μ, X (1, j) γ = f (fun p ↦ X p.1 γ) := by
    intro j
    cases j
    refine ⟨fun g ↦ !(g ⟨((0 : Fin 2), ()), hmem⟩), ?_⟩
    rw [MeasureTheory.ae_iff]
    have hreal : μ.real {γ : Fin 2 → Bool | ¬ γ 1 = !(γ 0)} = 0 := by
      rw [dbnPathMeasure_real_set 1 hρ hP]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      split_ifs with hγ
      · have hP0 : P (γ 0) (γ 1) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hγ
        rw [dbnPathDist_def, Fin.prod_univ_one]
        change ρ (γ 0) * P (γ 0) (γ 1) = 0
        rw [hP0, mul_zero]
      · rfl
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top μ _)
  have hent_all := (bayesianNetwork_transition_entropy_eq hbn hdet).1
  rw [Fintype.sum_unique] at hent_all
  have hent : shannonEntropyRVReal (fun γ v ↦ X v γ) μ =
      shannonEntropyRVReal (X (0, ())) μ := hent_all
  have hmarg : ∀ b : Bool, (μ.map (X (0, ()))).real {b} = ρ b := fun b ↦ by
    rw [Measure.real, Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
      ← Measure.real, dbnPathMeasure_real_set 1 hρ hP]
    have htm := congrFun (timeMarginal_markovPathDist_zero 1 ρ hP) b
    simpa [timeMarginal_def, dbnPathDist] using htm
  have hpos0 : 0 < shannonEntropyRVReal (X (0, ())) μ := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
    simp only [hmarg, Real.negMulLog, ρ, ↓reduceIte, Bool.false_eq_true]
    have h1 : Real.log ((1 : ℝ) / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h2 : Real.log ((3 : ℝ) / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact ⟨ρ, P, hρ, hP, hbn, hdet, hent, hent ▸ hpos0⟩

end DBNTrajectories

end Papers.arxiv_2605_12536

end
