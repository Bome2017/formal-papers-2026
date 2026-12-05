module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.NormalForm
import Mathlib.Order.Extension.Well

/-!
# Confluence, Complete Tanner-Graph Invariants, and Decision Procedure

Formalization of confluence, complete
Tanner-graph invariants for flat DEM terms, and the
repeat-count-independent decision procedure from Section 4 of Mathys
Rennela, *Quasilinear Equivalence Checking for Detector Error Models* (`arXiv:2606.14677v1`).

## Main declarations

- **Confluence and local confluence**:
  - `Papers.arxiv_2606_14677.confluence`,
    `Papers.arxiv_2606_14677.local_confluence`.
- **Complete Tanner-graph invariants and decision procedure**:
  - `Papers.arxiv_2606_14677.flatTermTannerGraph`,
    `Papers.arxiv_2606_14677.flat_scopeEquiv_iff_tannerGraph_iso`,
    `Papers.arxiv_2606_14677.decideScopeEquiv`,
    `Papers.arxiv_2606_14677.decideScopeEquiv_eq_true_iff`,
    `Papers.arxiv_2606_14677.normalise_repeat_count_independent`,
    `Papers.arxiv_2606_14677.finsetLexOrder`,
    `Papers.arxiv_2606_14677.sumNatToLex`,
    `Papers.arxiv_2606_14677.decideScopeEquiv_exampleTermTwo`.

## Source correspondence

`arXiv:2606.14677v1` Section 4:

- `\label{lem:local-confluence}`: `local_confluence`.
- `\label{prop:confluence}`: `confluence`.
- `\label{thm:invariants}`: `flatTermTannerGraph`, `flat_scopeEquiv_iff_tannerGraph_iso`.
- `\label{cor:decision}`: `decideScopeEquiv`, `decideScopeEquiv_eq_true_iff`,
  `normalise_repeat_count_independent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14677

/-! ### 1. Confluence and Local Confluence of $\mathcal{R}$ -/

section Confluence

variable {D O : Type*}

/-- Confluence of $\mathcal{R}$: if $t \to^* t_1$ and $t \to^* t_2$
modulo structural congruence, then $t_1$ and $t_2$ reduce to a common normal form. -/
theorem confluence {t t₁ t₂ : DemTerm D O}
    (h₁ : ReducesModCong t t₁) (h₂ : ReducesModCong t t₂) :
    ∃ nf : DemTerm D O, ReducesModCong t₁ nf ∧ ReducesModCong t₂ nf := by
  classical
  let ord : LinearOrder (Finset (D ⊕ O)) :=
    @WellFounded.wellOrderExtension _ (fun _ _ ↦ False) ⟨fun _ ↦ ⟨_, fun _ h ↦ False.elim h⟩⟩
  have hsim : ScopeEquiv t₁ t₂ :=
    scopeEquiv_trans (scopeEquiv_symm (soundness_of_reducesModCong h₁))
      (soundness_of_reducesModCong h₂)
  have heq : normalise ord t₁ = normalise ord t₂ :=
    (normalise_eq_iff_scopeEquiv ord t₁ t₂).mpr hsim
  exact ⟨normalise ord t₁, reducesModCong_normalise ord t₁, heq ▸ reducesModCong_normalise ord t₂⟩

/-- Local confluence of $\mathcal{R}$: every diverging pair of
one-step reductions $t \to u$ and $t \to v$ is joinable at a common reduct. -/
theorem local_confluence {t u v : DemTerm D O} (hu : Step t u) (hv : Step t v) :
    ∃ w : DemTerm D O, ReducesModCong u w ∧ ReducesModCong v w :=
  confluence ⟨t, .refl t, Relation.ReflTransGen.single hu⟩
    ⟨t, .refl t, Relation.ReflTransGen.single hv⟩

end Confluence

/-! ### 2. Complete Tanner-Graph Invariants and Decision Procedure -/

section TannerInvariantsAndDecision

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

/-- Normal-form Tanner graph $G(\mathrm{nf}(t))$ associated to a flat DEM term $t$. -/
noncomputable def flatTermTannerGraph (ord : LinearOrder (Finset (D ⊕ O)))
    (t : DemTerm D O) : TannerGraph D O :=
  canonListTannerGraph (normaliseFlatInstrs ord t)

omit [DecidableEq D] [DecidableEq O] in
private lemma skeleton_eq_topRepeats_map_local (t : DemTerm D O) :
    t.skeleton = t.topRepeats.map fun nb ↦ SkeletonNode.node nb.1 nb.2.skeleton := by
  induction t with
  | empty => rfl
  | error _ _ => rfl
  | seq t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» _ _ _ => rfl

private lemma evalCanonList_normaliseFlatInstrs_of_isFlat (ord : LinearOrder (Finset (D ⊕ O)))
    {t : DemTerm D O} (ht : t.IsFlat) :
    normalise ord t = evalCanonList (normaliseFlatInstrs ord t) := by
  have hsk : t.skeleton = [] := (isFlat_iff_skeleton_eq_nil t).mp ht
  have hrep_nil : t.topRepeats = [] := by
    apply List.eq_nil_of_length_eq_zero
    have := congrArg List.length (skeleton_eq_topRepeats_map_local t)
    rw [hsk, List.length_nil, List.length_map] at this
    exact this.symm
  rw [normalise_unfold]
  rw [hrep_nil, List.map_nil]
  cases normaliseFlatInstrs ord t <;> rfl

private lemma normaliseFlatInstrs_eq_of_evalCanonList_eq (ord : LinearOrder (Finset (D ⊕ O)))
    {t₁ t₂ : DemTerm D O}
    (heq : evalCanonList (normaliseFlatInstrs ord t₁) =
      evalCanonList (normaliseFlatInstrs ord t₂)) :
    normaliseFlatInstrs ord t₁ = normaliseFlatInstrs ord t₂ := by
  have hdist : scopeDist (evalCanonList (normaliseFlatInstrs ord t₁)) =
      scopeDist (evalCanonList (normaliseFlatInstrs ord t₂)) := congrArg scopeDist heq
  have hperm := canonList_perm_of_scopeDist_eq (normaliseFlatInstrs_isCanonicalList ord t₁)
    (normaliseFlatInstrs_isCanonicalList ord t₂) hdist
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₂ (@lt_asymm _ ord.toPreorder _ _ h₁))
    (normaliseFlatInstrs_pairwise_lt ord t₁) (normaliseFlatInstrs_pairwise_lt ord t₂)

/-- Complete set of invariants: two flat DEM terms
$t_1, t_2 \in \mathbf{DEM}_0$ are scope-locally equivalent if and only if their normal-form Tanner
graphs $G(\mathrm{nf}(t_1))$ and $G(\mathrm{nf}(t_2))$ are isomorphic via a target-preserving
bipartite graph isomorphism. -/
theorem flat_scopeEquiv_iff_tannerGraph_iso (ord : LinearOrder (Finset (D ⊕ O)))
    {t₁ t₂ : DemTerm D O} (ht₁ : t₁.IsFlat) (ht₂ : t₂.IsFlat) :
    ScopeEquiv t₁ t₂ ↔
      Nonempty ((flatTermTannerGraph ord t₁).TargetPreservingIso (flatTermTannerGraph ord t₂)) := by
  rw [← normalise_eq_iff_scopeEquiv ord, evalCanonList_normaliseFlatInstrs_of_isFlat ord ht₁,
    evalCanonList_normaliseFlatInstrs_of_isFlat ord ht₂]
  constructor
  · intro heq
    have hlist_eq := normaliseFlatInstrs_eq_of_evalCanonList_eq ord heq
    simp only [flatTermTannerGraph, hlist_eq]
    exact ⟨TannerGraph.TargetPreservingIso.refl _⟩
  · intro hiso
    have hdist : scopeDist (evalCanonList (normaliseFlatInstrs ord t₁)) =
        scopeDist (evalCanonList (normaliseFlatInstrs ord t₂)) :=
      (canonList_scopeDist_eq_iff_tannerGraph_iso (normaliseFlatInstrs_isCanonicalList ord t₁)
        (normaliseFlatInstrs_isCanonicalList ord t₂)).mpr hiso
    have hperm := canonList_perm_of_scopeDist_eq (normaliseFlatInstrs_isCanonicalList ord t₁)
      (normaliseFlatInstrs_isCanonicalList ord t₂) hdist
    have hlist_eq : normaliseFlatInstrs ord t₁ = normaliseFlatInstrs ord t₂ :=
      hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₂ (@lt_asymm _ ord.toPreorder _ _ h₁))
        (normaliseFlatInstrs_pairwise_lt ord t₁) (normaliseFlatInstrs_pairwise_lt ord t₂)
    rw [hlist_eq]

/-- Deterministic decision procedure: decides scope-local equivalence
$t_1 \sim t_2$ by comparing normal forms `normalise ord t₁` and `normalise ord t₂`. -/
noncomputable def decideScopeEquiv (ord : LinearOrder (Finset (D ⊕ O)))
    (t₁ t₂ : DemTerm D O) : Bool := by
  classical
  exact decide (normalise ord t₁ = normalise ord t₂)

/-- Correctness of `decideScopeEquiv`: `decideScopeEquiv ord t₁ t₂ = true` if and only if
$t_1 \sim t_2$. -/
theorem decideScopeEquiv_eq_true_iff (ord : LinearOrder (Finset (D ⊕ O)))
    (t₁ t₂ : DemTerm D O) :
    decideScopeEquiv ord t₁ t₂ = true ↔ ScopeEquiv t₁ t₂ := by
  classical
  simp only [decideScopeEquiv, decide_eq_true_eq, normalise_eq_iff_scopeEquiv]

/-- Independence of repeat-block normalisation from repetition counts: `normalise ord` processes
the body of `REPEAT N {body}` once regardless of the magnitude of `N : ℕ+`. -/
theorem normalise_repeat_count_independent (ord : LinearOrder (Finset (D ⊕ O)))
    (n : ℕ+) (body : DemTerm D O) :
    normalise ord (DemTerm.repeat n body) = DemTerm.repeat n (normalise ord body) := by
  rw [normalise_unfold]
  simp only [normaliseFlatInstrs_repeat, DemTerm.topRepeats_repeat, List.map_cons, List.map_nil,
    evalRepeatList_singleton]

/-- Explicit lexicographic `LinearOrder` on `Finset α` induced by `Finset.sort (· ≤ ·)` when `α`
carries a `LinearOrder`. -/
@[instance_reducible]
def finsetLexOrder {α : Type*} [LinearOrder α] : LinearOrder (Finset α) :=
  LinearOrder.lift' (fun s : Finset α ↦ s.sort (· ≤ ·)) fun s₁ s₂ h ↦ by
    dsimp only at h
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), h, Finset.mem_sort]

/-- Canonical embedding of `ℕ ⊕ ℕ` into lexicographic pairs `ℕ ×ₗ ℕ`. -/
def sumNatToLex : ℕ ⊕ ℕ → ℕ ×ₗ ℕ
  | .inl d => toLex (0, d)
  | .inr o => toLex (1, o)

/-- Injectivity of `sumNatToLex`. -/
lemma sumNatToLex_injective : Function.Injective sumNatToLex := by
  rintro (d₁ | o₁) (d₂ | o₂) h <;> simp [sumNatToLex] at h <;> simp [h]

/-- Worked Section 3 verification: `decideScopeEquiv` certifies `exampleTermTwoA ~ exampleTermTwoB`
and refutes inequivalent terms. -/
theorem decideScopeEquiv_exampleTermTwo :
    let ord : LinearOrder (Finset (ℕ ⊕ ℕ)) :=
      @finsetLexOrder (ℕ ⊕ ℕ) (LinearOrder.lift' sumNatToLex sumNatToLex_injective)
    decideScopeEquiv ord exampleTermTwoA exampleTermTwoB = true ∧
      decideScopeEquiv ord exampleTermTwoA .empty = false := by
  let ord : LinearOrder (Finset (ℕ ⊕ ℕ)) :=
    @finsetLexOrder (ℕ ⊕ ℕ) (LinearOrder.lift' sumNatToLex sumNatToLex_injective)
  refine ⟨?_, ?_⟩
  · rw [decideScopeEquiv_eq_true_iff ord]
    exact exampleTermTwo_equiv
  · rw [Bool.eq_false_iff, ne_eq, decideScopeEquiv_eq_true_iff ord]
    intro hsim
    have hsk := (scopeEquiv_iff.mp hsim).1
    rw [skeleton_exampleTermTwoA, DemTerm.skeleton_empty] at hsk
    cases hsk

end TannerInvariantsAndDecision

end Papers.arxiv_2606_14677

end
