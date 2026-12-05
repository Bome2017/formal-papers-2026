module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2605_09732.DPCore
public import Papers.arxiv_2605_09732.WidthEquivalence

/-!
# Symmetry Breaking, Premise Pruning, and Bounded-Width ATP Meta-Theorems

This file formalizes label-permutation symmetry breaking on instructive tree decompositions,
relabel-equivariance of DP-cores, reachable global state spaces with and without state
canonization, subterm vertex-count monotonicity, premise pruning, and soundness and refutational
completeness of width-based automated theorem proving over bounded treewidth and pathwidth from
`arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».permTerm`, `Papers.«arxiv-2605.09732».itdGraphPermIso`,
  `Papers.«arxiv-2605.09732».IsRelabelEquivariant`: label-permutation action on instruction trees,
  induced graph isomorphism $G(\sigma \cdot \tau) \simeq_g G(\tau)$, and relabel-equivariance of
  DP-cores.
* `Papers.«arxiv-2605.09732».evalWitnesses_permTerm`,
  `Papers.«arxiv-2605.09732».accepts_permTerm_iff`, `Papers.«arxiv-2605.09732».evalInv_permTerm`,
  `Papers.«arxiv-2605.09732».PropFormula.holds_permTerm_iff`: symmetry-breaking invariance of
  DP-core evaluation and property formulas under label permutations.
* `Papers.«arxiv-2605.09732».GlobalDPState`, `Papers.«arxiv-2605.09732».ReachableDPState`,
  `Papers.«arxiv-2605.09732».ReachableCanonDPState`,
  `Papers.«arxiv-2605.09732».atp_treewidth_iff_forall_isValidITD`,
  `Papers.«arxiv-2605.09732».atp_pathwidth_iff_forall_isValidIPD`,
  `Papers.«arxiv-2605.09732».atp_canon_state_space_iff`: soundness and refutational completeness of
  bounded-width ATP over ITD/IPD terms, global state spaces, and canonized symmetry-broken state
  spaces.
* `Papers.«arxiv-2605.09732».IsSubterm`, `Papers.«arxiv-2605.09732».card_itdVert_le_of_isSubterm`,
  `Papers.«arxiv-2605.09732».IsDownwardClosedOnITD`,
  `Papers.«arxiv-2605.09732».premise_pruning_iff`,
  `Papers.«arxiv-2605.09732».exists_counterexample_premise_pruning_iff`: subterm monotonicity of
  vertex count and soundness and refutational completeness of premise-pruned ATP.

## Source correspondence

* Section 1.1, Section 3.4, Section 6: `atp_treewidth_iff_forall_isValidITD`,
  `atp_treewidth_counterexample_iff`, `atp_pathwidth_iff_forall_isValidIPD`,
  `atp_pathwidth_counterexample_iff`, `GlobalDPState`, `ReachableDPState`,
  `ReachableCanonDPState`, `atp_canon_state_space_iff`.
* Section 3.4.1, Section 4.1, Section 6: `permTerm`, `activeBag_permTerm`,
  `isValidITD_permTerm_iff`, `itdGraphPermIso`, `labelMap_permTerm_apply`,
  `IsRelabelEquivariant`, `evalWitnesses_permTerm`, `finalWitnesses_permTerm`,
  `accepts_permTerm_iff`, `evalInv_permTerm`, `PropFormula.holds_permTerm_iff`.
* Section 3.4.2 (`\label{subsection:PremiseSearch}`), Appendix B.1–B.2
  (`\label{appendix:unbounded_atp}`): `IsSubterm`, `card_itdVert_le_of_isSubterm`,
  `IsDownwardClosedOnITD`, `isDownwardClosedOnITD_card_itdVert_le`,
  `premise_pruning_vacuous_of_not_subterm`, `premise_pruning_iff`,
  `exists_counterexample_premise_pruning_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09732

/-! ### 1. Label-Permutation Symmetry Breaking on ITDs and DP-Cores -/

/-- Action of a label permutation $\sigma \in S_{k+1}$ on an instruction tree $\tau$, applying
$\sigma$ to every instruction's label arguments. -/
def permTerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : ITDTerm k → ITDTerm k
  | .leaf => .leaf
  | .introVertex u t => .introVertex (σ u) (permTerm σ t)
  | .forgetVertex u t => .forgetVertex (σ u) (permTerm σ t)
  | .introEdge u v t => .introEdge (σ u) (σ v) (permTerm σ t)
  | .join t₁ t₂ => .join (permTerm σ t₁) (permTerm σ t₂)

@[simp, grind =] theorem permTerm_leaf {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    permTerm σ (.leaf : ITDTerm k) = .leaf := rfl
@[simp, grind =] theorem permTerm_introVertex {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u : Fin (k + 1)) (t : ITDTerm k) :
    permTerm σ (.introVertex u t) = .introVertex (σ u) (permTerm σ t) := rfl
@[simp, grind =] theorem permTerm_forgetVertex {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u : Fin (k + 1)) (t : ITDTerm k) :
    permTerm σ (.forgetVertex u t) = .forgetVertex (σ u) (permTerm σ t) := rfl
@[simp, grind =] theorem permTerm_introEdge {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u v : Fin (k + 1)) (t : ITDTerm k) :
    permTerm σ (.introEdge u v t) = .introEdge (σ u) (σ v) (permTerm σ t) := rfl
@[simp, grind =] theorem permTerm_join {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (t₁ t₂ : ITDTerm k) :
    permTerm σ (.join t₁ t₂) = .join (permTerm σ t₁) (permTerm σ t₂) := rfl
@[simp, grind =] theorem permTerm_refl {k : ℕ} (τ : ITDTerm k) :
    permTerm (1 : Equiv.Perm (Fin (k + 1))) τ = τ := by
  induction τ <;> simp_all
@[simp, grind =] theorem permTerm_mul {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    permTerm (σ₁ * σ₂) τ = permTerm σ₁ (permTerm σ₂ τ) := by
  induction τ <;> simp_all
@[simp, grind =] theorem numNodes_permTerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    numNodes (permTerm σ τ) = numNodes τ := by
  induction τ <;> simp_all

/-- Permuting the labels of an instruction tree $\tau$ by $\sigma$ maps its active-label bag
$B(\tau)$ to $\sigma(B(\tau))$. -/
@[simp, grind =]
theorem activeBag_permTerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    activeBag (permTerm σ τ) = (activeBag τ).map σ.toEmbedding := by
  induction τ with
  | leaf => simp
  | introVertex u t ih => simp [ih, Finset.map_insert]
  | forgetVertex u t ih =>
      ext w
      simp only [permTerm_forgetVertex, activeBag_forgetVertex, ih, Finset.mem_erase,
        Finset.mem_map_equiv, ne_eq]
      exact ⟨fun ⟨hne, hm⟩ => ⟨fun h => hne (by rw [← h, σ.apply_symm_apply]), hm⟩,
        fun ⟨hne, hm⟩ => ⟨fun h => hne (by rw [h, σ.symm_apply_apply]), hm⟩⟩
  | introEdge u v t ih => simpa using ih
  | join t₁ t₂ ih₁ _ => simpa using ih₁

@[grind =]
theorem mem_activeBag_permTerm_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (τ : ITDTerm k) (u : Fin (k + 1)) :
    u ∈ activeBag (permTerm σ τ) ↔ σ.symm u ∈ activeBag τ := by
  rw [activeBag_permTerm, Finset.mem_map_equiv]

/-- Label permutation preserves ITD validity. -/
@[simp, grind =]
theorem isValidITD_permTerm_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    IsValidITD (permTerm σ τ) ↔ IsValidITD τ := by
  induction τ with
  | leaf => simp
  | introVertex u t ih => simp [ih]
  | forgetVertex u t ih => simp [ih]
  | introEdge u v t ih => simp [ih, σ.injective.ne_iff]
  | join t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂, Finset.map_inj]

/-- Label permutation preserves join-freeness. -/
@[simp, grind =]
theorem isJoinFree_permTerm_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    IsJoinFree (permTerm σ τ) ↔ IsJoinFree τ := by
  induction τ <;> simp_all

/-- Label permutation preserves IPD validity. -/
@[simp, grind =]
theorem isValidIPD_permTerm_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    IsValidIPD (permTerm σ τ) ↔ IsValidIPD τ := by
  simp [isValidIPD_iff]

/-- Bundled graph isomorphism $G(\sigma \cdot \tau) \simeq_g G(\tau)$ and active-label equivariance
witness for inductive bottom-up construction. -/
structure PermGraphIso {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) where
  /-- Graph isomorphism between the permuted ITD graph and the original ITD graph. -/
  iso : itdGraph (permTerm σ τ) ≃g itdGraph τ
  /-- Compatibility of `labelMap` with the label permutation `σ` and vertex isomorphism `iso`. -/
  labelMap_eq : ∀ u : Fin (k + 1),
    labelMap (permTerm σ τ) (σ u) = (labelMap τ u).map iso.symm

private theorem findJoinRight_permTerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {t₁ t₂ : ITDTerm k}
    (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂)
    (z : ITDVert (permTerm σ t₁)) :
    findJoinRight (labelMap (permTerm σ t₁)) (labelMap (permTerm σ t₂)) z =
      (findJoinRight (labelMap t₁) (labelMap t₂) (B₁.iso z)).map B₂.iso.symm := by
  cases h : findJoinRight (labelMap t₁) (labelMap t₂) (B₁.iso z) with
  | none =>
      simp only [Option.map_none]
      rw [findJoinRight_eq_none_iff] at h ⊢
      intro v hv
      have h1 := B₁.labelMap_eq (σ.symm v)
      rw [σ.apply_symm_apply, hv] at h1
      have h1' : labelMap t₁ (σ.symm v) = some (B₁.iso z) := by
        cases hlu : labelMap t₁ (σ.symm v) with
        | none => rw [hlu, Option.map_none] at h1; cases h1
        | some x =>
            rw [hlu, Option.map_some, Option.some.injEq] at h1
            have hx : B₁.iso.symm x = z := h1.symm
            exact congrArg some (B₁.iso.eq_symm_apply.mp hx.symm).symm
      have h2' := B₂.labelMap_eq (σ.symm v)
      rw [σ.apply_symm_apply, h (σ.symm v) h1', Option.map_none] at h2'
      exact h2'
  | some y =>
      simp only [Option.map_some]
      rw [findJoinRight_labelMap_eq_some_iff] at h ⊢
      rcases h with ⟨u, hu₁, hu₂⟩
      refine ⟨σ u, ?_, ?_⟩
      · rw [B₁.labelMap_eq u, hu₁, Option.map_some, RelIso.symm_apply_apply]
      · rw [B₂.labelMap_eq u, hu₂, Option.map_some]

/-- Vertex bijection for `permTerm σ (.join t₁ t₂)` induced by `PermGraphIso` on `t₁` and
`t₂`. -/
def permJoinVertEquiv {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {t₁ t₂ : ITDTerm k} (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂) :
    ITDVert (permTerm σ (.join t₁ t₂)) ≃ ITDVert (.join t₁ t₂) :=
  Equiv.sumCongr
    { toFun := fun z =>
        ⟨B₁.iso z.1, by
          have h := findJoinRight_permTerm σ B₁ B₂ z.1
          have hz : findJoinRight (labelMap (permTerm σ t₁))
              (labelMap (permTerm σ t₂)) z.1 = none := z.2
          rw [hz, eq_comm, Option.map_eq_none_iff] at h
          exact h⟩
      invFun := fun x =>
        ⟨B₁.iso.symm x.1, by
          have h := findJoinRight_permTerm σ B₁ B₂ (B₁.iso.symm x.1)
          have hx : findJoinRight (labelMap t₁) (labelMap t₂) x.1 = none := x.2
          rw [RelIso.apply_symm_apply, hx, Option.map_none] at h
          exact h⟩
      left_inv := fun z => Subtype.ext (B₁.iso.symm_apply_apply z.1)
      right_inv := fun x => Subtype.ext (B₁.iso.apply_symm_apply x.1) }
    B₂.iso.toEquiv

private theorem permJoinVertEquiv_inlJoin {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {t₁ t₂ : ITDTerm k} (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂)
    (z : ITDVert (permTerm σ t₁)) :
    permJoinVertEquiv σ B₁ B₂ (inlJoin (permTerm σ t₁) (permTerm σ t₂) z) =
      inlJoin t₁ t₂ (B₁.iso z) := by
  have hfind := findJoinRight_permTerm σ B₁ B₂ z
  cases h : findJoinRight (labelMap (permTerm σ t₁)) (labelMap (permTerm σ t₂)) z with
  | none =>
      have hfind' : findJoinRight (labelMap t₁) (labelMap t₂) (B₁.iso z) = none := by
        rw [h, eq_comm, Option.map_eq_none_iff] at hfind; exact hfind
      rw [(inlJoin_eq_inl_iff _ _ z ⟨z, h⟩).mpr rfl,
        (inlJoin_eq_inl_iff _ _ (B₁.iso z) ⟨B₁.iso z, hfind'⟩).mpr rfl]
      rfl
  | some y =>
      rw [h, eq_comm, Option.map_eq_some_iff] at hfind
      rcases hfind with ⟨y', hy', rfl⟩
      rw [(inlJoin_eq_inr_iff_findJoinRight _ _ z (B₂.iso.symm y')).mpr h,
        (inlJoin_eq_inr_iff_findJoinRight _ _ (B₁.iso z) y').mpr hy']
      change Sum.inr (B₂.iso (B₂.iso.symm y')) = Sum.inr y'
      exact congrArg Sum.inr (B₂.iso.apply_symm_apply y')

private theorem permJoinVertEquiv_inrJoin {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {t₁ t₂ : ITDTerm k} (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂)
    (y : ITDVert (permTerm σ t₂)) :
    permJoinVertEquiv σ B₁ B₂ (inrJoin (permTerm σ t₁) (permTerm σ t₂) y) =
      inrJoin t₁ t₂ (B₂.iso y) := by
  change Equiv.sumCongr _ B₂.iso.toEquiv (Sum.inr y) = Sum.inr (B₂.iso y)
  rfl

private theorem permJoinVertEquiv_symm_inlJoin {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {t₁ t₂ : ITDTerm k} (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂)
    (x : ITDVert t₁) :
    (permJoinVertEquiv σ B₁ B₂).symm (inlJoin t₁ t₂ x) =
      inlJoin (permTerm σ t₁) (permTerm σ t₂) (B₁.iso.symm x) := by
  apply (permJoinVertEquiv σ B₁ B₂).injective
  rw [Equiv.apply_symm_apply, permJoinVertEquiv_inlJoin, RelIso.apply_symm_apply]

/-- Graph isomorphism for the `introVertex` step under label permutation `σ`. -/
def permIntroVertexIso {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u : Fin (k + 1)) (t : ITDTerm k) (B : PermGraphIso σ t) :
    itdGraph (.introVertex (σ u) (permTerm σ t)) ≃g itdGraph (.introVertex u t) where
  toEquiv := B.iso.toEquiv.optionCongr
  map_rel_iff' := by
    intro a b
    refine (itdGraph_introVertex_adj u t (B.iso.toEquiv.optionCongr a)
      (B.iso.toEquiv.optionCongr b)).trans
      (Iff.trans ?_ (itdGraph_introVertex_adj (σ u) (permTerm σ t) a b).symm)
    cases a with
    | none =>
        exact ⟨fun ⟨_, _, hx, _, _⟩ => (by cases hx), fun ⟨_, _, hx, _, _⟩ => (by cases hx)⟩
    | some x =>
        cases b with
        | none =>
            exact ⟨fun ⟨_, _, _, hy, _⟩ => (by cases hy), fun ⟨_, _, _, hy, _⟩ => (by cases hy)⟩
        | some y =>
            exact ⟨fun ⟨_, _, hx, hy, h⟩ => by
                cases hx; cases hy; exact ⟨x, y, rfl, rfl, B.iso.map_rel_iff.mp h⟩,
              fun ⟨_, _, hx, hy, h⟩ => by
                cases hx; cases hy; exact ⟨B.iso x, B.iso y, rfl, rfl, B.iso.map_rel_iff.mpr h⟩⟩

/-- Graph isomorphism for the `introEdge` step under label permutation `σ`. -/
def permIntroEdgeIso {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u v : Fin (k + 1)) (t : ITDTerm k) (B : PermGraphIso σ t) :
    itdGraph (.introEdge (σ u) (σ v) (permTerm σ t)) ≃g itdGraph (.introEdge u v t) where
  toEquiv := B.iso.toEquiv
  map_rel_iff' := by
    intro a b
    refine (itdGraph_introEdge_adj u v t (B.iso a) (B.iso b)).trans
      (Iff.trans (or_congr B.iso.map_rel_iff ⟨?_, ?_⟩)
        (itdGraph_introEdge_adj (σ u) (σ v) (permTerm σ t) a b).symm)
    · rintro ⟨x, y, hx, hy, hne, hxy⟩
      refine ⟨B.iso.symm x, B.iso.symm y, by rw [B.labelMap_eq u, hx]; rfl,
        by rw [B.labelMap_eq v, hy]; rfl, B.iso.symm.injective.ne hne, ?_⟩
      rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨ha ▸ (B.iso.symm_apply_apply a).symm, hb ▸ (B.iso.symm_apply_apply b).symm⟩
      · exact Or.inr ⟨ha ▸ (B.iso.symm_apply_apply a).symm, hb ▸ (B.iso.symm_apply_apply b).symm⟩
    · rintro ⟨x, y, hx, hy, hne, hxy⟩
      have hlu : labelMap t u = some (B.iso x) := by
        rcases Option.map_eq_some_iff.mp ((B.labelMap_eq u).symm.trans hx) with ⟨x', hx', hxx'⟩
        rwa [(B.iso.eq_symm_apply.mp hxx'.symm).symm] at hx'
      have hlv : labelMap t v = some (B.iso y) := by
        rcases Option.map_eq_some_iff.mp ((B.labelMap_eq v).symm.trans hy) with ⟨y', hy', hyy'⟩
        rwa [(B.iso.eq_symm_apply.mp hyy'.symm).symm] at hy'
      refine ⟨B.iso x, B.iso y, hlu, hlv, B.iso.injective.ne hne, ?_⟩
      rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨congrArg B.iso ha, congrArg B.iso hb⟩
      · exact Or.inr ⟨congrArg B.iso ha, congrArg B.iso hb⟩

/-- Graph isomorphism for the `join` step under label permutation `σ`. -/
def permJoinIso {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (t₁ t₂ : ITDTerm k) (B₁ : PermGraphIso σ t₁) (B₂ : PermGraphIso σ t₂) :
    itdGraph (permTerm σ (.join t₁ t₂)) ≃g itdGraph (.join t₁ t₂) where
  toEquiv := permJoinVertEquiv σ B₁ B₂
  map_rel_iff' := by
    intro a b
    let e := permJoinVertEquiv σ B₁ B₂
    change (itdGraph (.join t₁ t₂)).Adj (e a) (e b) ↔
      (itdGraph (.join (permTerm σ t₁) (permTerm σ t₂))).Adj a b
    rw [itdGraph_join_adj t₁ t₂ (e a) (e b), itdGraph_join_adj (permTerm σ t₁) (permTerm σ t₂) a b]
    congr! 1
    · constructor
      · rintro ⟨x₁, y₁, hx₁, hy₁, h₁⟩
        refine ⟨B₁.iso.symm x₁, B₁.iso.symm y₁, ?_, ?_,
          (B₁.iso.map_rel_iff).mp (by simpa using h₁)⟩
        · apply e.injective; rw [permJoinVertEquiv_inlJoin, RelIso.apply_symm_apply, hx₁]
        · apply e.injective; rw [permJoinVertEquiv_inlJoin, RelIso.apply_symm_apply, hy₁]
      · rintro ⟨x₁, y₁, rfl, rfl, h₁⟩
        exact ⟨B₁.iso x₁, B₁.iso y₁, (permJoinVertEquiv_inlJoin σ B₁ B₂ x₁).symm,
          (permJoinVertEquiv_inlJoin σ B₁ B₂ y₁).symm, (B₁.iso.map_rel_iff).mpr h₁⟩
    · constructor
      · rintro ⟨x₂, y₂, hx₂, hy₂, h₂⟩
        refine ⟨B₂.iso.symm x₂, B₂.iso.symm y₂, ?_, ?_,
          (B₂.iso.map_rel_iff).mp (by simpa using h₂)⟩
        · apply e.injective; rw [permJoinVertEquiv_inrJoin, RelIso.apply_symm_apply, hx₂]
        · apply e.injective; rw [permJoinVertEquiv_inrJoin, RelIso.apply_symm_apply, hy₂]
      · rintro ⟨x₂, y₂, rfl, rfl, h₂⟩
        exact ⟨B₂.iso x₂, B₂.iso y₂, (permJoinVertEquiv_inrJoin σ B₁ B₂ x₂).symm,
          (permJoinVertEquiv_inrJoin σ B₁ B₂ y₂).symm, (B₂.iso.map_rel_iff).mpr h₂⟩

/-- Label-map equivariance helper for `permIntroVertexIso`. -/
theorem permIntroVertex_labelMap_eq {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u : Fin (k + 1)) (t : ITDTerm k) (B : PermGraphIso σ t) (w : Fin (k + 1)) :
    labelMap (.introVertex (σ u) (permTerm σ t)) (σ w) =
      (labelMap (.introVertex u t) w).map (permIntroVertexIso σ u t B).symm := by
  rw [labelMap_introVertex, labelMap_introVertex]
  by_cases h : w = u
  · subst h; simp only [↓reduceIte]; rfl
  · have hσ : σ w ≠ σ u := σ.injective.ne h
    simp only [h, hσ, ↓reduceIte, B.labelMap_eq w, Option.map_map]
    cases labelMap t w <;> rfl

/-- Label-map equivariance helper for `forgetVertex` under label permutation. -/
theorem permForgetVertex_labelMap_eq {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (u : Fin (k + 1)) (t : ITDTerm k) (B : PermGraphIso σ t) (w : Fin (k + 1)) :
    labelMap (.forgetVertex (σ u) (permTerm σ t)) (σ w) =
      (labelMap (.forgetVertex u t) w).map B.iso.symm := by
  rw [labelMap_forgetVertex, labelMap_forgetVertex]
  by_cases h : w = u
  · subst h; simp only [↓reduceIte, Option.map_none]; rfl
  · have hσ : σ w ≠ σ u := σ.injective.ne h
    simp only [h, hσ, ↓reduceIte, B.labelMap_eq w]; rfl

/-- Recursive bottom-up construction of `PermGraphIso σ τ` for every instruction tree `τ`. -/
def permGraphBundle {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (τ : ITDTerm k) → PermGraphIso σ τ
  | .leaf =>
    { iso := SimpleGraph.Iso.refl
      labelMap_eq := fun _ => rfl }
  | .introVertex u t =>
    let B := permGraphBundle σ t
    { iso := permIntroVertexIso σ u t B
      labelMap_eq := permIntroVertex_labelMap_eq σ u t B }
  | .forgetVertex u t =>
    let B := permGraphBundle σ t
    { iso := B.iso
      labelMap_eq := permForgetVertex_labelMap_eq σ u t B }
  | .introEdge u v t =>
    let B := permGraphBundle σ t
    { iso := permIntroEdgeIso σ u v t B
      labelMap_eq := fun w => B.labelMap_eq w }
  | .join t₁ t₂ =>
    let B₁ := permGraphBundle σ t₁
    let B₂ := permGraphBundle σ t₂
    { iso := permJoinIso σ t₁ t₂ B₁ B₂
      labelMap_eq := by
        intro w
        change labelMap (.join (permTerm σ t₁) (permTerm σ t₂)) (σ w) =
          (labelMap (.join t₁ t₂) w).map (permJoinVertEquiv σ B₁ B₂).symm
        rw [labelMap_join_inl, labelMap_join_inl, B₁.labelMap_eq w,
          Option.map_map, Option.map_map]
        congr 1
        funext x
        exact (permJoinVertEquiv_symm_inlJoin σ B₁ B₂ x).symm }

/-- Explicit graph isomorphism $G(\sigma \cdot \tau) \simeq_g G(\tau)$ demonstrating that
permuting the label pool `Fin (k + 1)` by $\sigma \in S_{k+1}$ constructs an isomorphic simple
graph. -/
def itdGraphPermIso {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    itdGraph (permTerm σ τ) ≃g itdGraph τ :=
  (permGraphBundle σ τ).iso

/-- Under `itdGraphPermIso σ τ`, the active-label assignment of `permTerm σ τ` at label `σ u`
corresponds to the active-label assignment of `τ` at label `u`. -/
@[simp, grind =]
theorem labelMap_permTerm_apply {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (τ : ITDTerm k) (u : Fin (k + 1)) :
    labelMap (permTerm σ τ) (σ u) = (labelMap τ u).map (itdGraphPermIso σ τ).symm :=
  (permGraphBundle σ τ).labelMap_eq u

/-- Relabeling equivariance of a DP-core `C` with respect to a label-permutation action
`relabel : Equiv.Perm (Fin (k + 1)) → W → W` on local witnesses. -/
structure IsRelabelEquivariant {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) (relabel : Equiv.Perm (Fin (k + 1)) → W → W) : Prop where
  /-- Leaf initialization is invariant under witness relabeling. -/
  initializeLeaf_relabel :
    ∀ σ : Equiv.Perm (Fin (k + 1)), C.initializeLeaf.image (relabel σ) = C.initializeLeaf
  /-- `introV` commutes with label permutation and witness relabeling. -/
  introV_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1)) (B : Finset (Fin (k + 1))) (w : W),
      C.introV (σ u) (B.map σ.toEmbedding) (relabel σ w) =
        (C.introV u B w).image (relabel σ)
  /-- `forgetV` commutes with label permutation and witness relabeling. -/
  forgetV_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1)) (B : Finset (Fin (k + 1))) (w : W),
      C.forgetV (σ u) (B.map σ.toEmbedding) (relabel σ w) =
        (C.forgetV u B w).image (relabel σ)
  /-- `introE` commutes with label permutation and witness relabeling. -/
  introE_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (u v : Fin (k + 1)) (B : Finset (Fin (k + 1))) (w : W),
      C.introE (σ u) (σ v) (B.map σ.toEmbedding) (relabel σ w) =
        (C.introE u v B w).image (relabel σ)
  /-- `join` commutes with label permutation and witness relabeling. -/
  join_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (B : Finset (Fin (k + 1))) (w₁ w₂ : W),
      C.join (B.map σ.toEmbedding) (relabel σ w₁) (relabel σ w₂) =
        (C.join B w₁ w₂).image (relabel σ)
  /-- Witness-set pruning `clean` commutes with witness relabeling. -/
  clean_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (S : Finset W),
      C.clean (S.image (relabel σ)) = (C.clean S).image (relabel σ)
  /-- Root final-witness verification is invariant under label permutation and witness
  relabeling. -/
  isFinalWitness_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (B : Finset (Fin (k + 1))) (w : W),
      C.isFinalWitness (B.map σ.toEmbedding) (relabel σ w) = C.isFinalWitness B w
  /-- Root numerical invariant extraction is invariant under label permutation and witness
  relabeling. -/
  inv_relabel :
    ∀ (σ : Equiv.Perm (Fin (k + 1))) (B : Finset (Fin (k + 1))) (w : W),
      C.inv (B.map σ.toEmbedding) (relabel σ w) = C.inv B w

private theorem biUnion_image_eq_image_biUnion {W : Type*} [DecidableEq W]
    (S : Finset W) (f : W → W) (g h : W → Finset W)
    (hfg : ∀ w ∈ S, g (f w) = (h w).image f) :
    (S.image f).biUnion g = (S.biUnion h).image f := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
    rw [hfg a ha, Finset.mem_image] at hb
    rcases hb with ⟨a', ha', rfl⟩
    exact ⟨a', ⟨a, ha, ha'⟩, rfl⟩
  · rintro ⟨a', ⟨a, ha, ha'⟩, rfl⟩
    refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
    rw [hfg a ha]
    exact Finset.mem_image_of_mem f ha'

/-- For any relabel-equivariant DP-core `C`, bottom-up witness evaluation on `permTerm σ τ` equals
the image of `evalWitnesses C τ` under `relabel σ`. -/
theorem evalWitnesses_permTerm {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} {relabel : Equiv.Perm (Fin (k + 1)) → W → W}
    (hC : IsRelabelEquivariant C relabel) (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    evalWitnesses C (permTerm σ τ) = (evalWitnesses C τ).image (relabel σ) := by
  induction τ with
  | leaf =>
      rw [permTerm_leaf, evalWitnesses_leaf, ← hC.clean_relabel σ, hC.initializeLeaf_relabel σ]
  | introVertex u t ih =>
      rw [permTerm_introVertex, evalWitnesses_introVertex, evalWitnesses_introVertex, ih,
        activeBag_permTerm,
        biUnion_image_eq_image_biUnion _ _ _ _ (fun w _ => hC.introV_relabel σ u _ w),
        hC.clean_relabel]
  | forgetVertex u t ih =>
      rw [permTerm_forgetVertex, evalWitnesses_forgetVertex, evalWitnesses_forgetVertex, ih,
        activeBag_permTerm,
        biUnion_image_eq_image_biUnion _ _ _ _ (fun w _ => hC.forgetV_relabel σ u _ w),
        hC.clean_relabel]
  | introEdge u v t ih =>
      rw [permTerm_introEdge, evalWitnesses_introEdge, evalWitnesses_introEdge, ih,
        activeBag_permTerm,
        biUnion_image_eq_image_biUnion _ _ _ _ (fun w _ => hC.introE_relabel σ u v _ w),
        hC.clean_relabel]
  | join t₁ t₂ ih₁ ih₂ =>
      rw [permTerm_join, evalWitnesses_join, evalWitnesses_join, ih₁, ih₂, activeBag_permTerm]
      have hbi : ((evalWitnesses C t₁).image (relabel σ)).biUnion (fun w₁ =>
          ((evalWitnesses C t₂).image (relabel σ)).biUnion (fun w₂ =>
            C.join ((activeBag t₁).map σ.toEmbedding) w₁ w₂)) =
          ((evalWitnesses C t₁).biUnion (fun w₁ =>
            (evalWitnesses C t₂).biUnion (fun w₂ =>
              C.join (activeBag t₁) w₁ w₂))).image (relabel σ) := by
        refine biUnion_image_eq_image_biUnion _ _ _ _ fun w₁ _ => ?_
        exact biUnion_image_eq_image_biUnion _ _ _ _ fun w₂ _ =>
          hC.join_relabel σ (activeBag t₁) w₁ w₂
      rw [hbi, hC.clean_relabel]

/-- For any relabel-equivariant DP-core `C`, the set of final witnesses on `permTerm σ τ` equals
the image of `finalWitnesses C τ` under `relabel σ`. -/
theorem finalWitnesses_permTerm {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} {relabel : Equiv.Perm (Fin (k + 1)) → W → W}
    (hC : IsRelabelEquivariant C relabel) (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    finalWitnesses C (permTerm σ τ) = (finalWitnesses C τ).image (relabel σ) := by
  rw [finalWitnesses_def, finalWitnesses_def, evalWitnesses_permTerm hC σ τ,
    activeBag_permTerm, Finset.filter_image]
  congr 2
  funext w
  rw [hC.isFinalWitness_relabel σ (activeBag τ) w]

/-- For any relabel-equivariant DP-core `C`, acceptance is invariant under label permutations
`permTerm σ`. -/
theorem accepts_permTerm_iff {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} {relabel : Equiv.Perm (Fin (k + 1)) → W → W}
    (hC : IsRelabelEquivariant C relabel) (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    accepts C (permTerm σ τ) ↔ accepts C τ := by
  rw [accepts_iff, accepts_iff, finalWitnesses_permTerm hC σ τ, Finset.image_nonempty]

/-- For any relabel-equivariant DP-core `C`, Boolean acceptance is invariant under label
permutations `permTerm σ`. -/
theorem acceptsBool_permTerm {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} {relabel : Equiv.Perm (Fin (k + 1)) → W → W}
    (hC : IsRelabelEquivariant C relabel) (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    acceptsBool C (permTerm σ τ) = acceptsBool C τ := by
  rw [Bool.eq_iff_iff, acceptsBool_eq_true_iff, acceptsBool_eq_true_iff]
  exact accepts_permTerm_iff hC σ τ

/-- For any relabel-equivariant DP-core `C`, the evaluated numerical invariant `evalInv` is
invariant under label permutations `permTerm σ`. -/
theorem evalInv_permTerm {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} {relabel : Equiv.Perm (Fin (k + 1)) → W → W}
    (hC : IsRelabelEquivariant C relabel) (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    evalInv C (permTerm σ τ) = evalInv C τ := by
  have himg :
      (finalWitnesses C (permTerm σ τ)).image (C.inv (activeBag (permTerm σ τ))) =
        (finalWitnesses C τ).image (C.inv (activeBag τ)) := by
    rw [finalWitnesses_permTerm hC σ τ, activeBag_permTerm, Finset.image_image]
    exact Finset.image_congr fun w _ => hC.inv_relabel σ (activeBag τ) w
  have hacc : accepts C (permTerm σ τ) ↔ accepts C τ := accepts_permTerm_iff hC σ τ
  rw [evalInv_def, evalInv_def]
  cases C.coreType with
  | bool =>
      by_cases h : accepts C τ
      · simp [h, hacc.mpr h]
      · simp [h, mt hacc.mp h]
  | max =>
      by_cases h : (finalWitnesses C τ).Nonempty
      · have h' : (finalWitnesses C (permTerm σ τ)).Nonempty := hacc.mpr h
        simp only [h, h', ↓reduceDIte, himg]
      · have h' : ¬(finalWitnesses C (permTerm σ τ)).Nonempty := mt hacc.mp h
        simp only [h, h', ↓reduceDIte]
  | min =>
      by_cases h : (finalWitnesses C τ).Nonempty
      · have h' : (finalWitnesses C (permTerm σ τ)).Nonempty := hacc.mpr h
        simp only [h, h', ↓reduceDIte, himg]
      · have h' : ¬(finalWitnesses C (permTerm σ τ)).Nonempty := mt hacc.mp h
        simp only [h, h', ↓reduceDIte]

/-- Symmetry-breaking invariance of property formulas: if every variable `x : Var` is bound to a
relabel-equivariant DP-core `C x`, then every property formula `φ` has identical satisfaction and
Boolean evaluation on `permTerm σ τ` and `τ`. -/
theorem PropFormula.holds_permTerm_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hC : ∀ x, IsRelabelEquivariant (C x) (relabel x))
    (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) (φ : PropFormula Var) :
    (φ.HoldsOnITD C (permTerm σ τ) ↔ φ.HoldsOnITD C τ) ∧
    φ.eval (fun x => acceptsBool (C x) (permTerm σ τ))
        (fun x => (evalInv (C x) (permTerm σ τ) : ℝ)) =
      φ.eval (fun x => acceptsBool (C x) τ) (fun x => (evalInv (C x) τ : ℝ)) := by
  apply PropFormula.eval_congr
  · funext x; exact acceptsBool_permTerm (hC x) σ τ
  · funext x; exact congrArg Int.cast (evalInv_permTerm (hC x) σ τ)

/-! ### 2. Bounded-Width ATP Soundness, Refutational Completeness, and State Canonization -/

/-- Soundness and refutational completeness of treewidth-bounded ATP: for any graph property `P`
that is invariant under graph isomorphism and faithfully represented on valid $k$-ITDs by a
property formula `φ` over DP-cores `C`, every finite graph of treewidth at most `k` satisfies `P`
if and only if `φ` holds on every valid $k$-ITD. -/
theorem atp_treewidth_iff_forall_isValidITD {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP_iso : ∀ {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U},
      Nonempty (G ≃g H) → (P G ↔ P H))
    (hP_core : ∀ τ : ITDTerm k, IsValidITD τ → (φ.HoldsOnITD C τ ↔ P (itdGraph τ))) :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), G.treewidth ≤ k → P G) ↔
      (∀ τ : ITDTerm k, IsValidITD τ → φ.HoldsOnITD C τ) := by
  constructor
  · intro hG τ hval
    rw [hP_core τ hval]
    exact hG (ITDVert τ) (itdGraph τ) hval.treewidth_itdGraph_le
  · intro hτ V _ G htw
    rcases treewidth_le_iff_exists_isValidITD.mp htw with ⟨τ, hval, hiso⟩
    exact (hP_iso hiso).mp ((hP_core τ hval).mp (hτ τ hval))

/-- Counterexample equivalence for treewidth-bounded ATP: there exists a finite graph of treewidth
at most `k` violating `P` if and only if there exists a valid $k$-ITD falsifying `φ`. -/
theorem atp_treewidth_counterexample_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP_iso : ∀ {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U},
      Nonempty (G ≃g H) → (P G ↔ P H))
    (hP_core : ∀ τ : ITDTerm k, IsValidITD τ → (φ.HoldsOnITD C τ ↔ P (itdGraph τ))) :
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.treewidth ≤ k ∧ ¬P G) ↔
      (∃ τ : ITDTerm k, IsValidITD τ ∧ ¬φ.HoldsOnITD C τ) := by
  constructor
  · rintro ⟨V, _, G, htw, hnot⟩
    rcases treewidth_le_iff_exists_isValidITD.mp htw with ⟨τ, hval, hiso⟩
    exact ⟨τ, hval, fun hφ => hnot ((hP_iso hiso).mp ((hP_core τ hval).mp hφ))⟩
  · rintro ⟨τ, hval, hnot⟩
    exact ⟨ITDVert τ, inferInstance, itdGraph τ, hval.treewidth_itdGraph_le,
      fun hP => hnot ((hP_core τ hval).mpr hP)⟩

/-- Soundness and refutational completeness of pathwidth-bounded ATP over valid $k$-IPDs. -/
theorem atp_pathwidth_iff_forall_isValidIPD {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP_iso : ∀ {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U},
      Nonempty (G ≃g H) → (P G ↔ P H))
    (hP_core : ∀ τ : ITDTerm k, IsValidITD τ → (φ.HoldsOnITD C τ ↔ P (itdGraph τ))) :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), G.pathwidth ≤ k → P G) ↔
      (∀ τ : ITDTerm k, IsValidIPD τ → φ.HoldsOnITD C τ) := by
  constructor
  · intro hG τ hval
    rw [hP_core τ hval.isValidITD]
    exact hG (ITDVert τ) (itdGraph τ) hval.pathwidth_itdGraph_le
  · intro hτ V _ G hpw
    rcases pathwidth_le_iff_exists_isValidIPD.mp hpw with ⟨τ, hval, hiso⟩
    exact (hP_iso hiso).mp ((hP_core τ hval.isValidITD).mp (hτ τ hval))

/-- Counterexample equivalence for pathwidth-bounded ATP over valid $k$-IPDs. -/
theorem atp_pathwidth_counterexample_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP_iso : ∀ {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U},
      Nonempty (G ≃g H) → (P G ↔ P H))
    (hP_core : ∀ τ : ITDTerm k, IsValidITD τ → (φ.HoldsOnITD C τ ↔ P (itdGraph τ))) :
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.pathwidth ≤ k ∧ ¬P G) ↔
      (∃ τ : ITDTerm k, IsValidIPD τ ∧ ¬φ.HoldsOnITD C τ) := by
  constructor
  · rintro ⟨V, _, G, hpw, hnot⟩
    rcases pathwidth_le_iff_exists_isValidIPD.mp hpw with ⟨τ, hval, hiso⟩
    exact ⟨τ, hval, fun hφ => hnot ((hP_iso hiso).mp ((hP_core τ hval.isValidITD).mp hφ))⟩
  · rintro ⟨τ, hval, hnot⟩
    exact ⟨ITDVert τ, inferInstance, itdGraph τ, hval.pathwidth_itdGraph_le,
      fun hP => hnot ((hP_core τ hval.isValidITD).mpr hP)⟩

/-- Global execution state tracked by the ATP search engine: an active-label bag together with the
current finite witness set for each DP-core variable. -/
structure GlobalDPState (k : ℕ) {Var : Type*} (W : Var → Type*) where
  /-- Current active-label set $B \subseteq [k + 1]$. -/
  bag : Finset (Fin (k + 1))
  /-- Current cleaned witness set for each DP-core variable `x : Var`. -/
  witnesses : (x : Var) → Finset (W x)

/-- Global DP state evaluated at the root of an instruction tree `τ`. -/
def stateOfITD {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (τ : ITDTerm k) : GlobalDPState k W where
  bag := activeBag τ
  witnesses := fun x => evalWitnesses (C x) τ

/-- Label-permutation action on global DP states induced by witness relabeling maps. -/
def permGlobalState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (σ : Equiv.Perm (Fin (k + 1))) (s : GlobalDPState k W) : GlobalDPState k W where
  bag := s.bag.map σ.toEmbedding
  witnesses := fun x => (s.witnesses x).image (relabel x σ)

/-- Root evaluation of a property formula directly on a global DP state. -/
def GlobalDPState.Holds {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var) (s : GlobalDPState k W) : Prop :=
  let fin (x : Var) : Finset (W x) :=
    (s.witnesses x).filter (fun w => (C x).isFinalWitness s.bag w = true)
  let acc (x : Var) : Bool := decide (fin x).Nonempty
  let invVal (x : Var) : ℤ :=
    match (C x).coreType with
    | .bool => if (fin x).Nonempty then 1 else 0
    | .max =>
        if h : (fin x).Nonempty then ((fin x).image ((C x).inv s.bag)).max' (h.image _) else 0
    | .min =>
        if h : (fin x).Nonempty then ((fin x).image ((C x).inv s.bag)).min' (h.image _) else 0
  φ.Holds acc (fun x => (invVal x : ℝ))

/-- Evaluating `φ` on `stateOfITD C τ` coincides with `φ.HoldsOnITD C τ`. -/
theorem GlobalDPState.holds_stateOfITD_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var) (τ : ITDTerm k) :
    (stateOfITD C τ).Holds C φ ↔ φ.HoldsOnITD C τ := Iff.rfl

/-- Applying a label permutation to a term applies `permGlobalState` to its evaluated global
DP state. -/
theorem stateOfITD_permTerm {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hC : ∀ x, IsRelabelEquivariant (C x) (relabel x))
    (σ : Equiv.Perm (Fin (k + 1))) (τ : ITDTerm k) :
    stateOfITD C (permTerm σ τ) = permGlobalState relabel σ (stateOfITD C τ) := by
  cases h : stateOfITD C (permTerm σ τ) with
  | mk b w =>
      have hb : b = (activeBag τ).map σ.toEmbedding := by
        have := congrArg GlobalDPState.bag h
        simpa [stateOfITD] using this.symm
      have hw : w = fun x => (evalWitnesses (C x) τ).image (relabel x σ) := by
        have := congrArg GlobalDPState.witnesses h
        funext x
        have hx := congrFun this.symm x
        simpa [stateOfITD, evalWitnesses_permTerm (hC x) σ τ] using hx
      subst hb; subst hw; rfl

/-- Single-step global state transition for `leaf`. -/
def stepLeafState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) : GlobalDPState k W where
  bag := ∅
  witnesses := fun x => (C x).clean (C x).initializeLeaf

/-- Single-step global state transition for `introVertex u`. -/
def stepIntroVState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (u : Fin (k + 1)) (s : GlobalDPState k W) :
    GlobalDPState k W where
  bag := insert u s.bag
  witnesses := fun x => (C x).clean ((s.witnesses x).biUnion ((C x).introV u s.bag))

/-- Single-step global state transition for `forgetVertex u`. -/
def stepForgetVState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (u : Fin (k + 1)) (s : GlobalDPState k W) :
    GlobalDPState k W where
  bag := s.bag.erase u
  witnesses := fun x => (C x).clean ((s.witnesses x).biUnion ((C x).forgetV u s.bag))

/-- Single-step global state transition for `introEdge u v`. -/
def stepIntroEState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (u v : Fin (k + 1)) (s : GlobalDPState k W) :
    GlobalDPState k W where
  bag := s.bag
  witnesses := fun x => (C x).clean ((s.witnesses x).biUnion ((C x).introE u v s.bag))

/-- Single-step global state transition for `join`. -/
def stepJoinState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (s₁ s₂ : GlobalDPState k W) : GlobalDPState k W where
  bag := s₁.bag
  witnesses := fun x =>
    (C x).clean ((s₁.witnesses x).biUnion (fun w₁ =>
      (s₂.witnesses x).biUnion (fun w₂ => (C x).join s₁.bag w₁ w₂)))

/-- Reachable global DP states generated by the uncanonized breadth-first ATP exploration over
$\mathrm{ITD}_k$. -/
inductive ReachableDPState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) : GlobalDPState k W → Prop
  | leaf : ReachableDPState C (stepLeafState C)
  | introV {u : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∉ s.bag → ReachableDPState C s → ReachableDPState C (stepIntroVState C u s)
  | forgetV {u : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∈ s.bag → ReachableDPState C s → ReachableDPState C (stepForgetVState C u s)
  | introE {u v : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∈ s.bag → v ∈ s.bag → u ≠ v → ReachableDPState C s →
        ReachableDPState C (stepIntroEState C u v s)
  | join {s₁ s₂ : GlobalDPState k W} :
      s₁.bag = s₂.bag → ReachableDPState C s₁ → ReachableDPState C s₂ →
        ReachableDPState C (stepJoinState C s₁ s₂)

private theorem stateOfITD_leaf {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) :
    stateOfITD C .leaf = stepLeafState C := rfl

private theorem stateOfITD_introVertex {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x))
    (u : Fin (k + 1)) (t : ITDTerm k) :
    stateOfITD C (.introVertex u t) = stepIntroVState C u (stateOfITD C t) := rfl

private theorem stateOfITD_forgetVertex {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x))
    (u : Fin (k + 1)) (t : ITDTerm k) :
    stateOfITD C (.forgetVertex u t) = stepForgetVState C u (stateOfITD C t) := rfl

private theorem stateOfITD_introEdge {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x))
    (u v : Fin (k + 1)) (t : ITDTerm k) :
    stateOfITD C (.introEdge u v t) = stepIntroEState C u v (stateOfITD C t) := rfl

private theorem stateOfITD_join {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x))
    (t₁ t₂ : ITDTerm k) :
    stateOfITD C (.join t₁ t₂) = stepJoinState C (stateOfITD C t₁) (stateOfITD C t₂) := rfl

/-- Exact correspondence between reachable global DP states and valid $k$-ITDs. -/
theorem reachableDPState_iff_exists_isValidITD {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (s : GlobalDPState k W) :
    ReachableDPState C s ↔ ∃ τ : ITDTerm k, IsValidITD τ ∧ stateOfITD C τ = s := by
  constructor
  · intro h
    induction h with
    | leaf => exact ⟨.leaf, isValidITD_leaf, stateOfITD_leaf C⟩
    | @introV u _ hu _ ih =>
        rcases ih with ⟨τ, hval, rfl⟩
        exact ⟨.introVertex u τ, ⟨hu, hval⟩, stateOfITD_introVertex C u τ⟩
    | @forgetV u _ hu _ ih =>
        rcases ih with ⟨τ, hval, rfl⟩
        exact ⟨.forgetVertex u τ, ⟨hu, hval⟩, stateOfITD_forgetVertex C u τ⟩
    | @introE u v _ hu hv hne _ ih =>
        rcases ih with ⟨τ, hval, rfl⟩
        exact ⟨.introEdge u v τ, ⟨hu, hv, hne, hval⟩, stateOfITD_introEdge C u v τ⟩
    | join hbag _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨τ₁, hval₁, rfl⟩
        rcases ih₂ with ⟨τ₂, hval₂, rfl⟩
        exact ⟨.join τ₁ τ₂, ⟨hbag, hval₁, hval₂⟩, stateOfITD_join C τ₁ τ₂⟩
  · rintro ⟨τ, hval, rfl⟩
    induction τ with
    | leaf =>
        rw [stateOfITD_leaf]; exact ReachableDPState.leaf
    | introVertex u t ih =>
        rw [stateOfITD_introVertex]; exact ReachableDPState.introV hval.1 (ih hval.2)
    | forgetVertex u t ih =>
        rw [stateOfITD_forgetVertex]; exact ReachableDPState.forgetV hval.1 (ih hval.2)
    | introEdge u v t ih =>
        rw [stateOfITD_introEdge]
        exact ReachableDPState.introE hval.1 hval.2.1 hval.2.2.1 (ih hval.2.2.2)
    | join t₁ t₂ ih₁ ih₂ =>
        rw [stateOfITD_join]
        exact ReachableDPState.join hval.1 (ih₁ hval.2.1) (ih₂ hval.2.2)

/-- Soundness and refutational completeness of uncanonized global state-space ATP search:
evaluating `φ` across all valid $k$-ITDs is equivalent to evaluating `φ` across all reachable
global DP states `ReachableDPState C`. -/
theorem atp_reachableDPState_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var) :
    (∀ τ : ITDTerm k, IsValidITD τ → φ.HoldsOnITD C τ) ↔
      (∀ s : GlobalDPState k W, ReachableDPState C s → s.Holds C φ) := by
  constructor
  · intro h s hs
    rcases (reachableDPState_iff_exists_isValidITD C s).mp hs with ⟨τ, hval, rfl⟩
    exact (GlobalDPState.holds_stateOfITD_iff C φ τ).mpr (h τ hval)
  · intro h τ hval
    exact (GlobalDPState.holds_stateOfITD_iff C φ τ).mp
      (h _ ((reachableDPState_iff_exists_isValidITD C _).mpr ⟨τ, hval, rfl⟩))

/-- **Finiteness Coherence Theorem for Bounded-Width ATP**: if `Var` is finite and every DP-core's
witness sets on valid $k$-ITDs remain inside a finite ambient pool `U x`, then the reachable global
DP-state space `{s | ReachableDPState C s}` is finite. -/
theorem finite_reachableDPState_of_witness_pool {k : ℕ} {Var : Type*} [Finite Var]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (U : (x : Var) → Finset (W x))
    (hU : ∀ (x : Var) (τ : ITDTerm k), IsValidITD τ → evalWitnesses (C x) τ ⊆ U x) :
    {s : GlobalDPState k W | ReachableDPState C s}.Finite := by
  let Pool := Finset (Fin (k + 1)) × ((x : Var) → {S : Finset (W x) // S ∈ (U x).powerset})
  let decode : Pool → GlobalDPState k W :=
    fun p => { bag := p.1, witnesses := fun x => (p.2 x).1 }
  refine ((Set.finite_univ : (Set.univ : Set Pool).Finite).image decode).subset ?_
  rintro s hs
  rcases (reachableDPState_iff_exists_isValidITD C s).mp hs with ⟨τ, hval, rfl⟩
  exact ⟨(activeBag τ, fun x => ⟨evalWitnesses (C x) τ,
    Finset.mem_powerset.mpr (hU x τ hval)⟩), Set.mem_univ _, rfl⟩

/-- Reachable canonical global DP states under a state-canonization operator `canon` that selects a
representative in each label-permutation orbit (`ParallelIsomorphismBreadthFirstSearch`). -/
inductive ReachableCanonDPState {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (canon : GlobalDPState k W → GlobalDPState k W) : GlobalDPState k W → Prop
  | leaf : ReachableCanonDPState C relabel canon (canon (stepLeafState C))
  | introV {u : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∉ s.bag → ReachableCanonDPState C relabel canon s →
        ReachableCanonDPState C relabel canon (canon (stepIntroVState C u s))
  | forgetV {u : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∈ s.bag → ReachableCanonDPState C relabel canon s →
        ReachableCanonDPState C relabel canon (canon (stepForgetVState C u s))
  | introE {u v : Fin (k + 1)} {s : GlobalDPState k W} :
      u ∈ s.bag → v ∈ s.bag → u ≠ v → ReachableCanonDPState C relabel canon s →
        ReachableCanonDPState C relabel canon (canon (stepIntroEState C u v s))
  | join {s₁ s₂ : GlobalDPState k W} (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) :
      (permGlobalState relabel σ₁ s₁).bag = (permGlobalState relabel σ₂ s₂).bag →
      ReachableCanonDPState C relabel canon s₁ → ReachableCanonDPState C relabel canon s₂ →
        ReachableCanonDPState C relabel canon
          (canon (stepJoinState C (permGlobalState relabel σ₁ s₁)
            (permGlobalState relabel σ₂ s₂)))

/-- Every reachable canonical global DP state is realized as `stateOfITD C τ` for some valid
$k$-ITD `τ`. -/
theorem ReachableCanonDPState.exists_isValidITD {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    {C : (x : Var) → DPCore k (W x)}
    {relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x}
    (hC : ∀ x, IsRelabelEquivariant (C x) (relabel x))
    {canon : GlobalDPState k W → GlobalDPState k W}
    (hcanon : ∀ s : GlobalDPState k W, ∃ σ : Equiv.Perm (Fin (k + 1)),
      canon s = permGlobalState relabel σ s)
    {s : GlobalDPState k W} (hs : ReachableCanonDPState C relabel canon s) :
    ∃ τ : ITDTerm k, IsValidITD τ ∧ stateOfITD C τ = s := by
  induction hs with
  | leaf =>
      rcases hcanon (stepLeafState C) with ⟨σ, hσ⟩
      refine ⟨permTerm σ .leaf, by simp, ?_⟩
      rw [stateOfITD_permTerm C relabel hC σ .leaf, stateOfITD_leaf, ← hσ]
  | @introV u _ hu _ ih =>
      rcases ih with ⟨τ, hval, rfl⟩
      rcases hcanon (stepIntroVState C u (stateOfITD C τ)) with ⟨σ, hσ⟩
      refine ⟨permTerm σ (.introVertex u τ), (isValidITD_permTerm_iff σ _).mpr ⟨hu, hval⟩, ?_⟩
      rw [stateOfITD_permTerm C relabel hC σ (.introVertex u τ), stateOfITD_introVertex, ← hσ]
  | @forgetV u _ hu _ ih =>
      rcases ih with ⟨τ, hval, rfl⟩
      rcases hcanon (stepForgetVState C u (stateOfITD C τ)) with ⟨σ, hσ⟩
      refine ⟨permTerm σ (.forgetVertex u τ), (isValidITD_permTerm_iff σ _).mpr ⟨hu, hval⟩, ?_⟩
      rw [stateOfITD_permTerm C relabel hC σ (.forgetVertex u τ), stateOfITD_forgetVertex, ← hσ]
  | @introE u v _ hu hv hne _ ih =>
      rcases ih with ⟨τ, hval, rfl⟩
      rcases hcanon (stepIntroEState C u v (stateOfITD C τ)) with ⟨σ, hσ⟩
      refine ⟨permTerm σ (.introEdge u v τ),
        (isValidITD_permTerm_iff σ _).mpr ⟨hu, hv, hne, hval⟩, ?_⟩
      rw [stateOfITD_permTerm C relabel hC σ (.introEdge u v τ), stateOfITD_introEdge, ← hσ]
  | join σ₁ σ₂ hbag _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨τ₁, hval₁, rfl⟩
      rcases ih₂ with ⟨τ₂, hval₂, rfl⟩
      have hbag' : activeBag (permTerm σ₁ τ₁) = activeBag (permTerm σ₂ τ₂) := by
        simpa [permGlobalState, stateOfITD] using hbag
      have hjoin_eq :
          stepJoinState C (permGlobalState relabel σ₁ (stateOfITD C τ₁))
            (permGlobalState relabel σ₂ (stateOfITD C τ₂)) =
          stateOfITD C (.join (permTerm σ₁ τ₁) (permTerm σ₂ τ₂)) := by
        rw [← stateOfITD_permTerm C relabel hC σ₁ τ₁,
          ← stateOfITD_permTerm C relabel hC σ₂ τ₂, stateOfITD_join]
      rcases hcanon (stepJoinState C (permGlobalState relabel σ₁ (stateOfITD C τ₁))
          (permGlobalState relabel σ₂ (stateOfITD C τ₂))) with ⟨σ, hσ⟩
      refine ⟨permTerm σ (.join (permTerm σ₁ τ₁) (permTerm σ₂ τ₂)),
        by simp [hbag', hval₁, hval₂], ?_⟩
      rw [stateOfITD_permTerm C relabel hC σ, ← hjoin_eq, ← hσ]

/-- **Finiteness of Canonized ATP State Space**: under finite witness pools on valid $k$-ITDs, the
canonized state space `ReachableCanonDPState C relabel canon` is finite. -/
theorem finite_reachableCanonDPState_of_witness_pool {k : ℕ} {Var : Type*} [Finite Var]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hC : ∀ x, IsRelabelEquivariant (C x) (relabel x))
    (canon : GlobalDPState k W → GlobalDPState k W)
    (hcanon : ∀ s : GlobalDPState k W, ∃ σ : Equiv.Perm (Fin (k + 1)),
      canon s = permGlobalState relabel σ s)
    (U : (x : Var) → Finset (W x))
    (hU : ∀ (x : Var) (τ : ITDTerm k), IsValidITD τ → evalWitnesses (C x) τ ⊆ U x) :
    {s : GlobalDPState k W | ReachableCanonDPState C relabel canon s}.Finite :=
  (finite_reachableDPState_of_witness_pool C U hU).subset fun s hs =>
    (reachableDPState_iff_exists_isValidITD C s).mpr (hs.exists_isValidITD hC hcanon)

/-- Soundness and refutational completeness of state-canonized ATP search: when every core is
relabel-equivariant and `canon` maps every global state to a label-permuted equivalent state,
verifying a property formula `φ` over all valid $k$-ITDs is equivalent to verifying `φ` over the
canonized reachable state space `ReachableCanonDPState`. -/
theorem atp_canon_state_space_iff {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x))
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hC : ∀ x, IsRelabelEquivariant (C x) (relabel x))
    (hact_mul : ∀ (x : Var) (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) (w : W x),
      relabel x (σ₁ * σ₂) w = relabel x σ₁ (relabel x σ₂ w))
    (canon : GlobalDPState k W → GlobalDPState k W)
    (hcanon : ∀ s : GlobalDPState k W, ∃ σ : Equiv.Perm (Fin (k + 1)),
      canon s = permGlobalState relabel σ s)
    (φ : PropFormula Var) :
    (∀ τ : ITDTerm k, IsValidITD τ → φ.HoldsOnITD C τ) ↔
      (∀ s : GlobalDPState k W, ReachableCanonDPState C relabel canon s → s.Holds C φ) := by
  have hperm_mul : ∀ (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) (s : GlobalDPState k W),
      permGlobalState relabel σ₁ (permGlobalState relabel σ₂ s) =
        permGlobalState relabel (σ₁ * σ₂) s := by
    intro σ₁ σ₂ ⟨b, ws⟩
    simp only [permGlobalState]
    congr 1
    · ext u; simp only [Finset.mem_map_equiv]; rfl
    · funext x; rw [Finset.image_image]
      exact Finset.image_congr fun w _ => (hact_mul x σ₁ σ₂ w).symm
  have hsound : ∀ s : GlobalDPState k W, ReachableCanonDPState C relabel canon s →
      ∃ τ : ITDTerm k, IsValidITD τ ∧ stateOfITD C τ = s :=
    fun _ hs => hs.exists_isValidITD hC hcanon
  have hcomp : ∀ τ : ITDTerm k, IsValidITD τ →
      ∃ s : GlobalDPState k W, ReachableCanonDPState C relabel canon s ∧
        ∃ σ : Equiv.Perm (Fin (k + 1)), stateOfITD C τ = permGlobalState relabel σ s := by
    intro τ hval
    induction τ with
    | leaf =>
        rcases hcanon (stepLeafState C) with ⟨σ, hσ⟩
        refine ⟨canon (stepLeafState C), ReachableCanonDPState.leaf, σ⁻¹, ?_⟩
        rw [hσ, hperm_mul, inv_mul_cancel]
        change stateOfITD C .leaf = permGlobalState relabel 1 (stateOfITD C .leaf)
        rw [← stateOfITD_permTerm C relabel hC 1 .leaf, permTerm_refl]
    | introVertex u t ih =>
        rcases ih hval.2 with ⟨s, hs, σ, hτ⟩
        have hu' : σ.symm u ∉ s.bag := by
          intro hmem
          have hmem' : u ∈ (permGlobalState relabel σ s).bag := by
            simp only [permGlobalState, Finset.mem_map_equiv]
            exact hmem
          rw [← hτ] at hmem'
          exact hval.1 hmem'
        have hstep_eq : stateOfITD C (.introVertex u t) =
            permGlobalState relabel σ (stepIntroVState C (σ.symm u) s) := by
          have h1 : stateOfITD C (.introVertex u t) =
              stepIntroVState C u (stateOfITD C t) := rfl
          rw [h1, hτ]
          rcases hsound s hs with ⟨τs, _, rfl⟩
          have h2 : stepIntroVState C u (permGlobalState relabel σ (stateOfITD C τs)) =
              stateOfITD C (.introVertex u (permTerm σ τs)) := by
            rw [← stateOfITD_permTerm C relabel hC σ τs]; rfl
          have h3 : ITDTerm.introVertex u (permTerm σ τs) =
              permTerm σ (.introVertex (σ.symm u) τs) := by
            simp
          rw [h2, h3, stateOfITD_permTerm C relabel hC σ]; rfl
        rcases hcanon (stepIntroVState C (σ.symm u) s) with ⟨ρ, hρ⟩
        refine ⟨canon (stepIntroVState C (σ.symm u) s),
          ReachableCanonDPState.introV hu' hs, σ * ρ⁻¹, ?_⟩
        rw [hstep_eq, hρ, hperm_mul, mul_assoc, inv_mul_cancel, mul_one]
    | forgetVertex u t ih =>
        rcases ih hval.2 with ⟨s, hs, σ, hτ⟩
        have hu' : σ.symm u ∈ s.bag := by
          have hmem' : u ∈ (permGlobalState relabel σ s).bag := by
            rw [← hτ]; exact hval.1
          simpa [permGlobalState] using hmem'
        have hstep_eq : stateOfITD C (.forgetVertex u t) =
            permGlobalState relabel σ (stepForgetVState C (σ.symm u) s) := by
          have h1 : stateOfITD C (.forgetVertex u t) =
              stepForgetVState C u (stateOfITD C t) := rfl
          rw [h1, hτ]
          rcases hsound s hs with ⟨τs, _, rfl⟩
          have h2 : stepForgetVState C u (permGlobalState relabel σ (stateOfITD C τs)) =
              stateOfITD C (.forgetVertex u (permTerm σ τs)) := by
            rw [← stateOfITD_permTerm C relabel hC σ τs]; rfl
          have h3 : ITDTerm.forgetVertex u (permTerm σ τs) =
              permTerm σ (.forgetVertex (σ.symm u) τs) := by
            simp
          rw [h2, h3, stateOfITD_permTerm C relabel hC σ]; rfl
        rcases hcanon (stepForgetVState C (σ.symm u) s) with ⟨ρ, hρ⟩
        refine ⟨canon (stepForgetVState C (σ.symm u) s),
          ReachableCanonDPState.forgetV hu' hs, σ * ρ⁻¹, ?_⟩
        rw [hstep_eq, hρ, hperm_mul, mul_assoc, inv_mul_cancel, mul_one]
    | introEdge u v t ih =>
        rcases ih hval.2.2.2 with ⟨s, hs, σ, hτ⟩
        have hu' : σ.symm u ∈ s.bag := by
          have hmem' : u ∈ (permGlobalState relabel σ s).bag := by
            rw [← hτ]; exact hval.1
          simpa [permGlobalState] using hmem'
        have hv' : σ.symm v ∈ s.bag := by
          have hmem' : v ∈ (permGlobalState relabel σ s).bag := by
            rw [← hτ]; exact hval.2.1
          simpa [permGlobalState] using hmem'
        have hne' : σ.symm u ≠ σ.symm v := σ.symm.injective.ne hval.2.2.1
        have hstep_eq : stateOfITD C (.introEdge u v t) =
            permGlobalState relabel σ (stepIntroEState C (σ.symm u) (σ.symm v) s) := by
          have h1 : stateOfITD C (.introEdge u v t) =
              stepIntroEState C u v (stateOfITD C t) := rfl
          rw [h1, hτ]
          rcases hsound s hs with ⟨τs, _, rfl⟩
          have h2 : stepIntroEState C u v (permGlobalState relabel σ (stateOfITD C τs)) =
              stateOfITD C (.introEdge u v (permTerm σ τs)) := by
            rw [← stateOfITD_permTerm C relabel hC σ τs]; rfl
          have h3 : ITDTerm.introEdge u v (permTerm σ τs) =
              permTerm σ (.introEdge (σ.symm u) (σ.symm v) τs) := by
            simp
          rw [h2, h3, stateOfITD_permTerm C relabel hC σ]; rfl
        rcases hcanon (stepIntroEState C (σ.symm u) (σ.symm v) s) with ⟨ρ, hρ⟩
        refine ⟨canon (stepIntroEState C (σ.symm u) (σ.symm v) s),
          ReachableCanonDPState.introE hu' hv' hne' hs, σ * ρ⁻¹, ?_⟩
        rw [hstep_eq, hρ, hperm_mul, mul_assoc, inv_mul_cancel, mul_one]
    | join t₁ t₂ ih₁ ih₂ =>
        rcases ih₁ hval.2.1 with ⟨s₁, hs₁, σ₁, hτ₁⟩
        rcases ih₂ hval.2.2 with ⟨s₂, hs₂, σ₂, hτ₂⟩
        have hbag' : (permGlobalState relabel σ₁ s₁).bag =
            (permGlobalState relabel σ₂ s₂).bag := by
          rw [← hτ₁, ← hτ₂]; exact hval.1
        have hstep_eq : stateOfITD C (.join t₁ t₂) =
            stepJoinState C (permGlobalState relabel σ₁ s₁)
              (permGlobalState relabel σ₂ s₂) := by
          rw [← hτ₁, ← hτ₂]; rfl
        rcases hcanon (stepJoinState C (permGlobalState relabel σ₁ s₁)
            (permGlobalState relabel σ₂ s₂)) with ⟨ρ, hρ⟩
        refine ⟨canon (stepJoinState C (permGlobalState relabel σ₁ s₁)
            (permGlobalState relabel σ₂ s₂)),
          ReachableCanonDPState.join σ₁ σ₂ hbag' hs₁ hs₂, ρ⁻¹, ?_⟩
        rw [hstep_eq, hρ, hperm_mul, inv_mul_cancel]
        rcases hsound s₁ hs₁ with ⟨τs₁, _, rfl⟩
        rcases hsound s₂ hs₂ with ⟨τs₂, _, rfl⟩
        have hjeq : stepJoinState C (permGlobalState relabel σ₁ (stateOfITD C τs₁))
            (permGlobalState relabel σ₂ (stateOfITD C τs₂)) =
            stateOfITD C (.join (permTerm σ₁ τs₁) (permTerm σ₂ τs₂)) := by
          rw [← stateOfITD_permTerm C relabel hC σ₁ τs₁,
            ← stateOfITD_permTerm C relabel hC σ₂ τs₂]; rfl
        rw [hjeq, ← stateOfITD_permTerm C relabel hC 1, permTerm_refl]
  constructor
  · intro hτ s hs
    rcases hsound s hs with ⟨τ, hval, rfl⟩
    exact (GlobalDPState.holds_stateOfITD_iff C φ τ).mpr (hτ τ hval)
  · intro hs τ hval
    rcases hcomp τ hval with ⟨s, hcs, σ, hτs⟩
    rcases hsound s hcs with ⟨τs, hvals, rfl⟩
    have hst : stateOfITD C τ = stateOfITD C (permTerm σ τs) := by
      rw [hτs, stateOfITD_permTerm C relabel hC σ τs]
    have hhs : φ.HoldsOnITD C τs := (GlobalDPState.holds_stateOfITD_iff C φ τs).mp (hs _ hcs)
    have hhperm : φ.HoldsOnITD C (permTerm σ τs) :=
      (PropFormula.holds_permTerm_iff C relabel hC σ τs φ).1.mpr hhs
    rw [← GlobalDPState.holds_stateOfITD_iff, hst, GlobalDPState.holds_stateOfITD_iff]
    exact hhperm

/-- Existence of a label permutation minimizing `key` along the $S_{k+1}$-orbit of `s`. -/
theorem exists_min_orbitKey {k : ℕ} {Var K : Type*} [LinearOrder K]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (key : GlobalDPState k W → K) (s : GlobalDPState k W) :
    ∃ σ : Equiv.Perm (Fin (k + 1)),
      key (permGlobalState relabel σ s) =
        ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).image
          (fun ρ => key (permGlobalState relabel ρ s))).min'
          (Finset.univ_nonempty.image _) := by
  rcases Finset.mem_image.mp (Finset.min'_mem
      ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).image
        (fun ρ => key (permGlobalState relabel ρ s)))
      (Finset.univ_nonempty.image _)) with ⟨σ, _, hσ⟩
  exact ⟨σ, hσ⟩

/-- Canonical orbit-minimum state-canonization operator induced by a linearly ordered key encoding
`key : GlobalDPState k W → K`: selects the state in the $S_{k+1}$-orbit of `s` minimizing `key`. -/
noncomputable def canonByKey {k : ℕ} {Var K : Type*} [LinearOrder K]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (key : GlobalDPState k W → K) (s : GlobalDPState k W) : GlobalDPState k W :=
  permGlobalState relabel (Classical.choose (exists_min_orbitKey relabel key s)) s

/-- `canonByKey` always maps each global state `s` into its own $S_{k+1}$-orbit, discharging the
`hcanon` hypothesis of `atp_canon_state_space_iff`. -/
theorem exists_perm_canonByKey {k : ℕ} {Var K : Type*} [LinearOrder K]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (key : GlobalDPState k W → K) (s : GlobalDPState k W) :
    ∃ σ : Equiv.Perm (Fin (k + 1)),
      canonByKey relabel key s = permGlobalState relabel σ s :=
  ⟨Classical.choose (exists_min_orbitKey relabel key s), rfl⟩

/-- **Exact Orbit Invariance of `canonByKey`**: when `relabel` is a group action and `key` is
injective, every state `permGlobalState relabel τ s` in the $S_{k+1}$-orbit of `s` collapses to the
exact same canonical representative `canonByKey relabel key s`. -/
theorem canonByKey_permGlobalState {k : ℕ} {Var K : Type*} [LinearOrder K]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hact_mul : ∀ (x : Var) (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) (w : W x),
      relabel x (σ₁ * σ₂) w = relabel x σ₁ (relabel x σ₂ w))
    {key : GlobalDPState k W → K} (hkey : Function.Injective key)
    (τ : Equiv.Perm (Fin (k + 1))) (s : GlobalDPState k W) :
    canonByKey relabel key (permGlobalState relabel τ s) = canonByKey relabel key s := by
  have hperm_mul : ∀ (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))),
      permGlobalState relabel σ₁ (permGlobalState relabel σ₂ s) =
        permGlobalState relabel (σ₁ * σ₂) s := by
    intro σ₁ σ₂; cases s; simp only [permGlobalState]; congr 1
    · ext u; simp only [Finset.mem_map_equiv]; rfl
    · funext x; rw [Finset.image_image]
      exact Finset.image_congr fun w _ => (hact_mul x σ₁ σ₂ w).symm
  have himg : ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).image
        (fun ρ => key (permGlobalState relabel ρ (permGlobalState relabel τ s)))) =
      ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).image
        (fun ρ => key (permGlobalState relabel ρ s))) := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ρ, hv⟩ => ⟨ρ * τ, by rwa [← hperm_mul]⟩,
      fun ⟨ρ, hv⟩ => ⟨ρ * τ⁻¹, by rwa [hperm_mul, inv_mul_cancel_right]⟩⟩
  apply hkey
  have h1 := Classical.choose_spec (exists_min_orbitKey relabel key (permGlobalState relabel τ s))
  have h2 := Classical.choose_spec (exists_min_orbitKey relabel key s)
  unfold canonByKey; rw [h1, h2]; simp only [himg]

/-- `canonByKey` is idempotent whenever `relabel` is a group action and `key` is injective. -/
theorem canonByKey_idem {k : ℕ} {Var K : Type*} [LinearOrder K]
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (relabel : (x : Var) → Equiv.Perm (Fin (k + 1)) → W x → W x)
    (hact_mul : ∀ (x : Var) (σ₁ σ₂ : Equiv.Perm (Fin (k + 1))) (w : W x),
      relabel x (σ₁ * σ₂) w = relabel x σ₁ (relabel x σ₂ w))
    {key : GlobalDPState k W → K} (hkey : Function.Injective key)
    (s : GlobalDPState k W) :
    canonByKey relabel key (canonByKey relabel key s) = canonByKey relabel key s := by
  rcases exists_perm_canonByKey relabel key s with ⟨τ, hτ⟩
  exact (congrArg (canonByKey relabel key) hτ).trans
    (canonByKey_permGlobalState relabel hact_mul hkey τ s)

/-! ### 3. Subterm Relation, Vertex-Count Monotonicity, and Premise Pruning -/

/-- Reflexive-transitive subterm relation on instruction trees `ITDTerm k`: `IsSubterm sub τ`
holds when `sub` is a subtree of `τ`. -/
def IsSubterm {k : ℕ} (sub : ITDTerm k) : ITDTerm k → Prop
  | .leaf => sub = .leaf
  | .introVertex u t => sub = .introVertex u t ∨ IsSubterm sub t
  | .forgetVertex u t => sub = .forgetVertex u t ∨ IsSubterm sub t
  | .introEdge u v t => sub = .introEdge u v t ∨ IsSubterm sub t
  | .join t₁ t₂ => sub = .join t₁ t₂ ∨ IsSubterm sub t₁ ∨ IsSubterm sub t₂

@[simp, grind =] theorem isSubterm_leaf_iff {k : ℕ} (sub : ITDTerm k) :
    IsSubterm sub .leaf ↔ sub = .leaf := Iff.rfl

@[simp, grind =] theorem isSubterm_introVertex_iff {k : ℕ} (sub : ITDTerm k)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    IsSubterm sub (.introVertex u t) ↔ sub = .introVertex u t ∨ IsSubterm sub t := Iff.rfl

@[simp, grind =] theorem isSubterm_forgetVertex_iff {k : ℕ} (sub : ITDTerm k)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    IsSubterm sub (.forgetVertex u t) ↔ sub = .forgetVertex u t ∨ IsSubterm sub t := Iff.rfl

@[simp, grind =] theorem isSubterm_introEdge_iff {k : ℕ} (sub : ITDTerm k)
    (u v : Fin (k + 1)) (t : ITDTerm k) :
    IsSubterm sub (.introEdge u v t) ↔ sub = .introEdge u v t ∨ IsSubterm sub t := Iff.rfl

@[simp, grind =] theorem isSubterm_join_iff {k : ℕ} (sub : ITDTerm k) (t₁ t₂ : ITDTerm k) :
    IsSubterm sub (.join t₁ t₂) ↔
      sub = .join t₁ t₂ ∨ IsSubterm sub t₁ ∨ IsSubterm sub t₂ := Iff.rfl

instance instDecidableIsSubterm {k : ℕ} (sub : ITDTerm k) :
    (τ : ITDTerm k) → Decidable (IsSubterm sub τ)
  | .leaf => inferInstanceAs (Decidable (sub = .leaf))
  | .introVertex u t =>
      have : Decidable (IsSubterm sub t) := instDecidableIsSubterm sub t
      inferInstanceAs (Decidable (sub = .introVertex u t ∨ IsSubterm sub t))
  | .forgetVertex u t =>
      have : Decidable (IsSubterm sub t) := instDecidableIsSubterm sub t
      inferInstanceAs (Decidable (sub = .forgetVertex u t ∨ IsSubterm sub t))
  | .introEdge u v t =>
      have : Decidable (IsSubterm sub t) := instDecidableIsSubterm sub t
      inferInstanceAs (Decidable (sub = .introEdge u v t ∨ IsSubterm sub t))
  | .join t₁ t₂ =>
      have : Decidable (IsSubterm sub t₁) := instDecidableIsSubterm sub t₁
      have : Decidable (IsSubterm sub t₂) := instDecidableIsSubterm sub t₂
      inferInstanceAs
        (Decidable (sub = .join t₁ t₂ ∨ IsSubterm sub t₁ ∨ IsSubterm sub t₂))

@[simp]
theorem IsSubterm.refl {k : ℕ} (τ : ITDTerm k) : IsSubterm τ τ := by
  cases τ <;> simp [IsSubterm]

theorem IsSubterm.trans {k : ℕ} {t₁ t₂ t₃ : ITDTerm k}
    (h₁₂ : IsSubterm t₁ t₂) (h₂₃ : IsSubterm t₂ t₃) : IsSubterm t₁ t₃ := by
  induction t₃ with
  | leaf => subst h₂₃; exact h₁₂
  | introVertex u t ih =>
      rcases h₂₃ with rfl | h₂₃
      · exact h₁₂
      · exact Or.inr (ih h₂₃)
  | forgetVertex u t ih =>
      rcases h₂₃ with rfl | h₂₃
      · exact h₁₂
      · exact Or.inr (ih h₂₃)
  | introEdge u v t ih =>
      rcases h₂₃ with rfl | h₂₃
      · exact h₁₂
      · exact Or.inr (ih h₂₃)
  | join s₁ s₂ ih₁ ih₂ =>
      rcases h₂₃ with rfl | h₂₃ | h₂₃
      · exact h₁₂
      · exact Or.inr (Or.inl (ih₁ h₂₃))
      · exact Or.inr (Or.inr (ih₂ h₂₃))

theorem IsSubterm.numNodes_le {k : ℕ} {sub τ : ITDTerm k} (h : IsSubterm sub τ) :
    numNodes sub ≤ numNodes τ := by
  induction τ with
  | leaf => subst h; exact le_rfl
  | introVertex u t ih =>
      rcases h with rfl | h
      · exact le_rfl
      · exact (ih h).trans (Nat.le_add_right _ 1)
  | forgetVertex u t ih =>
      rcases h with rfl | h
      · exact le_rfl
      · exact (ih h).trans (Nat.le_add_right _ 1)
  | introEdge u v t ih =>
      rcases h with rfl | h
      · exact le_rfl
      · exact (ih h).trans (Nat.le_add_right _ 1)
  | join t₁ t₂ ih₁ ih₂ =>
      rcases h with rfl | h | h
      · exact le_rfl
      · have h₁ := ih₁ h; simp only [numNodes_join]; omega
      · have h₂ := ih₂ h; simp only [numNodes_join]; omega

theorem IsSubterm.numNodes_lt_of_ne {k : ℕ} {sub τ : ITDTerm k}
    (h : IsSubterm sub τ) (hne : sub ≠ τ) : numNodes sub < numNodes τ := by
  cases τ with
  | leaf => exact False.elim (hne h)
  | introVertex u t =>
      rcases h with rfl | h
      · exact False.elim (hne rfl)
      · exact Nat.lt_succ_of_le h.numNodes_le
  | forgetVertex u t =>
      rcases h with rfl | h
      · exact False.elim (hne rfl)
      · exact Nat.lt_succ_of_le h.numNodes_le
  | introEdge u v t =>
      rcases h with rfl | h
      · exact False.elim (hne rfl)
      · exact Nat.lt_succ_of_le h.numNodes_le
  | join t₁ t₂ =>
      rcases h with rfl | h | h
      · exact False.elim (hne rfl)
      · have := h.numNodes_le; have := numNodes_pos t₂; simp only [numNodes_join]; omega
      · have := h.numNodes_le; have := numNodes_pos t₁; simp only [numNodes_join]; omega

theorem IsSubterm.antisymm {k : ℕ} {t₁ t₂ : ITDTerm k}
    (h₁₂ : IsSubterm t₁ t₂) (h₂₁ : IsSubterm t₂ t₁) : t₁ = t₂ := by
  by_contra hne
  exact Nat.lt_irrefl _ ((h₁₂.numNodes_lt_of_ne hne).trans_le h₂₁.numNodes_le)

/-- Every subterm of a valid ITD is a valid ITD. -/
theorem IsSubterm.isValidITD {k : ℕ} {sub τ : ITDTerm k}
    (hsub : IsSubterm sub τ) (hval : IsValidITD τ) : IsValidITD sub := by
  induction τ with
  | leaf => subst hsub; exact hval
  | introVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact hval
      · exact ih hsub hval.2
  | forgetVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact hval
      · exact ih hsub hval.2
  | introEdge u v t ih =>
      rcases hsub with rfl | hsub
      · exact hval
      · exact ih hsub hval.2.2.2
  | join t₁ t₂ ih₁ ih₂ =>
      rcases hsub with rfl | hsub | hsub
      · exact hval
      · exact ih₁ hsub hval.2.1
      · exact ih₂ hsub hval.2.2

/-- At every subterm `sub` of `τ`, the witness-set size `(evalWitnesses C sub).card` is bounded by
`maxWitnessSetSize C τ`. -/
theorem card_evalWitnesses_le_maxWitnessSetSize_of_isSubterm {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) {sub τ : ITDTerm k} (hsub : IsSubterm sub τ) :
    (evalWitnesses C sub).card ≤ maxWitnessSetSize C τ := by
  induction τ with
  | leaf => subst hsub; exact le_rfl
  | introVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact le_max_left _ _
      · exact (ih hsub).trans (le_max_right _ _)
  | forgetVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact le_max_left _ _
      · exact (ih hsub).trans (le_max_right _ _)
  | introEdge u v t ih =>
      rcases hsub with rfl | hsub
      · exact le_max_left _ _
      · exact (ih hsub).trans (le_max_right _ _)
  | join t₁ t₂ ih₁ ih₂ =>
      rcases hsub with rfl | hsub | hsub
      · exact le_max_left _ _
      · exact (ih₁ hsub).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (ih₂ hsub).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Vertex count is monotonically non-decreasing along subterms of any valid ITD: if `sub` is a
subterm of a valid ITD `τ`, then `|V(sub)| ≤ |V(τ)|`. -/
theorem card_itdVert_le_of_isSubterm {k : ℕ} {sub τ : ITDTerm k}
    (hsub : IsSubterm sub τ) (hval : IsValidITD τ) :
    Fintype.card (ITDVert sub) ≤ Fintype.card (ITDVert τ) := by
  induction τ with
  | leaf => subst hsub; exact le_rfl
  | introVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact le_rfl
      · rw [card_itdVert_introVertex]
        exact (ih hsub hval.2).trans (Nat.le_add_right _ 1)
  | forgetVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact le_rfl
      · rw [card_itdVert_forgetVertex]; exact ih hsub hval.2
  | introEdge u v t ih =>
      rcases hsub with rfl | hsub
      · exact le_rfl
      · rw [card_itdVert_introEdge]; exact ih hsub hval.2.2.2
  | join t₁ t₂ ih₁ ih₂ =>
      rcases hval with ⟨hbag, hval₁, hval₂⟩
      rcases hsub with rfl | hsub | hsub
      · exact le_rfl
      · have h₁ := ih₁ hsub hval₁
        have hbag_le : (activeBag t₁).card ≤ Fintype.card (ITDVert t₂) := by
          rw [hbag]; exact card_activeBag_le_card_itdVert t₂
        rw [card_itdVert_join t₁ t₂ hbag]; omega
      · have h₂ := ih₂ hsub hval₂
        have hbag_le : (activeBag t₁).card ≤ Fintype.card (ITDVert t₁) :=
          card_activeBag_le_card_itdVert t₁
        rw [card_itdVert_join t₁ t₂ hbag]; omega

/-- Downward-closedness (subterm hereditary property) of a predicate `A` on valid $k$-instructive
tree decompositions: whenever `A τ` holds on a valid ITD `τ`, `A sub` also holds on every subterm
`sub` of `τ`. -/
def IsDownwardClosedOnITD {k : ℕ} (A : ITDTerm k → Prop) : Prop :=
  ∀ ⦃sub τ : ITDTerm k⦄, IsSubterm sub τ → IsValidITD τ → A τ → A sub

theorem isDownwardClosedOnITD_def {k : ℕ} (A : ITDTerm k → Prop) :
    IsDownwardClosedOnITD A =
      (∀ ⦃sub τ : ITDTerm k⦄, IsSubterm sub τ → IsValidITD τ → A τ → A sub) := rfl

/-- The vertex-count bound $|V(\tau)| \le N$ is downward-closed on valid ITDs. -/
theorem isDownwardClosedOnITD_card_itdVert_le {k : ℕ} (N : ℕ) :
    IsDownwardClosedOnITD (fun τ : ITDTerm k => Fintype.card (ITDVert τ) ≤ N) := by
  intro sub τ hsub hval hle
  exact (card_itdVert_le_of_isSubterm hsub hval).trans hle

/-- If `A` is downward-closed on valid ITDs and `¬A sub` holds at an intermediate subterm `sub` of
a valid ITD `τ`, then `¬A τ` holds and the implication `A τ → B τ` is vacuously satisfied. -/
theorem premise_pruning_vacuous_of_not_subterm {k : ℕ} {A B : ITDTerm k → Prop}
    (hA : IsDownwardClosedOnITD A) {sub τ : ITDTerm k}
    (hsub : IsSubterm sub τ) (hval : IsValidITD τ) (hnot : ¬A sub) :
    A τ → B τ :=
  fun hAτ => False.elim (hnot (hA hsub hval hAτ))

/-- Soundness and Refutational Completeness of Premise Pruning: when the premise `A` is
downward-closed on valid ITDs, verifying `A τ → B τ` over all valid ITDs `τ` is equivalent to
verifying `B τ` only on those valid ITDs `τ` whose subterms `sub` all satisfy `A sub`. -/
theorem premise_pruning_iff {k : ℕ} {A B : ITDTerm k → Prop}
    (hA : IsDownwardClosedOnITD A) :
    (∀ τ : ITDTerm k, IsValidITD τ → (A τ → B τ)) ↔
      (∀ τ : ITDTerm k, IsValidITD τ → (∀ sub, IsSubterm sub τ → A sub) → B τ) := by
  constructor
  · intro h τ hval hsub
    exact h τ hval (hsub τ (IsSubterm.refl τ))
  · intro h τ hval hAτ
    exact h τ hval (fun sub hsub => hA hsub hval hAτ)

/-- Refutational Counterexample Equivalence for Premise Pruning: when `A` is downward-closed on
valid ITDs, a counterexample to `A τ → B τ` exists if and only if a counterexample exists along an
unpruned branch where every subterm satisfies `A`. -/
theorem exists_counterexample_premise_pruning_iff {k : ℕ} {A B : ITDTerm k → Prop}
    (hA : IsDownwardClosedOnITD A) :
    (∃ τ : ITDTerm k, IsValidITD τ ∧ A τ ∧ ¬B τ) ↔
      (∃ τ : ITDTerm k, IsValidITD τ ∧ (∀ sub, IsSubterm sub τ → A sub) ∧ ¬B τ) := by
  constructor
  · rintro ⟨τ, hval, hAτ, hB⟩
    exact ⟨τ, hval, fun sub hsub => hA hsub hval hAτ, hB⟩
  · rintro ⟨τ, hval, hsub, hB⟩
    exact ⟨τ, hval, hsub τ (IsSubterm.refl τ), hB⟩

/-- Every subterm `sub` of an instruction tree `τ` embeds as a subgraph of `itdGraph τ` via an
injective graph homomorphism `itdGraph sub →g itdGraph τ`. -/
theorem IsSubterm.exists_injective_hom_itdGraph {k : ℕ} {sub τ : ITDTerm k}
    (hsub : IsSubterm sub τ) :
    ∃ f : itdGraph sub →g itdGraph τ, Function.Injective f := by
  induction τ with
  | leaf => subst hsub; exact ⟨SimpleGraph.Hom.id, Function.injective_id⟩
  | introVertex u t ih =>
      rcases hsub with rfl | hsub
      · exact ⟨SimpleGraph.Hom.id, Function.injective_id⟩
      · rcases ih hsub with ⟨f, hf⟩
        exact ⟨⟨Option.some ∘ f, fun h => ⟨_, _, rfl, rfl, f.map_rel h⟩⟩,
          (Option.some_injective _).comp hf⟩
  | forgetVertex _ _ ih =>
      rcases hsub with rfl | hsub
      · exact ⟨SimpleGraph.Hom.id, Function.injective_id⟩
      · rcases ih hsub with ⟨f, hf⟩; exact ⟨⟨f, fun h => f.map_rel h⟩, hf⟩
  | introEdge _ _ _ ih =>
      rcases hsub with rfl | hsub
      · exact ⟨SimpleGraph.Hom.id, Function.injective_id⟩
      · rcases ih hsub with ⟨f, hf⟩; exact ⟨⟨f, fun h => Or.inl (f.map_rel h)⟩, hf⟩
  | join t₁ t₂ ih₁ ih₂ =>
      rcases hsub with rfl | hsub | hsub
      · exact ⟨SimpleGraph.Hom.id, Function.injective_id⟩
      · rcases ih₁ hsub with ⟨f, hf⟩
        exact ⟨⟨inlJoin t₁ t₂ ∘ f, fun h => Or.inl ⟨_, _, rfl, rfl, f.map_rel h⟩⟩,
          (inlJoin_injective t₁ t₂).comp hf⟩
      · rcases ih₂ hsub with ⟨f, hf⟩
        exact ⟨⟨inrJoin t₁ t₂ ∘ f, fun h => Or.inr ⟨_, _, rfl, rfl, f.map_rel h⟩⟩,
          (inrJoin_injective t₁ t₂).comp hf⟩

/-- **Subgraph-Closed Premise Bridge**: any graph property `P` that is closed under subgraphs
(injective graph homomorphisms `H →g G`) induces a downward-closed ITD predicate
`IsDownwardClosedOnITD (fun τ => P (itdGraph τ))`. -/
theorem isDownwardClosedOnITD_of_subgraphClosed {k : ℕ}
    (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V} (f : H →g G),
      Function.Injective f → P G → P H) :
    IsDownwardClosedOnITD (fun τ : ITDTerm k => P (itdGraph τ)) := by
  intro sub τ hsub _ hPτ
  rcases hsub.exists_injective_hom_itdGraph with ⟨f, hf⟩
  exact hP f hf hPτ

end Papers.arxiv_2605_09732

end
