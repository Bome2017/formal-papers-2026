module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianqiang Li, Zhuowei Liu, "A Hard-Core
   Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation", arXiv:2607.21398,
   https://arxiv.org/abs/2607.21398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SoficMeanDimension.MetricComparison
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Shared Definitions for the Hard-Core Subshift and Homomorphic Sofic Approximations

This module defines the shared objects for formalizing Xianqiang Li and Zhuowei Liu's
*"A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation"*
(`arXiv:2607.21398v1`, `math.DS`):

1. Homomorphic sequential sofic approximations (`IsHomSoficApprox`) and their asymptotic-freeness
   characterization on infinite groups.
2. Finite action multigraphs $\mathcal{G}_\sigma$, independence (`IsActionGraphIndep`),
   independence numbers $\alpha(\mathcal{G}_\sigma)$ (`actionGraphIndepNum`), the asymptotic
   independence ratio $q_\Sigma$ (`indepRatioLimsup`), and Cayley graphs (`cayleySimpleGraph`).
3. The continuous-alphabet hard-core subshift $X_{\mathrm{hc}} \subseteq [0, 1]^{F_r}$
   (`hardCoreMulSubshift`, `HardCoreSubshift`) with its compact metrizable topology, continuous
   left-shift action $(h \cdot x)_g = x_{h^{-1} g}$, and root-coordinate continuous pseudometric
   $\rho_0(x, y) = \lvert x_e - y_e \rvert$ (`rootCoordPseudometric`).

## Main declarations

- `Papers.arxiv_2607_21398.IsHomSoficApprox`,
  `Papers.arxiv_2607_21398.isHomSoficApprox_of_infinite`,
  `Papers.arxiv_2607_21398.isHomSoficApprox_iff_fix`: homomorphic sofic approximations and
  fixed-point asymptotic-freeness criterion.
- `Papers.arxiv_2607_21398.actionGraphAdj`, `Papers.arxiv_2607_21398.actionGraphLoop`,
  `Papers.arxiv_2607_21398.actionGraphSimpleGraph`,
  `Papers.arxiv_2607_21398.IsActionGraphIndep`,
  `Papers.arxiv_2607_21398.actionGraphIndepNum`,
  `Papers.arxiv_2607_21398.indepRatioLiminf`,
  `Papers.arxiv_2607_21398.indepRatioLimsup`, `Papers.arxiv_2607_21398.cayleySimpleGraph`:
  action graphs, independence number, liminf/limsup independence ratios, and Cayley graphs.
- `Papers.arxiv_2607_21398.hardCoreMulSubshift`,
  `Papers.arxiv_2607_21398.HardCoreSubshift`,
  `Papers.arxiv_2607_21398.rootCoordPseudometric`,
  `Papers.arxiv_2607_21398.isContinuousPseudometricFn_rootCoordPseudometric`,
  `Papers.arxiv_2607_21398.isDynamicallyGenerating_rootCoordPseudometric`: hard-core subshift,
  compact metrizable continuous shift space, and dynamically generating root pseudometric.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.21398v1`):

- Section 1 (`eq:hardcore`, `thm:model-formula`): `hardCoreSet`, `hardCoreMulSubshift`,
  `HardCoreSubshift`, `indepRatioLimsup`, `rootCoordPseudometric`.
- Section 2.1 (`eq:sofic-free`): `IsHomSoficApprox`, `isHomSoficApprox_of_infinite`,
  `isHomSoficApprox_iff_fix`.
- Section 2.3 (Definitions of action graph and Cayley graph): `actionGraphAdj`,
  `actionGraphLoop`, `actionGraphSimpleGraph`, `IsActionGraphIndep`, `actionGraphIndepNum`,
  `cayleySimpleGraph`.
- Section 3.2: `isContinuousPseudometricFn_rootCoordPseudometric`,
  `isDynamicallyGenerating_rootCoordPseudometric`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2607_21398

/-! ### 1. Homomorphic sofic approximations -/

section HomSoficApprox

/-- A sequence of group homomorphisms `σ n : G →* Equiv.Perm (Fin (d n))` forms a *homomorphic
sofic approximation* of `G` if the underlying sequence of maps satisfies
`Group.IsSoficApproxSeq`. -/
def IsHomSoficApprox {G : Type*} [Group G] (d : ℕ → ℕ)
    (σ : ∀ n, G →* Equiv.Perm (Fin (d n))) : Prop :=
  Group.IsSoficApproxSeq d fun n g ↦ σ n g

theorem isHomSoficApprox_def {G : Type*} [Group G] (d : ℕ → ℕ)
    (σ : ∀ n, G →* Equiv.Perm (Fin (d n))) :
    IsHomSoficApprox d σ = Group.IsSoficApproxSeq d fun n g ↦ σ n g := by rfl

@[simp, grind =]
theorem isHomSoficApprox_iff {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} :
    IsHomSoficApprox d σ ↔ Group.IsSoficApproxSeq d fun n g ↦ σ n g := by exact Iff.rfl

theorem IsHomSoficApprox.pos {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} (hσ : IsHomSoficApprox d σ) (n : ℕ) : 0 < d n :=
  (isHomSoficApprox_iff.mp hσ).pos n

theorem IsHomSoficApprox.tendsto_deg {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} (hσ : IsHomSoficApprox d σ) :
    Tendsto d atTop atTop :=
  (isHomSoficApprox_iff.mp hσ).tendsto_deg

theorem IsHomSoficApprox.isSoficApproxSeq {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} (hσ : IsHomSoficApprox d σ) :
    Group.IsSoficApproxSeq d fun n g ↦ σ n g :=
  isHomSoficApprox_iff.mp hσ

theorem IsHomSoficApprox.tendsto_fix_div {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} (hσ : IsHomSoficApprox d σ) {g : G} (hg : g ≠ 1) :
    Tendsto (fun n ↦ (((Finset.univ.filter fun k : Fin (d n) ↦
      σ n g k = k).card : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0) := by
  have hsep := (Group.isSoficApproxSeq_iff.mp hσ.isSoficApproxSeq).2.2.1 hg
  have hlim : Tendsto (fun n ↦ 1 - (((Finset.univ.filter fun k : Fin (d n) ↦
      σ n g k ≠ σ n 1 k).card : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsep
  refine hlim.congr fun n ↦ ?_
  have hd0 : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hσ.pos n).ne'
  have hpart := Finset.card_filter_add_card_filter_not (fun k : Fin (d n) ↦ σ n g k ≠ σ n 1 k)
    (s := Finset.univ)
  have hpartR : ((Finset.univ.filter fun k : Fin (d n) ↦ σ n g k ≠ σ n 1 k).card : ℝ) +
      ((Finset.univ.filter fun k : Fin (d n) ↦ ¬ σ n g k ≠ σ n 1 k).card : ℝ) = (d n : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    exact_mod_cast hpart
  simp only [not_not, map_one, Equiv.Perm.coe_one, id_eq] at hpartR ⊢
  field_simp [hd0]
  linarith

/-- On an infinite group `G`, a sequence of homomorphisms `σ n : G →* Equiv.Perm (Fin (d n))`
with `0 < d n` is a homomorphic sofic approximation if and only if it is asymptotically free:
$\lvert \mathrm{Fix}(\sigma_n(g)) \rvert / d_n \to 0$ for every $g \ne 1$. -/
theorem isHomSoficApprox_iff_fix {G : Type*} [Group G] [Infinite G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} :
    IsHomSoficApprox d σ ↔
      (∀ n, 0 < d n) ∧ ∀ g : G, g ≠ 1 →
        Tendsto (fun n ↦ (((Finset.univ.filter fun k : Fin (d n) ↦
          σ n g k = k).card : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ⟨h.pos, fun _ hg ↦ h.tendsto_fix_div hg⟩, fun ⟨hd, hfix⟩ ↦ ?_⟩
  rw [isHomSoficApprox_iff]
  refine Group.isSoficApproxSeq_of_infinite hd (fun s t ↦ ?_) (fun s t hst ↦ ?_)
  · have heq : (fun n ↦ (((Finset.univ.filter fun k : Fin (d n) ↦
        σ n (s * t) k = (σ n s * σ n t) k).card : ℕ) : ℝ) / (d n : ℝ)) = fun _ ↦ 1 := by
      ext n
      have hdn0 : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd n).ne'
      simp [map_mul, div_self hdn0]
    rw [heq]
    exact tendsto_const_nhds
  · have hne : s⁻¹ * t ≠ 1 := fun h0 ↦ hst (eq_of_inv_mul_eq_one h0)
    have hlim : Tendsto (fun n ↦ 1 - (((Finset.univ.filter fun k : Fin (d n) ↦
        σ n (s⁻¹ * t) k = k).card : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hfix _ hne)
    refine hlim.congr fun n ↦ ?_
    have hd0 : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd n).ne'
    have hpart := Finset.card_filter_add_card_filter_not (fun k : Fin (d n) ↦ σ n s k ≠ σ n t k)
      (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hflt : (Finset.univ.filter fun k : Fin (d n) ↦ ¬ σ n s k ≠ σ n t k) =
        Finset.univ.filter fun k : Fin (d n) ↦ σ n (s⁻¹ * t) k = k := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, map_mul, map_inv,
        Equiv.Perm.mul_apply]
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
    have hcard : (Finset.univ.filter fun k : Fin (d n) ↦ σ n s k ≠ σ n t k).card +
        (Finset.univ.filter fun k : Fin (d n) ↦ σ n (s⁻¹ * t) k = k).card = d n := by
      rwa [← hflt]
    have hcardR : ((Finset.univ.filter fun k : Fin (d n) ↦ σ n s k ≠ σ n t k).card : ℝ) +
        ((Finset.univ.filter fun k : Fin (d n) ↦ σ n (s⁻¹ * t) k = k).card : ℝ) = (d n : ℝ) := by
      exact_mod_cast hcard
    field_simp [hd0]
    linarith

theorem isHomSoficApprox_of_infinite {G : Type*} [Group G] [Infinite G] {d : ℕ → ℕ}
    {σ : ∀ n, G →* Equiv.Perm (Fin (d n))} (hd : ∀ n, 0 < d n)
    (hfix : ∀ g : G, g ≠ 1 → Tendsto (fun n ↦ (((Finset.univ.filter fun k : Fin (d n) ↦
      σ n g k = k).card : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0)) :
    IsHomSoficApprox d σ :=
  isHomSoficApprox_iff_fix.mpr ⟨hd, hfix⟩

end HomSoficApprox

/-! ### 2. Action graphs, independence numbers, and Cayley graphs -/

section Graphs

/-- Two vertices `u, v : V` are joined by an edge in the action multigraph $\mathcal{G}_\sigma$
when some generator `s_j` satisfies `σ (FreeGroup.of j) u = v` or `σ (FreeGroup.of j) v = u`. -/
def actionGraphAdj {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V) (u v : V) : Prop :=
  ∃ j : Fin r, σ (FreeGroup.of j) u = v ∨ σ (FreeGroup.of j) v = u

theorem actionGraphAdj_def {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (u v : V) :
    actionGraphAdj σ u v =
      (∃ j : Fin r, σ (FreeGroup.of j) u = v ∨ σ (FreeGroup.of j) v = u) := by rfl

@[simp, grind =]
theorem actionGraphAdj_iff {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {u v : V} :
    actionGraphAdj σ u v ↔ ∃ j : Fin r, σ (FreeGroup.of j) u = v ∨ σ (FreeGroup.of j) v = u := by
  exact Iff.rfl

theorem actionGraphAdj_symm {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {u v : V} (h : actionGraphAdj σ u v) : actionGraphAdj σ v u := by
  rw [actionGraphAdj_iff] at h ⊢
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inr h⟩
  · exact ⟨j, Or.inl h⟩

/-- A vertex `v : V` carries a loop in the action multigraph $\mathcal{G}_\sigma$ when some
generator `s_j` fixes `v`. -/
def actionGraphLoop {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V) (v : V) : Prop :=
  ∃ j : Fin r, σ (FreeGroup.of j) v = v

theorem actionGraphLoop_def {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V) (v : V) :
    actionGraphLoop σ v = (∃ j : Fin r, σ (FreeGroup.of j) v = v) := by rfl

@[simp, grind =]
theorem actionGraphLoop_iff {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {v : V} :
    actionGraphLoop σ v ↔ ∃ j : Fin r, σ (FreeGroup.of j) v = v := by exact Iff.rfl

/-- Underlying simple graph of $\mathcal{G}_\sigma$ on `V` (suppressing loops and parallel
edges). -/
def actionGraphSimpleGraph {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ actionGraphAdj σ u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, actionGraphAdj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem actionGraphSimpleGraph_adj {r : ℕ} {V : Type*}
    {σ : FreeGroup (Fin r) →* Equiv.Perm V} {u v : V} :
    (actionGraphSimpleGraph σ).Adj u v ↔ u ≠ v ∧ actionGraphAdj σ u v := by exact Iff.rfl

/-- A subset `I ⊆ V` is independent in the action multigraph $\mathcal{G}_\sigma$ if it contains
no two endpoints of an edge and contains no looped vertex. -/
def IsActionGraphIndep {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) : Prop :=
  (∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ actionGraphAdj σ u v) ∧ (∀ ⦃v⦄, v ∈ I → ¬ actionGraphLoop σ v)

theorem isActionGraphIndep_def {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) :
    IsActionGraphIndep σ I =
      ((∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ actionGraphAdj σ u v) ∧
        (∀ ⦃v⦄, v ∈ I → ¬ actionGraphLoop σ v)) := by rfl

theorem isActionGraphIndep_iff {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {I : Set V} :
    IsActionGraphIndep σ I ↔ ∀ u ∈ I, ∀ v ∈ I, ∀ j : Fin r, σ (FreeGroup.of j) u ≠ v := by
  rw [isActionGraphIndep_def]
  constructor
  · intro ⟨hadj, _⟩ u hu v hv j h
    exact hadj hu hv (actionGraphAdj_iff.mpr ⟨j, Or.inl h⟩)
  · intro h
    refine ⟨fun u hu v hv hadj ↦ ?_, fun v hv hloop ↦ ?_⟩
    · rcases actionGraphAdj_iff.mp hadj with ⟨j, hj | hj⟩
      · exact h u hu v hv j hj
      · exact h v hv u hu j hj
    · obtain ⟨j, hj⟩ := actionGraphLoop_iff.mp hloop
      exact h v hv v hv j hj

theorem isActionGraphIndep_iff_inv {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {I : Set V} :
    IsActionGraphIndep σ I ↔ ∀ u ∈ I, ∀ v ∈ I, ∀ j : Fin r, σ (FreeGroup.of j)⁻¹ u ≠ v := by
  rw [isActionGraphIndep_iff]
  constructor
  · intro h u hu v hv j heq
    apply h v hv u hu j
    rw [← heq, map_inv, Equiv.Perm.inv_def]
    simp
  · intro h u hu v hv j heq
    apply h v hv u hu j
    rw [← heq, map_inv, Equiv.Perm.inv_def]
    simp

theorem isActionGraphIndep_iff_disjoint_image {r : ℕ} {V : Type*} [DecidableEq V]
    {σ : FreeGroup (Fin r) →* Equiv.Perm V} {I : Finset V} :
    IsActionGraphIndep σ (I : Set V) ↔
      ∀ j : Fin r, Disjoint (I.image (σ (FreeGroup.of j))) I := by
  rw [isActionGraphIndep_iff]
  constructor
  · intro h j
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨u, hu, rfl⟩
    exact h u hu _ hv2 j rfl
  · intro h u hu v hv j heq
    have hv1 : v ∈ I.image (σ (FreeGroup.of j)) := Finset.mem_image.mpr ⟨u, hu, heq⟩
    exact Finset.disjoint_left.mp (h j) hv1 hv

theorem isActionGraphIndep_iff_simpleGraph {r : ℕ} {V : Type*}
    {σ : FreeGroup (Fin r) →* Equiv.Perm V} {I : Set V} :
    IsActionGraphIndep σ I ↔
      (actionGraphSimpleGraph σ).IsIndepSet I ∧ ∀ v ∈ I, ¬ actionGraphLoop σ v := by
  rw [isActionGraphIndep_def]
  refine ⟨fun ⟨hadj, hloop⟩ ↦ ⟨fun u hu v hv _ ↦ ?_, hloop⟩, fun ⟨hind, hloop⟩ ↦ ⟨?_, hloop⟩⟩
  · intro hsg
    exact hadj hu hv (actionGraphSimpleGraph_adj.mp hsg).2
  · intro u hu v hv hadj
    rcases eq_or_ne u v with rfl | hne
    · obtain ⟨j, hj | hj⟩ := actionGraphAdj_iff.mp hadj <;>
        exact hloop u hu (actionGraphLoop_iff.mpr ⟨j, hj⟩)
    · exact hind hu hv hne (actionGraphSimpleGraph_adj.mpr ⟨hne, hadj⟩)

@[simp]
theorem isActionGraphIndep_empty {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    IsActionGraphIndep σ (∅ : Set V) :=
  isActionGraphIndep_iff.mpr fun _ h ↦ False.elim h

theorem IsActionGraphIndep.subset {r : ℕ} {V : Type*} {σ : FreeGroup (Fin r) →* Equiv.Perm V}
    {I J : Set V} (hJ : IsActionGraphIndep σ J) (hIJ : I ⊆ J) : IsActionGraphIndep σ I :=
  isActionGraphIndep_iff.mpr fun _ hu _ hv ↦ isActionGraphIndep_iff.mp hJ _ (hIJ hu) _ (hIJ hv)

/-- Independence number $\alpha(\mathcal{G}_\sigma)$ of the action multigraph $\mathcal{G}_\sigma$:
the maximum cardinality of an independent subset of `V`. -/
noncomputable def actionGraphIndepNum {r : ℕ} {V : Type*}
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ I.card = k}

theorem actionGraphIndepNum_def {r : ℕ} {V : Type*}
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    actionGraphIndepNum σ =
      sSup {k : ℕ | ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ I.card = k} := by rfl

private theorem actionGraphIndepNum_set_nonempty {r : ℕ} {V : Type*}
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    {k : ℕ | ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ I.card = k}.Nonempty :=
  ⟨0, ∅, by simp⟩

private theorem actionGraphIndepNum_set_bddAbove {r : ℕ} {V : Type*} [Finite V]
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    BddAbove {k : ℕ | ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ I.card = k} := by
  let : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨I, _, h⟩ ↦ h ▸ I.card_le_univ⟩

theorem exists_isActionGraphIndep_card_eq_indepNum {r : ℕ} {V : Type*} [Finite V]
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ I.card = actionGraphIndepNum σ :=
  Nat.sSup_mem (actionGraphIndepNum_set_nonempty σ) (actionGraphIndepNum_set_bddAbove σ)

theorem IsActionGraphIndep.card_le_indepNum {r : ℕ} {V : Type*} [Finite V]
    {σ : FreeGroup (Fin r) →* Equiv.Perm V} {I : Finset V}
    (hI : IsActionGraphIndep σ (I : Set V)) : I.card ≤ actionGraphIndepNum σ :=
  le_csSup (actionGraphIndepNum_set_bddAbove σ) ⟨I, hI, rfl⟩

theorem le_actionGraphIndepNum_iff {r : ℕ} {V : Type*} [Finite V]
    {σ : FreeGroup (Fin r) →* Equiv.Perm V} {k : ℕ} :
    k ≤ actionGraphIndepNum σ ↔ ∃ I : Finset V, IsActionGraphIndep σ (I : Set V) ∧ k ≤ I.card := by
  constructor
  · intro hk
    obtain ⟨I, hI, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum σ
    exact ⟨I, hI, hcard.symm ▸ hk⟩
  · rintro ⟨I, hI, hk⟩
    exact hk.trans hI.card_le_indepNum

theorem actionGraphIndepNum_le_card {r : ℕ} {V : Type*} [Fintype V]
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) : actionGraphIndepNum σ ≤ Fintype.card V := by
  obtain ⟨I, _, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum σ
  rw [← hcard]
  exact I.card_le_univ

theorem actionGraphIndepNum_eq_simpleGraph_indepNum {r : ℕ} {V : Type*} [Finite V]
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    actionGraphIndepNum σ =
      ((actionGraphSimpleGraph σ).induce {v : V | ¬ actionGraphLoop σ v}).indepNum := by
  classical
  let L : Set V := {v : V | ¬ actionGraphLoop σ v}
  let H := (actionGraphSimpleGraph σ).induce L
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum σ
    rw [← hcard]
    have hIL : ∀ v ∈ I, v ∈ L := fun v hv ↦ (isActionGraphIndep_iff_simpleGraph.mp hI).2 v hv
    let J : Finset L := I.attach.map
      ⟨fun v : ↥I ↦ (⟨v.1, hIL v.1 v.2⟩ : L),
        fun _ _ h ↦ Subtype.ext (congrArg (fun p : L ↦ p.1) h)⟩
    have hJ_ind : H.IsIndepSet (J : Set L) := by
      intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := hx
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := hy
      exact (isActionGraphIndep_iff_simpleGraph.mp hI).1 hu hv
        (fun huv ↦ hne (Subtype.ext huv)) hadj
    have hJ_card : J.card = I.card := by simp [J]
    rw [← hJ_card]
    exact hJ_ind.card_le_indepNum
  · obtain ⟨J, hJ⟩ := H.maximumIndepSet_exists
    rw [← H.maximumIndepSet_card_eq_indepNum J hJ]
    let I : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_ind : IsActionGraphIndep σ (I : Set V) := by
      rw [isActionGraphIndep_iff_simpleGraph]
      refine ⟨fun u hu v hv hne hadj ↦ ?_, fun v hv ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_map] at hu hv
        obtain ⟨⟨u', huL⟩, huJ, rfl⟩ := hu
        obtain ⟨⟨v', hvL⟩, hvJ, rfl⟩ := hv
        exact hJ.isIndepSet huJ hvJ (fun heq ↦ hne (congrArg Subtype.val heq)) hadj
      · rw [Finset.mem_coe, Finset.mem_map] at hv
        obtain ⟨⟨v', hvL⟩, _, rfl⟩ := hv
        exact hvL
    have hI_card : I.card = J.card := by simp [I]
    rw [← hI_card]
    exact hI_ind.card_le_indepNum

theorem actionGraphIndepNum_permCongr {r : ℕ} {V W : Type*} [Finite V] [Finite W]
    (e : V ≃ W) (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    actionGraphIndepNum (MonoidHom.comp (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W) σ) =
      actionGraphIndepNum σ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum
      (MonoidHom.comp (e.permCongrHom : Equiv.Perm V →* Equiv.Perm W) σ)
    rw [← hcard, ← Finset.card_map e.symm.toEmbedding (s := I)]
    refine IsActionGraphIndep.card_le_indepNum (isActionGraphIndep_iff.mpr fun u hu v hv j heq ↦ ?_)
    rw [Finset.coe_map, Set.mem_image] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    apply isActionGraphIndep_iff.mp hI u' hu' v' hv' j
    change σ (FreeGroup.of j) (e.symm u') = e.symm v' at heq
    change e (σ (FreeGroup.of j) (e.symm u')) = v'
    rw [heq, e.apply_symm_apply]
  · obtain ⟨I, hI, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum σ
    rw [← hcard, ← Finset.card_map e.toEmbedding (s := I)]
    refine IsActionGraphIndep.card_le_indepNum (isActionGraphIndep_iff.mpr fun u hu v hv j heq ↦ ?_)
    rw [Finset.coe_map, Set.mem_image] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    apply isActionGraphIndep_iff.mp hI u' hu' v' hv' j
    apply e.injective
    simpa [Equiv.permCongr_apply] using heq

/-- Asymptotic independence ratio
$q_\Sigma = \limsup_{n \to \infty} \alpha(\mathcal{G}_{\sigma_n}) / \lvert V_n \rvert$. -/
noncomputable def indepRatioLimsup {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) : ℝ :=
  Filter.limsup (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) atTop

theorem indepRatioLimsup_def {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    indepRatioLimsup d σ =
      Filter.limsup (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) atTop := by rfl

private theorem indepRatio_bddBelow {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ by positivity

private theorem indepRatio_bddAbove {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) := by
  refine ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ ?_)⟩
  rcases Nat.eq_zero_or_pos (d n) with hd0 | hdpos
  · simp [hd0]
  · rw [div_le_one (Nat.cast_pos.mpr hdpos)]
    exact_mod_cast (actionGraphIndepNum_le_card (σ n)).trans_eq (Fintype.card_fin (d n))

theorem indepRatioLimsup_nonneg {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    0 ≤ indepRatioLimsup d σ := by
  rw [indepRatioLimsup_def]
  exact Filter.le_limsup_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun _ ↦ by positivity)) (indepRatio_bddAbove d σ)

theorem indepRatioLimsup_le_one {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    indepRatioLimsup d σ ≤ 1 := by
  rw [indepRatioLimsup_def]
  refine Filter.limsup_le_of_le (indepRatio_bddBelow d σ) (Eventually.of_forall fun n : ℕ ↦ ?_)
  rcases Nat.eq_zero_or_pos (d n) with hd0 | hdpos
  · simp [hd0]
  · rw [div_le_one (Nat.cast_pos.mpr hdpos)]
    exact_mod_cast (actionGraphIndepNum_le_card (σ n)).trans_eq (Fintype.card_fin (d n))

/-- Lower asymptotic independence ratio
$\liminf_{n \to \infty} \alpha(\mathcal{G}_{\sigma_n}) / \lvert V_n \rvert$. -/
noncomputable def indepRatioLiminf {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) : ℝ :=
  Filter.liminf (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) atTop

theorem indepRatioLiminf_def {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    indepRatioLiminf d σ =
      Filter.liminf (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) atTop := by rfl

private theorem indepRatio_bddUnder_ge {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ by positivity)⟩

theorem indepRatioLiminf_le_indepRatioLimsup {r : ℕ} (d : ℕ → ℕ)
    (σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))) :
    indepRatioLiminf d σ ≤ indepRatioLimsup d σ := by
  rw [indepRatioLiminf_def, indepRatioLimsup_def]
  exact Filter.liminf_le_limsup (indepRatio_bddAbove d σ) (indepRatio_bddUnder_ge d σ)

/-- The Cayley graph $\mathrm{Cay}(G, S)$ on vertex set `G` with undirected edges
$\{\{g, gs\} : g \in G,\, s \in (S \cup S^{-1}) \setminus \{e\}\}$. -/
def cayleySimpleGraph {G : Type*} [Group G] (S : Set G) : SimpleGraph G where
  Adj g h := g ≠ h ∧ ∃ s : G, (s ∈ S ∨ s⁻¹ ∈ S) ∧ g * s = h
  symm := ⟨fun _ _ ⟨hne, s, hs, heq⟩ ↦
    ⟨hne.symm, s⁻¹, by rwa [inv_inv, or_comm], by rw [← heq, mul_inv_cancel_right]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem cayleySimpleGraph_adj {G : Type*} [Group G] {S : Set G} {g h : G} :
    (cayleySimpleGraph S).Adj g h ↔
      g ≠ h ∧ ∃ s : G, (s ∈ S ∨ s⁻¹ ∈ S) ∧ g * s = h := by exact Iff.rfl

theorem cayleySimpleGraph_freeGroupGenerators {r : ℕ} {g h : FreeGroup (Fin r)} :
    (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj g h ↔
      ∃ j : Fin r, h = g * FreeGroup.of j ∨ h = g * (FreeGroup.of j)⁻¹ := by
  rw [cayleySimpleGraph_adj]
  constructor
  · rintro ⟨_, s, (⟨j, rfl⟩ | ⟨j, hj⟩), rfl⟩
    · exact ⟨j, Or.inl rfl⟩
    · have hs : s = (FreeGroup.of j)⁻¹ := inv_eq_iff_eq_inv.mp hj.symm
      exact ⟨j, Or.inr (by rw [hs])⟩
  · rintro ⟨j, rfl | rfl⟩
    · refine ⟨fun h ↦ FreeGroup.of_ne_one j (mul_left_cancel (a := g) (by simpa using h.symm)),
        FreeGroup.of j, Or.inl ⟨j, rfl⟩, rfl⟩
    · refine ⟨fun h ↦ FreeGroup.of_ne_one j (inv_injective (mul_left_cancel (a := g)
        (by simpa using h.symm))), (FreeGroup.of j)⁻¹, Or.inr ⟨j, by rw [inv_inv]⟩, rfl⟩

end Graphs

/-! ### 3. The hard-core subshift and root-coordinate pseudometric -/

section HardCoreSubshift

/-- Set of configurations `x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1` satisfying the hard-core
constraint $x_g \cdot x_{g s_j} = 0$ for all $g \in F_r$ and $j \in \mathrm{Fin}\,r$. -/
def hardCoreSet (r : ℕ) : Set (FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1) :=
  {x | ∀ (g : FreeGroup (Fin r)) (j : Fin r), (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0}

theorem hardCoreSet_def (r : ℕ) :
    hardCoreSet r = {x | ∀ (g : FreeGroup (Fin r)) (j : Fin r),
      (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0} := by rfl

@[simp, grind =]
theorem mem_hardCoreSet_iff {r : ℕ} {x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1} :
    x ∈ hardCoreSet r ↔
      ∀ (g : FreeGroup (Fin r)) (j : Fin r), (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0 := by
  rw [hardCoreSet_def]
  exact Iff.rfl

theorem isClosed_hardCoreSet (r : ℕ) : IsClosed (hardCoreSet r) := by
  have heq : hardCoreSet r = ⋂ (g : FreeGroup (Fin r)) (j : Fin r),
      {x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1 |
        (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun g ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
  exact (continuous_subtype_val.comp (continuous_apply g)).mul
    (continuous_subtype_val.comp (continuous_apply (g * FreeGroup.of j)))

/-- The hard-core subshift $X_{\mathrm{hc}} \subseteq [0, 1]^{F_r}$ as a `MulSubshift`. -/
noncomputable def hardCoreMulSubshift (r : ℕ) :
    SymbolicDynamics.FullShift.MulSubshift (Set.Icc (0 : ℝ) 1) (FreeGroup (Fin r)) where
  carrier := hardCoreSet r
  isClosed := isClosed_hardCoreSet r
  mapsTo h x hx g j := by
    simpa [SymbolicDynamics.FullShift.mulShift_apply, mul_assoc] using
      (mem_hardCoreSet_iff.mp hx) (h * g) j

theorem hardCoreMulSubshift_def (r : ℕ) :
    (hardCoreMulSubshift r : Set (FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1)) =
      hardCoreSet r := by rfl

@[simp, grind =]
theorem mem_hardCoreMulSubshift_iff {r : ℕ} {x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1} :
    x ∈ hardCoreMulSubshift r ↔
      ∀ (g : FreeGroup (Fin r)) (j : Fin r), (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0 := by
  change x ∈ (hardCoreMulSubshift r : Set (FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1)) ↔ _
  rw [hardCoreMulSubshift_def, mem_hardCoreSet_iff]

/-- Points of the hard-core subshift $X_{\mathrm{hc}} \subseteq [0, 1]^{F_r}$ equipped with the
left shift action $(h \cdot x)_g = x_{h^{-1} g}$ and the subspace product topology. -/
@[ext]
structure HardCoreSubshift (r : ℕ) : Type where
  /-- Underlying element of `hardCoreMulSubshift r`. -/
  toMulSubshift : ↥(hardCoreMulSubshift r)

/-- Value of a configuration `x : HardCoreSubshift r` at group element `g : FreeGroup (Fin r)`. -/
def HardCoreSubshift.coord {r : ℕ} (x : HardCoreSubshift r) (g : FreeGroup (Fin r)) :
    Set.Icc (0 : ℝ) 1 :=
  x.toMulSubshift.1 g

theorem HardCoreSubshift.coord_def {r : ℕ} (x : HardCoreSubshift r) (g : FreeGroup (Fin r)) :
    x.coord g = x.toMulSubshift.1 g := by rfl

@[ext]
theorem HardCoreSubshift.ext_coord {r : ℕ} {x y : HardCoreSubshift r}
    (h : ∀ g, x.coord g = y.coord g) : x = y := by
  apply HardCoreSubshift.ext
  apply Subtype.ext
  exact funext fun g ↦ (HardCoreSubshift.coord_def x g).symm.trans
    ((h g).trans (HardCoreSubshift.coord_def y g))

/-- Constructor for `HardCoreSubshift r` from a configuration `x : FreeGroup (Fin r) → [0, 1]`
satisfying the hard-core constraint. -/
def HardCoreSubshift.mkOfFn {r : ℕ} (x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1)
    (hx : ∀ (g : FreeGroup (Fin r)) (j : Fin r), (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0) :
    HardCoreSubshift r :=
  ⟨⟨x, mem_hardCoreMulSubshift_iff.mpr hx⟩⟩

@[simp, grind =]
theorem HardCoreSubshift.mkOfFn_coord {r : ℕ} (x : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1)
    (hx : ∀ (g : FreeGroup (Fin r)) (j : Fin r), (x g : ℝ) * (x (g * FreeGroup.of j) : ℝ) = 0)
    (g : FreeGroup (Fin r)) :
    (HardCoreSubshift.mkOfFn x hx).coord g = x g := by rfl

theorem HardCoreSubshift.hardCore {r : ℕ} (x : HardCoreSubshift r) (g : FreeGroup (Fin r))
    (j : Fin r) : (x.coord g : ℝ) * (x.coord (g * FreeGroup.of j) : ℝ) = 0 :=
  (mem_hardCoreMulSubshift_iff.mp x.toMulSubshift.2) g j

theorem HardCoreSubshift.hardCore_inv {r : ℕ} (x : HardCoreSubshift r) (g : FreeGroup (Fin r))
    (j : Fin r) : (x.coord g : ℝ) * (x.coord (g * (FreeGroup.of j)⁻¹) : ℝ) = 0 := by
  have h := x.hardCore (g * (FreeGroup.of j)⁻¹) j
  rw [mul_assoc, inv_mul_cancel, mul_one, mul_comm] at h
  exact h

instance (r : ℕ) : TopologicalSpace (HardCoreSubshift r) :=
  TopologicalSpace.induced HardCoreSubshift.toMulSubshift inferInstance

/-- Homeomorphism between `HardCoreSubshift r` and `↥(hardCoreMulSubshift r)`. -/
def hardCoreHomeomorph (r : ℕ) : HardCoreSubshift r ≃ₜ ↥(hardCoreMulSubshift r) where
  toFun := HardCoreSubshift.toMulSubshift
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
theorem hardCoreHomeomorph_apply {r : ℕ} (x : HardCoreSubshift r) :
    hardCoreHomeomorph r x = x.toMulSubshift := by rfl

theorem continuous_hardCore_coord {r : ℕ} (g : FreeGroup (Fin r)) :
    Continuous fun x : HardCoreSubshift r ↦ x.coord g := by
  have heq : (fun x : HardCoreSubshift r ↦ x.coord g) =
      fun x : HardCoreSubshift r ↦ (hardCoreHomeomorph r x).1 g := by
    ext x; simp [HardCoreSubshift.coord_def]
  rw [heq]
  exact (continuous_apply g).comp (continuous_subtype_val.comp (hardCoreHomeomorph r).continuous)

theorem continuous_hardCore_coord_val {r : ℕ} (g : FreeGroup (Fin r)) :
    Continuous fun x : HardCoreSubshift r ↦ (x.coord g : ℝ) :=
  continuous_subtype_val.comp (continuous_hardCore_coord g)

theorem continuous_iff_hardCore_coord {Y : Type*} [TopologicalSpace Y] {r : ℕ}
    {f : Y → HardCoreSubshift r} :
    Continuous f ↔ ∀ g : FreeGroup (Fin r), Continuous fun y ↦ (f y).coord g := by
  constructor
  · intro hf g
    exact (continuous_hardCore_coord g).comp hf
  · intro hcoord
    rw [(hardCoreHomeomorph r).isEmbedding.continuous_iff]
    exact (continuous_pi fun g ↦ by simpa [HardCoreSubshift.coord_def] using hcoord g).subtype_mk _

instance (r : ℕ) : CompactSpace (HardCoreSubshift r) :=
  (hardCoreHomeomorph r).symm.compactSpace

instance (r : ℕ) : T2Space (HardCoreSubshift r) :=
  (hardCoreHomeomorph r).isEmbedding.t2Space

instance (r : ℕ) : TopologicalSpace.MetrizableSpace (HardCoreSubshift r) := by
  have : Countable (FreeGroup (Fin r)) := Function.Injective.countable FreeGroup.toWord_injective
  let : Encodable (FreeGroup (Fin r)) := Encodable.ofCountable (FreeGroup (Fin r))
  let : MetricSpace (FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1) :=
    PiCountable.metricSpace (ι := FreeGroup (Fin r)) (F := fun _ ↦ Set.Icc (0 : ℝ) 1)
  exact (hardCoreHomeomorph r).isEmbedding.metrizableSpace

/-- The all-zero configuration `0 ∈ HardCoreSubshift r`. -/
def HardCoreSubshift.zero (r : ℕ) : HardCoreSubshift r :=
  HardCoreSubshift.mkOfFn (fun _ ↦ ⟨0, le_rfl, zero_le_one⟩) (fun _ _ ↦ by simp)

@[simp, grind =]
theorem HardCoreSubshift.zero_coord {r : ℕ} (g : FreeGroup (Fin r)) :
    (HardCoreSubshift.zero r).coord g = ⟨0, le_rfl, zero_le_one⟩ := by rfl

instance (r : ℕ) : Inhabited (HardCoreSubshift r) := ⟨HardCoreSubshift.zero r⟩

instance (r : ℕ) : MulAction (FreeGroup (Fin r)) (HardCoreSubshift r) where
  smul h x := ⟨⟨SymbolicDynamics.FullShift.mulShift h⁻¹ x.toMulSubshift.1,
    (hardCoreMulSubshift r).mapsTo h⁻¹ x.toMulSubshift.2⟩⟩
  one_smul x := HardCoreSubshift.ext_coord fun g ↦ by
    change x.toMulSubshift.1 ((1 : FreeGroup (Fin r))⁻¹ * g) = x.toMulSubshift.1 g
    simp
  mul_smul h₁ h₂ x := HardCoreSubshift.ext_coord fun g ↦ by
    change x.toMulSubshift.1 ((h₁ * h₂)⁻¹ * g) = x.toMulSubshift.1 (h₂⁻¹ * (h₁⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

@[simp, grind =]
theorem HardCoreSubshift.smul_coord {r : ℕ} (h : FreeGroup (Fin r)) (x : HardCoreSubshift r)
    (g : FreeGroup (Fin r)) : (h • x).coord g = x.coord (h⁻¹ * g) := by rfl

instance (r : ℕ) : ContinuousConstSMul (FreeGroup (Fin r)) (HardCoreSubshift r) where
  continuous_const_smul h := continuous_iff_hardCore_coord.mpr fun g ↦ by
    simpa [HardCoreSubshift.smul_coord] using continuous_hardCore_coord (h⁻¹ * g)

/-- The root-coordinate continuous pseudometric $\rho_0(x, y) = \lvert x_e - y_e \rvert$ on
`HardCoreSubshift r`. -/
def rootCoordPseudometric (r : ℕ) (x y : HardCoreSubshift r) : ℝ :=
  |(x.coord 1 : ℝ) - (y.coord 1 : ℝ)|

theorem rootCoordPseudometric_def (r : ℕ) (x y : HardCoreSubshift r) :
    rootCoordPseudometric r x y = |(x.coord 1 : ℝ) - (y.coord 1 : ℝ)| := by rfl

@[simp, grind =]
theorem rootCoordPseudometric_apply (r : ℕ) (x y : HardCoreSubshift r) :
    rootCoordPseudometric r x y = |(x.coord 1 : ℝ) - (y.coord 1 : ℝ)| := by rfl

theorem isContinuousPseudometricFn_rootCoordPseudometric (r : ℕ) :
    TopologicalSpace.IsContinuousPseudometricFn (rootCoordPseudometric r) where
  nonneg x y := abs_nonneg _
  dist_self x := by simp
  dist_comm x y := abs_sub_comm _ _
  dist_triangle x y z := abs_sub_le _ _ _
  continuous := by
    have hc1 : Continuous fun p : HardCoreSubshift r × HardCoreSubshift r ↦ (p.1.coord 1 : ℝ) :=
      (continuous_hardCore_coord_val 1).comp continuous_fst
    have hc2 : Continuous fun p : HardCoreSubshift r × HardCoreSubshift r ↦ (p.2.coord 1 : ℝ) :=
      (continuous_hardCore_coord_val 1).comp continuous_snd
    rw [show (fun p : HardCoreSubshift r × HardCoreSubshift r ↦
        rootCoordPseudometric r p.1 p.2) = fun p ↦ |(p.1.coord 1 : ℝ) - (p.2.coord 1 : ℝ)| from
      funext fun p ↦ rootCoordPseudometric_apply r p.1 p.2]
    exact (hc1.sub hc2).abs

theorem isDynamicallyGenerating_rootCoordPseudometric (r : ℕ) :
    Dynamics.IsDynamicallyGenerating (FreeGroup (Fin r)) (rootCoordPseudometric r) := by
  rw [Dynamics.isDynamicallyGenerating_iff]
  intro x y hne
  have hcoord : ∃ g : FreeGroup (Fin r), x.coord g ≠ y.coord g := by
    by_contra! hall
    exact hne (HardCoreSubshift.ext_coord hall)
  obtain ⟨g, hg⟩ := hcoord
  refine ⟨g⁻¹, ?_⟩
  rw [rootCoordPseudometric_apply, HardCoreSubshift.smul_coord, HardCoreSubshift.smul_coord,
    inv_inv, mul_one, abs_pos, sub_ne_zero]
  exact fun hval ↦ hg (Subtype.ext hval)

end HardCoreSubshift

end Papers.arxiv_2607_21398
