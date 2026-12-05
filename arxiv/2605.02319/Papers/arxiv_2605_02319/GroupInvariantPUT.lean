module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2605_02319.PUTReductions

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

/-!
# Group-Invariant Maximal LDP Channels, Transitive PUT, and Subset Selection

Geometric characterization of $G$-invariant Blackwell-maximal $\varepsilon$-LDP channels via the
$G$-invariant maximal LDP polytope $\mathcal{S}_{X, \varepsilon}^G$, exact closed-form orbit
mechanisms under transitive group actions, and the subset selection mechanism under symmetric-group
invariance for `arXiv:2605.02319v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.02319».actProperSubset`, `Papers.«arxiv-2605.02319».IsGInvariantWeight`,
  `Papers.«arxiv-2605.02319».InputOrbit`, `Papers.«arxiv-2605.02319».ProperSubsetOrbit`,
  `Papers.«arxiv-2605.02319».ProperSubsetOrbitMem`, `Papers.«arxiv-2605.02319».orbitCard`,
  `Papers.«arxiv-2605.02319».orbitIncidenceCount`, `Papers.«arxiv-2605.02319».orbitStaircaseWeight`,
  `Papers.«arxiv-2605.02319».gInvMaxLDPPolytopeSet`, `Papers.«arxiv-2605.02319».GInvMaxLDPPolytope`,
  `Papers.«arxiv-2605.02319».orbitStaircaseBlock`,
  `Papers.«arxiv-2605.02319».gInvExtremalLDPChannel`,
  `Papers.«arxiv-2605.02319».GInvMaxLDPQuotient`,
  `Papers.«arxiv-2605.02319».gInvExtremalLDPEquiv`,
  `Papers.«arxiv-2605.02319».sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope`:
  the $G$-invariant maximal LDP polytope $\mathcal{S}_{X, \varepsilon}^G$, bijection with
  $\max^G(\mathcal{Q}_{X, \varepsilon}) / {\sim}$, and $G$-invariant polytope PUT reduction.
- `Papers.«arxiv-2605.02319».orbitSubsetSize`,
  `Papers.«arxiv-2605.02319».orbitStaircaseWeight_eq_of_isPretransitive`,
  `Papers.«arxiv-2605.02319».transitiveOrbitWeight`,
  `Papers.«arxiv-2605.02319».orbitStaircaseChannel`,
  `Papers.«arxiv-2605.02319».exists_orbitStaircaseChannel_eq_sInf`,
  `Papers.«arxiv-2605.02319».sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel`:
  closed-form characterization of optimal PUT under transitive group actions and concavity.
- `Papers.«arxiv-2605.02319».subsetSelectionWeight`,
  `Papers.«arxiv-2605.02319».subsetSelectionChannel`,
  `Papers.«arxiv-2605.02319».perm_sInf_epsLDPChannels_eq_subsetSelection`:
  optimality of the subset selection mechanism under $\mathrm{Sym}(X)$-invariance.
- `Papers.«arxiv-2605.02319».nonvacuity_groupInvariantPUT`:
  unconditional non-degenerate joint-hypothesis witness on `Fin 3` with non-abelian
  `Equiv.Perm (Fin 3)` symmetry and $\varepsilon = 1$.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`):

- Section III-C (`\label{sec:G_inv}`), Definitions 13–14 (`\label{def:G_inv_poly}`,
  `\label{eq:G_inv_poly}`, `\label{eq:G_inv_r_v}`, `\label{eq:G_inv_extremal_LDP_ch}`),
  Theorem 11 (`\label{thm:G_inv_poly}`), and Eq. `\label{eq:suff_G_inv_max_red}`:
  `actProperSubset`, `IsGInvariantWeight`, `InputOrbit`, `ProperSubsetOrbit`,
  `ProperSubsetOrbitMem`, `orbitCard`, `orbitIncidenceCount`, `orbitStaircaseWeight`,
  `orbitStaircaseWeight_mk_eq_sum`, `gInvMaxLDPPolytopeSet`, `GInvMaxLDPPolytope`,
  `orbitStaircaseBlock`, `gInvExtremalLDPChannel`, `gInvExtremalLDPChannel_mem_gInvMaxLDPChannels`,
  `gInvMaxLDPSetoid`, `GInvMaxLDPQuotient`, `existsUnique_gInvMaxLDPPolytope_blackwellEquiv`,
  `gInvExtremalLDPEquiv`, `sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope`.
- Corollary 12 (`\label{cor:PUT_transitive}`, `\label{eq:PUT_transitive}`) and Appendix A-C
  (`\label{sec:PUT_transitive}`): `orbitSubsetSize`, `orbitSubsetSize_mk`,
  `one_le_orbitSubsetSize`, `orbitSubsetSize_lt_card`, `orbitStaircaseWeight_eq_of_isPretransitive`,
  `transitiveOrbitWeight`, `orbitStaircaseChannel`, `orbitStaircaseChannel_isEpsLDP`,
  `orbitStaircaseChannel_mem_gInvMaxLDPChannels`, `exists_orbitStaircaseChannel_eq_sInf`,
  `sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel`.
- Remark 6 (`\label{rmk:SS}`): `subsetSelectionWeight`, `subsetSelectionChannel`,
  `subsetSelectionChannel_mem_epsLDPChannels`, `perm_sInf_epsLDPChannels_eq_subsetSelection`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

universe u

/-! ### 1. Group-invariant maximal LDP polytope and channel bijection
(Section III-C, Definitions 13–14, & Theorem 11) -/

/-- Natural left action $g \cdot y = \{g x \mid x \in y\}$ of a group $G$ on nonempty proper
subsets $\mathcal{B}(X)$, defined via `Finset.map` without requiring decidable equality on $X$. -/
def actProperSubset {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (g : G) (y : ProperSubset X) : ProperSubset X :=
  ⟨y.1.map ⟨(g • ·), MulAction.injective g⟩, y.2.1.map, fun huniv ↦ y.2.2 <| by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Finset.card_map ⟨(g • ·), MulAction.injective g⟩, huniv,
      Finset.card_univ]⟩

@[simp, grind =] theorem mem_actProperSubset_iff {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (g : G) (y : ProperSubset X) (x : X) :
    x ∈ (actProperSubset g y).1 ↔ g⁻¹ • x ∈ y.1 := by
  dsimp [actProperSubset]
  rw [Finset.mem_map]
  refine ⟨?_, fun hx ↦ ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

@[simp, grind =] theorem actProperSubset_one {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (y : ProperSubset X) : actProperSubset (1 : G) y = y := by
  ext x; simp

/-- Multiplicative law `actProperSubset (g * h) y = actProperSubset g (actProperSubset h y)`. -/
theorem actProperSubset_mul {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (g h : G) (y : ProperSubset X) :
    actProperSubset (g * h) y = actProperSubset g (actProperSubset h y) := by
  ext x; simp [mul_inv_rev, mul_smul]

@[simp, grind =] theorem actProperSubset_inv_self {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (g : G) (y : ProperSubset X) :
    actProperSubset g⁻¹ (actProperSubset g y) = y := by
  rw [← actProperSubset_mul, inv_mul_cancel, actProperSubset_one]

@[simp, grind =] theorem actProperSubset_self_inv {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (g : G) (y : ProperSubset X) :
    actProperSubset g (actProperSubset g⁻¹ y) = y := by
  rw [← actProperSubset_mul, mul_inv_cancel, actProperSubset_one]

@[simp, grind =] theorem card_actProperSubset {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (g : G) (y : ProperSubset X) :
    (actProperSubset g y).1.card = y.1.card :=
  Finset.card_map _

private lemma staircaseMatrix_actProperSubset_inv {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (g : G) (y : ProperSubset X) (x : X) :
    staircaseMatrix X ε (actProperSubset g⁻¹ y) (g⁻¹ • x) = staircaseMatrix X ε y x := by
  by_cases hx : x ∈ y.1
  · rw [staircaseMatrix_of_mem ε (by simpa using hx), staircaseMatrix_of_mem ε hx]
  · rw [staircaseMatrix_of_notMem ε (by simpa using hx), staircaseMatrix_of_notMem ε hx]

/-- Scoped `MulAction G (ProperSubset X)` instance induced by `actProperSubset`. -/
scoped instance instMulActionProperSubset (G : Type*) (X : Type u) [Group G] [Fintype X]
    [MulAction G X] : MulAction G (ProperSubset X) where
  smul := actProperSubset
  one_smul := actProperSubset_one
  mul_smul := actProperSubset_mul

private def properSubsetGroupAction (G : Type*) (X : Type u) [Group G] [Fintype X]
    [MulAction G X] : GroupActionOn G (ProperSubset X) where
  act := actProperSubset
  one_act := actProperSubset_one
  mul_act := actProperSubset_mul

/-- A weight vector $c : \mathcal{B}(X) \to \mathbb{R}$ is $G$-invariant if $c_{g^{-1} y} = c_y$
for all $g \in G$ and $y \in \mathcal{B}(X)$. -/
def IsGInvariantWeight (G : Type*) {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (c : ProperSubset X → ℝ) : Prop :=
  ∀ (g : G) (y : ProperSubset X), c (actProperSubset g⁻¹ y) = c y

theorem isGInvariantWeight_def (G : Type*) {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (c : ProperSubset X → ℝ) :
    IsGInvariantWeight G c = ∀ (g : G) (y : ProperSubset X), c (actProperSubset g⁻¹ y) = c y := by
  rfl

@[simp, grind =] theorem isGInvariantWeight_iff {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {c : ProperSubset X → ℝ} :
    IsGInvariantWeight G c ↔ ∀ (g : G) (y : ProperSubset X), c (actProperSubset g⁻¹ y) = c y := by
  rfl

/-- Orbit space $X / G$ of input elements under the action of $G$. -/
abbrev InputOrbit (G : Type*) (X : Type u) [Group G] [MulAction G X] : Type u :=
  Quotient (MulAction.orbitRel G X)

/-- Orbit space $\mathcal{B}(X) / G$ of nonempty proper subsets under `actProperSubset`. -/
abbrev ProperSubsetOrbit (G : Type*) (X : Type u) [Group G] [Fintype X] [MulAction G X] : Type u :=
  Quotient (@MulAction.orbitRel G (ProperSubset X) _ (instMulActionProperSubset G X))

/-- Scoped `Fintype` instance on `InputOrbit G X`. -/
noncomputable scoped instance instFintypeInputOrbit (G : Type*) (X : Type u) [Group G] [Fintype X]
    [MulAction G X] : Fintype (InputOrbit G X) :=
  let _ := Classical.decRel (MulAction.orbitRel G X).r
  Quotient.fintype (MulAction.orbitRel G X)

/-- Scoped `Fintype` instance on `ProperSubsetOrbit G X`. -/
noncomputable scoped instance instFintypeProperSubsetOrbit (G : Type*) (X : Type u) [Group G]
    [Fintype X] [MulAction G X] : Fintype (ProperSubsetOrbit G X) :=
  let _ := Classical.decRel
    (@MulAction.orbitRel G (ProperSubset X) _ (instMulActionProperSubset G X)).r
  Quotient.fintype _

/-- When $X$ has at least two elements, `ProperSubsetOrbit G X` is nonempty. -/
theorem ProperSubsetOrbit.nonempty {G : Type*} {X : Type u} [Group G] [Fintype X] [Nontrivial X]
    [MulAction G X] : Nonempty (ProperSubsetOrbit G X) :=
  let ⟨y⟩ := ProperSubset.nonempty (X := X)
  ⟨Quotient.mk _ y⟩

/-- When $X$ has at least two elements, `Finset.univ` on `ProperSubsetOrbit G X` is nonempty. -/
theorem ProperSubsetOrbit.univ_nonempty {G : Type*} {X : Type u} [Group G] [Fintype X]
    [Nontrivial X] [MulAction G X] :
    (Finset.univ : Finset (ProperSubsetOrbit G X)).Nonempty := by
  have := ProperSubsetOrbit.nonempty (G := G) (X := X)
  exact Finset.univ_nonempty

/-- Subtype carrier of elements $y \in \mathcal{B}(X)$ lying in a given proper-subset orbit
$\mathcal{O} \in \mathcal{B}(X) / G$. -/
abbrev ProperSubsetOrbitMem {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : Type u :=
  {y : ProperSubset X //
    Quotient.mk (@MulAction.orbitRel G (ProperSubset X) _ (instMulActionProperSubset G X)) y = O}

/-- Scoped `Fintype` instance on `ProperSubsetOrbitMem O`. -/
noncomputable scoped instance instFintypeProperSubsetOrbitMem {G : Type*} {X : Type u} [Group G]
    [Fintype X] [MulAction G X] (O : ProperSubsetOrbit G X) :
    Fintype (ProperSubsetOrbitMem O) :=
  let _ := Classical.decEq (ProperSubsetOrbit G X)
  Subtype.fintype _

/-- Scoped `Nonempty` instance on `ProperSubsetOrbitMem O`. -/
scoped instance instNonemptyProperSubsetOrbitMem {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (O : ProperSubsetOrbit G X) : Nonempty (ProperSubsetOrbitMem O) :=
  Quotient.inductionOn O fun y ↦ ⟨⟨y, rfl⟩⟩

private lemma quotient_mk_actProperSubset {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (g : G) (y : ProperSubset X) :
    (Quotient.mk (@MulAction.orbitRel G (ProperSubset X) _ (instMulActionProperSubset G X))
      (actProperSubset g y) : ProperSubsetOrbit G X) = Quotient.mk _ y :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

private def actOrbitMemEquiv {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) (g : G) :
    ProperSubsetOrbitMem O ≃ ProperSubsetOrbitMem O where
  toFun y := ⟨actProperSubset g y.1, (quotient_mk_actProperSubset g y.1).trans y.2⟩
  invFun y := ⟨actProperSubset g⁻¹ y.1, (quotient_mk_actProperSubset g⁻¹ y.1).trans y.2⟩
  left_inv y := Subtype.ext (actProperSubset_inv_self g y.1)
  right_inv y := Subtype.ext (actProperSubset_self_inv g y.1)

/-- Cardinality $|\mathcal{O}|$ of a proper-subset orbit $\mathcal{O} \in \mathcal{B}(X) / G$. -/
noncomputable def orbitCard {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : ℕ :=
  Fintype.card (ProperSubsetOrbitMem O)

theorem orbitCard_def {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : orbitCard O = Fintype.card (ProperSubsetOrbitMem O) := by rfl

theorem orbitCard_pos {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : 0 < orbitCard O :=
  Fintype.card_pos

private noncomputable def orbitIncidenceAt {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (x : X) (O_sub : ProperSubsetOrbit G X) : ℕ :=
  Nat.card {y : ProperSubsetOrbitMem O_sub // x ∈ y.1.1}

private lemma orbitIncidenceAt_smul {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (g : G) (x : X) (O_sub : ProperSubsetOrbit G X) :
    orbitIncidenceAt (g • x) O_sub = orbitIncidenceAt x O_sub :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨actOrbitMemEquiv O_sub g⁻¹ y.1, by simpa [actOrbitMemEquiv] using y.2⟩
      invFun := fun y ↦ ⟨actOrbitMemEquiv O_sub g y.1, by simpa [actOrbitMemEquiv] using y.2⟩
      left_inv := fun y ↦ Subtype.ext (by simp [actOrbitMemEquiv])
      right_inv := fun y ↦ Subtype.ext (by simp [actOrbitMemEquiv]) }

/-- Orbit incidence count $r_{\mathfrak{O}, \mathcal{O}} = |\{y \in \mathcal{O} \mid x \in y\}|$ for
an input orbit $\mathfrak{O} \in X / G$ (represented by $x \in \mathfrak{O}$) and proper-subset
orbit $\mathcal{O} \in \mathcal{B}(X) / G$. -/
noncomputable def orbitIncidenceCount {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (O_in : InputOrbit G X) (O_sub : ProperSubsetOrbit G X) : ℕ :=
  Quotient.liftOn O_in (fun x ↦ orbitIncidenceAt x O_sub) fun x₁ x₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    exact orbitIncidenceAt_smul g x₂ O_sub

@[simp, grind =] theorem orbitIncidenceCount_mk {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (x : X) (O_sub : ProperSubsetOrbit G X) :
    orbitIncidenceCount (Quotient.mk (MulAction.orbitRel G X) x) O_sub =
      Nat.card {y : ProperSubsetOrbitMem O_sub // x ∈ y.1.1} := by rfl

private lemma orbitIncidenceCount_mk_eq_card_filter {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (x : X) (O_sub : ProperSubsetOrbit G X)
    [DecidablePred fun y : ProperSubsetOrbitMem O_sub ↦ x ∈ y.1.1] :
    orbitIncidenceCount (Quotient.mk (MulAction.orbitRel G X) x) O_sub =
      (Finset.univ.filter fun y : ProperSubsetOrbitMem O_sub ↦ x ∈ y.1.1).card := by
  classical
  rw [orbitIncidenceCount_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Aggregated orbit staircase weight $\tilde{r}_{\mathfrak{O}, \mathcal{O}} = e^\varepsilon
r_{\mathfrak{O}, \mathcal{O}} + (|\mathcal{O}| - r_{\mathfrak{O}, \mathcal{O}})$. -/
noncomputable def orbitStaircaseWeight {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O_in : InputOrbit G X) (O_sub : ProperSubsetOrbit G X) : ℝ :=
  Real.exp ε * (orbitIncidenceCount O_in O_sub : ℝ) +
    ((orbitCard O_sub : ℝ) - (orbitIncidenceCount O_in O_sub : ℝ))

theorem orbitStaircaseWeight_def {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (ε : ℝ) (O_in : InputOrbit G X) (O_sub : ProperSubsetOrbit G X) :
    orbitStaircaseWeight ε O_in O_sub =
      Real.exp ε * (orbitIncidenceCount O_in O_sub : ℝ) +
        ((orbitCard O_sub : ℝ) - (orbitIncidenceCount O_in O_sub : ℝ)) := by rfl

/-- For every input $x \in X$ and proper-subset orbit $\mathcal{O} \in \mathcal{B}(X) / G$, the
orbit staircase weight $\tilde{r}_{[x], \mathcal{O}}$ equals $\sum_{y \in \mathcal{O}}
(S_{X, \varepsilon})_{y, x}$. -/
theorem orbitStaircaseWeight_mk_eq_sum {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (x : X) (O_sub : ProperSubsetOrbit G X) :
    orbitStaircaseWeight ε (Quotient.mk (MulAction.orbitRel G X) x) O_sub =
      ∑ y : ProperSubsetOrbitMem O_sub, staircaseMatrix X ε y.1 x := by
  classical
  let p : ProperSubsetOrbitMem O_sub → Prop := fun y ↦ x ∈ y.1.1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ProperSubsetOrbitMem O_sub)) p]
  have h₁ : ∑ y ∈ Finset.univ.filter p, staircaseMatrix X ε y.1 x =
      Real.exp ε * ((Finset.univ.filter p).card : ℝ) := by
    have ht : ∀ y ∈ Finset.univ.filter p, staircaseMatrix X ε y.1 x = Real.exp ε :=
      fun y hy ↦ staircaseMatrix_of_mem ε (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h₂ : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ p y), staircaseMatrix X ε y.1 x =
      ((Finset.univ.filter (fun y ↦ ¬ p y)).card : ℝ) := by
    have ht : ∀ y ∈ Finset.univ.filter (fun y ↦ ¬ p y), staircaseMatrix X ε y.1 x = 1 :=
      fun y hy ↦ staircaseMatrix_of_notMem ε (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinc : orbitIncidenceCount (Quotient.mk (MulAction.orbitRel G X) x) O_sub =
      (Finset.univ.filter p).card := by
    rw [orbitIncidenceCount_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : ((Finset.univ.filter p).card : ℝ) +
      ((Finset.univ.filter (fun y ↦ ¬ p y)).card : ℝ) = (orbitCard O_sub : ℝ) := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (ProperSubsetOrbitMem O_sub)) p (fun _ ↦ (1 : ℝ))
    simpa [orbitCard] using hsum1
  rw [h₁, h₂, orbitStaircaseWeight_def, hinc]
  linarith

private lemma staircaseMatrix_pos' {X : Type u} [Fintype X] (ε : ℝ) (y : ProperSubset X) (x : X) :
    0 < staircaseMatrix X ε y x := by
  by_cases hx : x ∈ y.1
  · rw [staircaseMatrix_of_mem ε hx]; exact Real.exp_pos ε
  · rw [staircaseMatrix_of_notMem ε hx]; exact one_pos

/-- The $G$-invariant maximal $\varepsilon$-LDP polytope $\mathcal{S}_{X, \varepsilon}^G =
\{w \in \mathbb{R}_+^{\mathcal{B}(X)/G} \mid \forall \mathfrak{O} \in X/G,\;
\sum_{\mathcal{O}} w_{\mathcal{O}} \tilde{r}_{\mathfrak{O}, \mathcal{O}} = 1\}$. -/
def gInvMaxLDPPolytopeSet (G : Type*) (X : Type u) [Group G] [Fintype X] [MulAction G X]
    (ε : ℝ) : Set (ProperSubsetOrbit G X → ℝ) :=
  {w | (∀ O, 0 ≤ w O) ∧
    ∀ O_in : InputOrbit G X, ∑ O : ProperSubsetOrbit G X, w O * orbitStaircaseWeight ε O_in O = 1}

theorem gInvMaxLDPPolytopeSet_def (G : Type*) (X : Type u) [Group G] [Fintype X] [MulAction G X]
    (ε : ℝ) :
    gInvMaxLDPPolytopeSet G X ε =
      {w | (∀ O, 0 ≤ w O) ∧ ∀ O_in : InputOrbit G X,
        ∑ O : ProperSubsetOrbit G X, w O * orbitStaircaseWeight ε O_in O = 1} := by rfl

@[simp, grind =] theorem mem_gInvMaxLDPPolytopeSet_iff {G : Type*} {X : Type u} [Group G]
    [Fintype X] [MulAction G X] {ε : ℝ} {w : ProperSubsetOrbit G X → ℝ} :
    w ∈ gInvMaxLDPPolytopeSet G X ε ↔
      (∀ O, 0 ≤ w O) ∧ ∀ O_in : InputOrbit G X,
        ∑ O : ProperSubsetOrbit G X, w O * orbitStaircaseWeight ε O_in O = 1 := by rfl

/-- Subtype carrier $\mathcal{S}_{X, \varepsilon}^G$ of the $G$-invariant maximal $\varepsilon$-LDP
polytope. -/
abbrev GInvMaxLDPPolytope (G : Type*) (X : Type u) [Group G] [Fintype X] [MulAction G X]
    (ε : ℝ) : Type u :=
  gInvMaxLDPPolytopeSet G X ε

/-- Orbit staircase block matrix $S_{X, \mathcal{O}, \varepsilon} =
\bigoplus_{y \in \mathcal{O}} (S_{X, \varepsilon})_{y, *}$ restricted to an orbit $\mathcal{O}$. -/
noncomputable def orbitStaircaseBlock {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O : ProperSubsetOrbit G X) :
    Matrix (ProperSubsetOrbitMem O) X ℝ :=
  Matrix.of fun y x ↦ staircaseMatrix X ε y.1 x

@[simp, grind =] theorem orbitStaircaseBlock_apply {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O : ProperSubsetOrbit G X) (y : ProperSubsetOrbitMem O) (x : X) :
    orbitStaircaseBlock ε O y x = staircaseMatrix X ε y.1 x := by rfl

/-- $G$-invariant extremal $\varepsilon$-LDP channel $Q_{\mathrm{ex}, G}^{(w)} =
\bigoplus_{\mathcal{O} \in \mathcal{B}(X)/G} w_{\mathcal{O}} S_{X, \mathcal{O}, \varepsilon}$
parameterized by an orbit-weight vector $w \in \mathcal{S}_{X, \varepsilon}^G$. -/
@[expose] noncomputable def gInvExtremalLDPChannel {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε) (w : GInvMaxLDPPolytope G X ε) : FiniteChannel X where
  Out := Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O
  matrix := Matrix.of fun z x ↦ w.1 z.1 * orbitStaircaseBlock ε z.1 z.2 x
  nonneg z x := by
    refine mul_nonneg ((mem_gInvMaxLDPPolytopeSet_iff.mp w.2).1 z.1) (zero_le_one.trans ?_)
    rw [orbitStaircaseBlock_apply]
    by_cases hx : x ∈ z.2.1.1
    · rw [staircaseMatrix_of_mem ε hx]; exact Real.one_le_exp hε
    · rw [staircaseMatrix_of_notMem ε hx]
  col_sum x := by
    simp only [Matrix.of_apply, orbitStaircaseBlock_apply, Fintype.sum_sigma, ← Finset.mul_sum,
      ← orbitStaircaseWeight_mk_eq_sum]
    exact (mem_gInvMaxLDPPolytopeSet_iff.mp w.2).2 (Quotient.mk (MulAction.orbitRel G X) x)

@[simp, grind =] theorem gInvExtremalLDPChannel_out {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε) (w : GInvMaxLDPPolytope G X ε) :
    (gInvExtremalLDPChannel hε w).Out = (Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O) := by
  rfl

@[simp, grind =] theorem gInvExtremalLDPChannel_matrix_apply {G : Type*} {X : Type u} [Group G]
    [Fintype X] [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε) (w : GInvMaxLDPPolytope G X ε)
    (z : Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O) (x : X) :
    (gInvExtremalLDPChannel hε w).matrix z x = w.1 z.1 * staircaseMatrix X ε z.2.1 x := by rfl

private def sigmaProperSubsetOrbitMemEquiv {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] :
    (Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O) ≃ ProperSubset X where
  toFun z := z.2.1
  invFun y := ⟨Quotient.mk _ y, ⟨y, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨O, ⟨y, hy⟩⟩
    subst hy
    rfl
  right_inv _ := rfl

private lemma orbitWeight_mem_maxLDPPolytopeSet_iff {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (w : ProperSubsetOrbit G X → ℝ) :
    (fun y : ProperSubset X ↦ w (Quotient.mk _ y)) ∈ maxLDPPolytopeSet X ε ↔
      w ∈ gInvMaxLDPPolytopeSet G X ε := by
  rw [mem_maxLDPPolytopeSet_iff, mem_gInvMaxLDPPolytopeSet_iff]
  have hcol : ∀ x : X,
      ((fun y : ProperSubset X ↦ w (Quotient.mk _ y)) ᵥ* staircaseMatrix X ε) x =
        ∑ O : ProperSubsetOrbit G X,
          w O * orbitStaircaseWeight ε (Quotient.mk (MulAction.orbitRel G X) x) O := fun x ↦ by
    simp only [Matrix.vecMul, dotProduct]
    rw [← (sigmaProperSubsetOrbitMemEquiv (G := G)).sum_comp]
    simp only [sigmaProperSubsetOrbitMemEquiv, Equiv.coe_fn_mk, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hO : ∀ y : ProperSubsetOrbitMem O,
        w (Quotient.mk _ y.1) * staircaseMatrix X ε y.1 x = w O * staircaseMatrix X ε y.1 x :=
      fun y ↦ by rw [y.2]
    simp_rw [hO, ← Finset.mul_sum, orbitStaircaseWeight_mk_eq_sum]
  refine and_congr ?_ ?_
  · exact ⟨fun h O ↦ Quotient.inductionOn O h, fun h y ↦ h (Quotient.mk _ y)⟩
  · rw [funext_iff]
    simp_rw [Pi.one_apply, hcol]
    exact ⟨fun h O_in ↦ Quotient.inductionOn O_in h, fun h x ↦ h (Quotient.mk _ x)⟩

private def GInvMaxLDPPolytope.toMaxLDPPolytope {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (w : GInvMaxLDPPolytope G X ε) : MaxLDPPolytope X ε :=
  ⟨fun y ↦ w.1 (Quotient.mk _ y), (orbitWeight_mem_maxLDPPolytopeSet_iff w.1).mpr w.2⟩

private lemma finiteChannel_eq_of_out_eq {X : Type u} {Q₁ Q₂ : FiniteChannel X}
    (h : Q₁.Out = Q₂.Out)
    (hmat : ∀ (y : Q₁.Out) (x : X), Q₁.matrix y x = Q₂.matrix (Eq.mp h y) x) :
    Q₁ = Q₂ := by
  cases Q₁ with
  | mk O₁ m₁ nn₁ cs₁ =>
    cases Q₂ with
    | mk O₂ m₂ nn₂ cs₂ =>
      dsimp at h hmat
      subst h
      rename_i i₁ i₂
      cases Subsingleton.elim i₁ i₂
      have hm : m₁ = m₂ := by ext y x; exact hmat y x
      subst hm
      rfl

private lemma blackwellEquiv_gInvExtremalLDPChannel_toMaxLDPPolytope {G : Type*} {X : Type u}
    [Group G] [Fintype X] [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε)
    (w : GInvMaxLDPPolytope G X ε) :
    BlackwellEquiv (gInvExtremalLDPChannel hε w) (extremalLDPChannel hε w.toMaxLDPPolytope) := by
  let e : (extremalLDPChannel hε w.toMaxLDPPolytope).Out ≃
      (Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O) :=
    sigmaProperSubsetOrbitMemEquiv.symm
  have hrel : (extremalLDPChannel hε w.toMaxLDPPolytope).relabel e =
      gInvExtremalLDPChannel hε w := by
    refine finiteChannel_eq_of_out_eq rfl fun z x ↦ ?_
    change (extremalLDPChannel hε w.toMaxLDPPolytope).matrix (sigmaProperSubsetOrbitMemEquiv z) x =
      w.1 z.1 * staircaseMatrix X ε z.2.1 x
    simp [GInvMaxLDPPolytope.toMaxLDPPolytope, sigmaProperSubsetOrbitMemEquiv, z.2.2]
  exact hrel ▸ (blackwellEquiv_relabel (extremalLDPChannel hε w.toMaxLDPPolytope) e).symm

private lemma gInvExtremalLDPChannel_isGInvariant {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε) (w : GInvMaxLDPPolytope G X ε) :
    (gInvExtremalLDPChannel hε w).IsGInvariant G := by
  let σ : GroupActionOn G (gInvExtremalLDPChannel hε w).Out :=
    { act := fun g z ↦ ⟨z.1, actOrbitMemEquiv z.1 g z.2⟩
      one_act := fun ⟨O, ⟨y, hy⟩⟩ ↦ Sigma.ext rfl (by simp [actOrbitMemEquiv])
      mul_act := fun g h ⟨O, ⟨y, hy⟩⟩ ↦
        Sigma.ext rfl (by simp [actOrbitMemEquiv, actProperSubset_mul]) }
  refine FiniteChannel.isGInvariant_iff.mpr ⟨σ, FiniteChannel.isGInvariantWRT_iff.mpr fun g ↦ ?_⟩
  ext z x
  rw [actMatrix_apply]
  rcases z with ⟨O, y⟩
  change w.1 O * staircaseMatrix X ε (actProperSubset g⁻¹ y.1) (g⁻¹ • x) =
    w.1 O * staircaseMatrix X ε y.1 x
  rw [staircaseMatrix_actProperSubset_inv]

/-- For $\varepsilon > 0$ on a nontrivial finite alphabet $X$, every channel
`gInvExtremalLDPChannel hε.le w` lies in `gInvMaxLDPChannels G X ε`. -/
theorem gInvExtremalLDPChannel_mem_gInvMaxLDPChannels {G : Type*} {X : Type u} [Group G]
    [Fintype X] [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε)
    (w : GInvMaxLDPPolytope G X ε) :
    gInvExtremalLDPChannel hε.le w ∈ gInvMaxLDPChannels G X ε := by
  have heq := blackwellEquiv_gInvExtremalLDPChannel_toMaxLDPPolytope hε.le w
  have hex_max := extremalLDPChannel_mem_maxLDPChannels hε w.toMaxLDPPolytope
  have hldp : (gInvExtremalLDPChannel hε.le w).IsEpsLDP ε :=
    FiniteChannel.IsEpsLDP.of_blackwellDom (blackwellEquiv_iff.mp heq).1
      (mem_epsLDPChannels_iff.mp (maxLDPChannels_subset_epsLDPChannels ε hex_max))
  have hmax : gInvExtremalLDPChannel hε.le w ∈ maxLDPChannels X ε :=
    mem_maxLDPChannels_iff.mpr <|
      IsMaximalIn.of_blackwellEquiv (mem_maxLDPChannels_iff.mp hex_max)
        (mem_epsLDPChannels_iff.mpr hldp) heq.symm
  exact mem_gInvMaxLDPChannels_iff.mpr
    ⟨hmax, mem_gInvLDPChannels_iff.mpr ⟨mem_epsLDPChannels_iff.mpr hldp,
      gInvExtremalLDPChannel_isGInvariant hε.le w⟩⟩

/-- Blackwell equivalence setoid restricted to `gInvMaxLDPChannels G X ε`. -/
def gInvMaxLDPSetoid (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    Setoid (gInvMaxLDPChannels G X ε) :=
  Setoid.comap Subtype.val (blackwellSetoid X)

@[simp, grind =] theorem gInvMaxLDPSetoid_rel {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {ε : ℝ} {Q₁ Q₂ : gInvMaxLDPChannels G X ε} :
    (gInvMaxLDPSetoid G X ε).r Q₁ Q₂ ↔ BlackwellEquiv Q₁.1 Q₂.1 :=
  blackwellSetoid_rel

/-- Quotient $\max^G(\mathcal{Q}_{X, \varepsilon}) / {\sim}$ of $G$-invariant Blackwell-maximal
$\varepsilon$-LDP channels modulo mutual Blackwell dominance. -/
abbrev GInvMaxLDPQuotient (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    Type (u + 1) :=
  Quotient (gInvMaxLDPSetoid G X ε)

private lemma BlackwellDom.act {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {Q₂ Q₁ : FiniteChannel X} (hdom : BlackwellDom Q₂ Q₁)
    (σ₂ : GroupActionOn G Q₂.Out) (σ₁ : GroupActionOn G Q₁.Out) (g : G) :
    BlackwellDom (Q₂.act σ₂ g) (Q₁.act σ₁ g) := by
  obtain ⟨W, hW, hW_eq⟩ := blackwellDom_iff.mp hdom
  let W' : Matrix Q₂.Out Q₁.Out ℝ := Matrix.of fun z y ↦ W (σ₂.act g⁻¹ z) (σ₁.act g⁻¹ y)
  have hW' : IsChannelMatrix W' := by
    rw [isChannelMatrix_iff]
    refine ⟨fun z y ↦ hW.nonneg _ _, fun y ↦ ?_⟩
    simpa [W'] using ((σ₂.equiv g⁻¹).sum_comp (fun z ↦ W z (σ₁.act g⁻¹ y))).trans
      (hW.col_sum (σ₁.act g⁻¹ y))
  refine blackwellDom_iff.mpr ⟨W', hW', ?_⟩
  ext z x
  let z' : Q₂.Out := z
  change actMatrix σ₂ g Q₂.matrix z' x = (W' * actMatrix σ₁ g Q₁.matrix) z' x
  rw [actMatrix_apply, Matrix.mul_apply]
  have hL := congrFun (congrFun hW_eq (σ₂.act g⁻¹ z')) (g⁻¹ • x)
  rw [hL, Matrix.mul_apply]
  have hsum : ∑ y : Q₁.Out, W' z' y * actMatrix σ₁ g Q₁.matrix y x =
      ∑ y : Q₁.Out, W (σ₂.act g⁻¹ z') (σ₁.act g⁻¹ y) * Q₁.matrix (σ₁.act g⁻¹ y) (g⁻¹ • x) :=
    Finset.sum_congr rfl fun y _ ↦ by
      have hw' : W' z' y = W (σ₂.act g⁻¹ z') (σ₁.act g⁻¹ y) := rfl
      rw [hw', actMatrix_apply]
  rw [hsum]
  have hcomp := ((σ₁.equiv g⁻¹).sum_comp
    (fun y ↦ W (σ₂.act g⁻¹ z') y * Q₁.matrix y (g⁻¹ • x))).symm
  simpa only [GroupActionOn.equiv_apply] using hcomp

private lemma BlackwellEquiv.act {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {Q₁ Q₂ : FiniteChannel X} (heq : BlackwellEquiv Q₁ Q₂)
    (σ₁ : GroupActionOn G Q₁.Out) (σ₂ : GroupActionOn G Q₂.Out) (g : G) :
    BlackwellEquiv (Q₁.act σ₁ g) (Q₂.act σ₂ g) :=
  blackwellEquiv_iff.mpr ⟨(blackwellEquiv_iff.mp heq).1.act σ₁ σ₂ g,
    (blackwellEquiv_iff.mp heq).2.act σ₂ σ₁ g⟩

private def actMaxLDPPolytope {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    {ε : ℝ} (g : G) (c : MaxLDPPolytope X ε) : MaxLDPPolytope X ε :=
  ⟨fun y ↦ c.1 (actProperSubset g⁻¹ y), mem_maxLDPPolytopeSet_iff.mpr
    ⟨fun y ↦ (mem_maxLDPPolytopeSet_iff.mp c.2).1 (actProperSubset g⁻¹ y), funext fun x ↦ by
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply]
      have hterm : ∀ y : ProperSubset X,
          c.1 (actProperSubset g⁻¹ y) * staircaseMatrix X ε y x =
          c.1 (actProperSubset g⁻¹ y) *
            staircaseMatrix X ε (actProperSubset g⁻¹ y) (g⁻¹ • x) :=
        fun y ↦ by rw [staircaseMatrix_actProperSubset_inv]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      let e := (properSubsetGroupAction G X).equiv g⁻¹
      have he_eq : ∀ y : ProperSubset X, e y = actProperSubset g⁻¹ y := fun y ↦
        GroupActionOn.equiv_apply (properSubsetGroupAction G X) g⁻¹ y
      simp_rw [← he_eq]
      exact (e.sum_comp (fun y ↦ c.1 y * staircaseMatrix X ε y (g⁻¹ • x))).trans
        (by simpa [Matrix.vecMul, dotProduct] using
          congrFun (mem_maxLDPPolytopeSet_iff.mp c.2).2 (g⁻¹ • x))⟩⟩

private lemma act_extremalLDPChannel_eq {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] {ε : ℝ} (hε : 0 ≤ ε) (g : G) (c : MaxLDPPolytope X ε) :
    (extremalLDPChannel hε c).act (properSubsetGroupAction G X) g =
      extremalLDPChannel hε (actMaxLDPPolytope g c) := by
  refine finiteChannel_eq_of_out_eq rfl fun y x ↦ ?_
  let y₀ : ProperSubset X := y
  have h1 : ((extremalLDPChannel hε c).act (properSubsetGroupAction G X) g).matrix y x =
      actMatrix (properSubsetGroupAction G X) g (extremalLDPChannel hε c).matrix y₀ x := rfl
  have h2 : actMatrix (properSubsetGroupAction G X) g (extremalLDPChannel hε c).matrix y₀ x =
      (extremalLDPChannel hε c).matrix (actProperSubset g⁻¹ y₀) (g⁻¹ • x) :=
    actMatrix_apply (properSubsetGroupAction G X) g (extremalLDPChannel hε c).matrix y₀ x
  have h3 : (extremalLDPChannel hε c).matrix (actProperSubset g⁻¹ y₀) (g⁻¹ • x) =
      c.1 (actProperSubset g⁻¹ y₀) *
        staircaseMatrix X ε (actProperSubset g⁻¹ y₀) (g⁻¹ • x) := rfl
  have h4 : c.1 (actProperSubset g⁻¹ y₀) *
        staircaseMatrix X ε (actProperSubset g⁻¹ y₀) (g⁻¹ • x) =
      c.1 (actProperSubset g⁻¹ y₀) * staircaseMatrix X ε y₀ x :=
    congrArg (c.1 (actProperSubset g⁻¹ y₀) * ·) (staircaseMatrix_actProperSubset_inv ε g y₀ x)
  have h5 : c.1 (actProperSubset g⁻¹ y₀) * staircaseMatrix X ε y₀ x =
      (extremalLDPChannel hε (actMaxLDPPolytope g c)).matrix (Eq.mp rfl y) x := rfl
  exact (((h1.trans h2).trans h3).trans h4).trans h5

private lemma blackwellEquiv_gInvExtremalLDPChannel_iff {G : Type*} {X : Type u} [Group G]
    [Fintype X] [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε)
    {w₁ w₂ : GInvMaxLDPPolytope G X ε} :
    BlackwellEquiv (gInvExtremalLDPChannel hε.le w₁) (gInvExtremalLDPChannel hε.le w₂) ↔
      w₁ = w₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ BlackwellEquiv.refl _⟩
  have heq' : BlackwellEquiv (extremalLDPChannel hε.le w₁.toMaxLDPPolytope)
      (extremalLDPChannel hε.le w₂.toMaxLDPPolytope) :=
    (blackwellEquiv_gInvExtremalLDPChannel_toMaxLDPPolytope hε.le w₁).symm.trans
      (heq.trans (blackwellEquiv_gInvExtremalLDPChannel_toMaxLDPPolytope hε.le w₂))
  have hc_eq := (blackwellEquiv_extremalLDPChannel_iff hε).mp heq'
  ext O
  exact Quotient.inductionOn O fun y ↦ congrFun (congrArg Subtype.val hc_eq) y

/-- For $\varepsilon > 0$ on a nontrivial finite alphabet $X$, every $G$-invariant maximal
$\varepsilon$-LDP channel $Q \in \max^G(\mathcal{Q}_{X, \varepsilon})$ is Blackwell-equivalent to
`gInvExtremalLDPChannel hε.le w` for a unique orbit-weight vector $w \in
\mathcal{S}_{X, \varepsilon}^G$. -/
theorem existsUnique_gInvMaxLDPPolytope_blackwellEquiv {G : Type*} {X : Type u} [Group G]
    [Fintype X] [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε)
    {Q : FiniteChannel X} (hQ : Q ∈ gInvMaxLDPChannels G X ε) :
    ∃! w : GInvMaxLDPPolytope G X ε, BlackwellEquiv Q (gInvExtremalLDPChannel hε.le w) := by
  obtain ⟨hQ_max, hQ_ginv_ldp⟩ := mem_gInvMaxLDPChannels_iff.mp hQ
  obtain ⟨σ, hσ⟩ := FiniteChannel.isGInvariant_iff.mp (mem_gInvLDPChannels_iff.mp hQ_ginv_ldp).2
  obtain ⟨c, hc_eq, _⟩ := existsUnique_maxLDPPolytope_blackwellEquiv hε hQ_max
  have hc_inv : IsGInvariantWeight G c.1 := by
    rw [isGInvariantWeight_iff]
    intro g y
    have hQ_act_eq : Q.act σ g = Q :=
      finiteChannel_eq_of_out_eq rfl fun z x ↦
        congrFun (congrFun (FiniteChannel.isGInvariantWRT_iff.mp hσ g) z) x
    have h₁ : BlackwellEquiv (Q.act σ g)
        ((extremalLDPChannel hε.le c).act (properSubsetGroupAction G X) g) :=
      hc_eq.act σ (properSubsetGroupAction G X) g
    rw [hQ_act_eq, act_extremalLDPChannel_eq] at h₁
    have hc_g := (blackwellEquiv_extremalLDPChannel_iff hε).mp (hc_eq.symm.trans h₁)
    exact (congrFun (congrArg Subtype.val hc_g) y).symm
  let wvec : ProperSubsetOrbit G X → ℝ := fun O ↦
    Quotient.liftOn O c.1 fun y₁ y₂ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
      change c.1 (actProperSubset g y₂) = c.1 y₂
      simpa using isGInvariantWeight_iff.mp hc_inv g⁻¹ y₂
  have hw_sub : (fun y : ProperSubset X ↦ wvec (Quotient.mk _ y)) = c.1 := rfl
  have hw_mem : wvec ∈ gInvMaxLDPPolytopeSet G X ε :=
    (orbitWeight_mem_maxLDPPolytopeSet_iff wvec).mp (hw_sub ▸ c.2)
  let w : GInvMaxLDPPolytope G X ε := ⟨wvec, hw_mem⟩
  have hw_to : w.toMaxLDPPolytope = c := Subtype.ext hw_sub
  have hQw : BlackwellEquiv Q (gInvExtremalLDPChannel hε.le w) :=
    hc_eq.trans (hw_to ▸ (blackwellEquiv_gInvExtremalLDPChannel_toMaxLDPPolytope hε.le w).symm)
  exact ⟨w, hQw, fun w' hw' ↦
    (blackwellEquiv_gInvExtremalLDPChannel_iff hε).mp (hw'.symm.trans hQw)⟩

/-- For $\varepsilon > 0$ on a nontrivial finite alphabet $X$, the map $w \mapsto
[Q_{\mathrm{ex}, G}^{(w)}]_\sim$ is a bijection between the $G$-invariant maximal $\varepsilon$-LDP
polytope $\mathcal{S}_{X, \varepsilon}^G$ and $\max^G(\mathcal{Q}_{X, \varepsilon}) / {\sim}$. -/
noncomputable def gInvExtremalLDPEquiv {G : Type*} {X : Type u} [Group G] [Fintype X]
    [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε) :
    GInvMaxLDPPolytope G X ε ≃ GInvMaxLDPQuotient G X ε :=
  Equiv.ofBijective
    (fun w ↦ Quotient.mk (gInvMaxLDPSetoid G X ε)
      ⟨gInvExtremalLDPChannel hε.le w, gInvExtremalLDPChannel_mem_gInvMaxLDPChannels hε w⟩)
    ⟨fun _ _ hEq ↦
      (blackwellEquiv_gInvExtremalLDPChannel_iff hε).mp
        (gInvMaxLDPSetoid_rel.mp (Quotient.exact hEq)),
     fun q ↦ Quotient.inductionOn q fun ⟨_, hQ⟩ ↦
      let ⟨w, hw, _⟩ := existsUnique_gInvMaxLDPPolytope_blackwellEquiv hε hQ
      ⟨w, Quotient.sound (gInvMaxLDPSetoid_rel.mpr hw.symm)⟩⟩

@[simp, grind =] theorem gInvExtremalLDPEquiv_apply {G : Type*} {X : Type u} [Group G] [Fintype X]
    [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε) (w : GInvMaxLDPPolytope G X ε) :
    gInvExtremalLDPEquiv hε w =
      Quotient.mk (gInvMaxLDPSetoid G X ε)
        ⟨gInvExtremalLDPChannel hε.le w, gInvExtremalLDPChannel_mem_gInvMaxLDPChannels hε w⟩ := by
  rfl

/-- For $\varepsilon > 0$, a finite group $G$ acting on a nontrivial finite alphabet $X$, and any
$G$-invariant functional $R^*$ satisfying the data-processing inequality and direct-sum
quasi-convexity, minimizing $R^*$ over $\mathcal{Q}_{X, \varepsilon}$ reduces to
$\mathcal{S}_{X, \varepsilon}^G$. -/
theorem sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope {G : Type*} {X : Type u}
    [Group G] [Finite G] [Fintype X] [Nontrivial X] [MulAction G X] {ε : ℝ} (hε : 0 < ε)
    {Rstar : FiniteChannel X → ℝ} (hdpi : SatisfiesDPI Rstar)
    (hginv : IsGInvariantMap G Rstar) (hdsq : SatisfiesDSQCVX Rstar) :
    sInf (Rstar '' epsLDPChannels X ε) =
      ⨅ w : GInvMaxLDPPolytope G X ε, Rstar (gInvExtremalLDPChannel hε.le w) := by
  rw [sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels hε.le hdpi hginv hdsq]
  obtain ⟨Q₀, hQ₀⟩ := maxLDPChannels_nonempty (X := X) hε.le
  obtain ⟨Qt₀, hQt₀, _⟩ := exists_gInvMaxLDPChannels_le hε.le hginv hdsq hQ₀
  obtain ⟨w₀, _, _⟩ := existsUnique_gInvMaxLDPPolytope_blackwellEquiv hε hQt₀
  have : Nonempty (GInvMaxLDPPolytope G X ε) := ⟨w₀⟩
  have hne : (gInvMaxLDPChannels G X ε).Nonempty := ⟨Qt₀, hQt₀⟩
  have hbdd : BddBelow (Set.range fun w : GInvMaxLDPPolytope G X ε ↦
      Rstar (gInvExtremalLDPChannel hε.le w)) := by
    obtain ⟨b, hb⟩ := hdpi.bddBelow (gInvMaxLDPChannels G X ε)
    refine ⟨b, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hb ⟨_, gInvExtremalLDPChannel_mem_gInvMaxLDPChannels hε w, rfl⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun w ↦ csInf_le (hdpi.bddBelow _)
      ⟨_, gInvExtremalLDPChannel_mem_gInvMaxLDPChannels hε w, rfl⟩
  · refine le_csInf (hne.image Rstar) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨w, hw, _⟩ := existsUnique_gInvMaxLDPPolytope_blackwellEquiv hε hQ
    rw [hdpi.eq_of_blackwellEquiv hw]
    exact ciInf_le hbdd w

/-! ### 2. Closed-form optimal PUT under transitive group actions
(Corollary 12 & Appendix A-C) -/

/-- Common subset cardinality $k_{\mathcal{O}} = |y|$ of all subsets $y$ in a proper-subset orbit
$\mathcal{O} \in \mathcal{B}(X) / G$. -/
def orbitSubsetSize {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : ℕ :=
  Quotient.liftOn O (fun y : ProperSubset X ↦ y.1.card) fun y₁ y₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    exact card_actProperSubset g y₂

@[simp, grind =] theorem orbitSubsetSize_mk {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (y : ProperSubset X) :
    orbitSubsetSize
      (Quotient.mk (@MulAction.orbitRel G (ProperSubset X) _ (instMulActionProperSubset G X)) y) =
      y.1.card := by rfl

/-- Every proper-subset orbit $\mathcal{O} \in \mathcal{B}(X) / G$ has subset size at least $1$. -/
theorem one_le_orbitSubsetSize {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : 1 ≤ orbitSubsetSize O :=
  Quotient.inductionOn O fun y ↦ Finset.one_le_card.mpr y.2.1

/-- Every proper-subset orbit $\mathcal{O} \in \mathcal{B}(X) / G$ has subset size strictly less
than $|X|$. -/
theorem orbitSubsetSize_lt_card {G : Type*} {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (O : ProperSubsetOrbit G X) : orbitSubsetSize O < Fintype.card X :=
  Quotient.inductionOn O fun y ↦
    lt_of_le_of_ne (Finset.card_le_univ y.1) (mt (Finset.card_eq_iff_eq_univ y.1).mp y.2.2)

private lemma inputOrbit_subsingleton {G : Type*} {X : Type u} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (O₁ O₂ : InputOrbit G X) : O₁ = O₂ :=
  Quotient.inductionOn₂ O₁ O₂ fun x₁ x₂ ↦
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.exists_smul_eq G x₂ x₁))

private lemma card_mul_orbitIncidenceCount_eq {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X]
    (O_in : InputOrbit G X) (O_sub : ProperSubsetOrbit G X) :
    Fintype.card X * orbitIncidenceCount O_in O_sub =
      orbitCard O_sub * orbitSubsetSize O_sub := by
  classical
  have hconst : ∀ x : X,
      orbitIncidenceCount (Quotient.mk (MulAction.orbitRel G X) x) O_sub =
        orbitIncidenceCount O_in O_sub :=
    fun x ↦ congrArg (fun O ↦ orbitIncidenceCount O O_sub)
      (inputOrbit_subsingleton (Quotient.mk _ x) O_in)
  calc Fintype.card X * orbitIncidenceCount O_in O_sub
      = ∑ x : X, orbitIncidenceCount (Quotient.mk (MulAction.orbitRel G X) x) O_sub := by
          simp [hconst]
    _ = ∑ x : X, ∑ y : ProperSubsetOrbitMem O_sub, (if x ∈ y.1.1 then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [orbitIncidenceCount_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
          simp [Finset.sum_boole]
    _ = ∑ y : ProperSubsetOrbitMem O_sub, ∑ x : X, (if x ∈ y.1.1 then 1 else 0) := Finset.sum_comm
    _ = ∑ y : ProperSubsetOrbitMem O_sub, orbitSubsetSize O_sub := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hcard : (∑ x : X, if x ∈ y.1.1 then 1 else 0) = y.1.1.card := by simp
          rw [hcard, ← orbitSubsetSize_mk (G := G) y.1, y.2]
    _ = orbitCard O_sub * orbitSubsetSize O_sub := by simp [orbitCard]

/-- Double-counting identity under a transitive action of $G$ on $X$:
$|X| \tilde{r}_{\mathfrak{O}, \mathcal{O}} = |\mathcal{O}| (k_{\mathcal{O}} e^\varepsilon + |X| -
k_{\mathcal{O}})$. -/
theorem orbitStaircaseWeight_eq_of_isPretransitive {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (ε : ℝ)
    (O_in : InputOrbit G X) (O_sub : ProperSubsetOrbit G X) :
    (Fintype.card X : ℝ) * orbitStaircaseWeight ε O_in O_sub =
      (orbitCard O_sub : ℝ) *
        ((orbitSubsetSize O_sub : ℝ) * Real.exp ε +
          (Fintype.card X : ℝ) - (orbitSubsetSize O_sub : ℝ)) := by
  have hinc : (Fintype.card X : ℝ) * (orbitIncidenceCount O_in O_sub : ℝ) =
      (orbitCard O_sub : ℝ) * (orbitSubsetSize O_sub : ℝ) := by
    exact_mod_cast card_mul_orbitIncidenceCount_eq O_in O_sub
  rw [orbitStaircaseWeight_def]
  calc (Fintype.card X : ℝ) *
        (Real.exp ε * (orbitIncidenceCount O_in O_sub : ℝ) +
          ((orbitCard O_sub : ℝ) - (orbitIncidenceCount O_in O_sub : ℝ)))
      = Real.exp ε * ((Fintype.card X : ℝ) * (orbitIncidenceCount O_in O_sub : ℝ)) +
          (Fintype.card X : ℝ) * (orbitCard O_sub : ℝ) -
          (Fintype.card X : ℝ) * (orbitIncidenceCount O_in O_sub : ℝ) := by ring
    _ = Real.exp ε * ((orbitCard O_sub : ℝ) * (orbitSubsetSize O_sub : ℝ)) +
          (Fintype.card X : ℝ) * (orbitCard O_sub : ℝ) -
          (orbitCard O_sub : ℝ) * (orbitSubsetSize O_sub : ℝ) := by rw [hinc]
    _ = (orbitCard O_sub : ℝ) *
          ((orbitSubsetSize O_sub : ℝ) * Real.exp ε +
            (Fintype.card X : ℝ) - (orbitSubsetSize O_sub : ℝ)) := by ring

/-- Closed-form vertex normalization weight $w_{\mathcal{O}} =
\frac{|X|}{|\mathcal{O}| (k_{\mathcal{O}} e^\varepsilon + |X| - k_{\mathcal{O}})}$ associated to a
proper-subset orbit $\mathcal{O} \in \mathcal{B}(X) / G$. -/
noncomputable def transitiveOrbitWeight (G : Type*) {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O : ProperSubsetOrbit G X) : ℝ :=
  (Fintype.card X : ℝ) /
    ((orbitCard O : ℝ) *
      ((orbitSubsetSize O : ℝ) * Real.exp ε + (Fintype.card X : ℝ) - (orbitSubsetSize O : ℝ)))

theorem transitiveOrbitWeight_def (G : Type*) {X : Type u} [Group G] [Fintype X] [MulAction G X]
    (ε : ℝ) (O : ProperSubsetOrbit G X) :
    transitiveOrbitWeight G ε O =
      (Fintype.card X : ℝ) /
        ((orbitCard O : ℝ) *
          ((orbitSubsetSize O : ℝ) * Real.exp ε +
            (Fintype.card X : ℝ) - (orbitSubsetSize O : ℝ))) := by rfl

private lemma transitiveOrbitWeight_denom_pos {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O : ProperSubsetOrbit G X) :
    0 < (orbitCard O : ℝ) *
      ((orbitSubsetSize O : ℝ) * Real.exp ε + (Fintype.card X : ℝ) - (orbitSubsetSize O : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (orbitSubsetSize O : ℝ) := by exact_mod_cast one_le_orbitSubsetSize O
  have h2 : (orbitSubsetSize O : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast orbitSubsetSize_lt_card O
  have hoc : (0 : ℝ) < orbitCard O := Nat.cast_pos.mpr (orbitCard_pos O)
  exact mul_pos hoc (by nlinarith [Real.exp_pos ε])

private lemma transitiveOrbitWeight_pos {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] (ε : ℝ) (O : ProperSubsetOrbit G X) :
    0 < transitiveOrbitWeight G ε O := by
  have hm : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_orbitSubsetSize O)).trans
      (orbitSubsetSize_lt_card O)
  exact div_pos hm (transitiveOrbitWeight_denom_pos ε O)

private lemma transitiveOrbitWeight_mul_orbitStaircaseWeight {G : Type*} {X : Type u} [Group G]
    [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X] (ε : ℝ)
    (O_in : InputOrbit G X) (O : ProperSubsetOrbit G X) :
    transitiveOrbitWeight G ε O * orbitStaircaseWeight ε O_in O = 1 := by
  have hden := transitiveOrbitWeight_denom_pos ε O
  rw [transitiveOrbitWeight_def, div_mul_eq_mul_div,
    orbitStaircaseWeight_eq_of_isPretransitive ε O_in O, div_self hden.ne']

/-- Single-orbit staircase channel $w_{\mathcal{O}} S_{X, \mathcal{O}, \varepsilon}$ under a
transitive group action of $G$ on $X$. -/
@[expose] noncomputable def orbitStaircaseChannel {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 ≤ ε)
    (O : ProperSubsetOrbit G X) : FiniteChannel X where
  Out := ProperSubsetOrbitMem O
  matrix := Matrix.of fun y x ↦ transitiveOrbitWeight G ε O * staircaseMatrix X ε y.1 x
  nonneg y x := by
    refine mul_nonneg (transitiveOrbitWeight_pos ε O).le (zero_le_one.trans ?_)
    by_cases hx : x ∈ y.1.1
    · rw [staircaseMatrix_of_mem ε hx]; exact Real.one_le_exp hε
    · rw [staircaseMatrix_of_notMem ε hx]
  col_sum x := by
    simp only [Matrix.of_apply, ← Finset.mul_sum, ← orbitStaircaseWeight_mk_eq_sum]
    exact transitiveOrbitWeight_mul_orbitStaircaseWeight ε
      (Quotient.mk (MulAction.orbitRel G X) x) O

@[simp, grind =] theorem orbitStaircaseChannel_out {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 ≤ ε)
    (O : ProperSubsetOrbit G X) :
    (orbitStaircaseChannel hε O).Out = ProperSubsetOrbitMem O := by rfl

@[simp, grind =] theorem orbitStaircaseChannel_matrix_apply {G : Type*} {X : Type u} [Group G]
    [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 ≤ ε)
    (O : ProperSubsetOrbit G X) (y : ProperSubsetOrbitMem O) (x : X) :
    (orbitStaircaseChannel hε O).matrix y x =
      transitiveOrbitWeight G ε O * staircaseMatrix X ε y.1 x := by rfl

/-- For $\varepsilon \ge 0$, every `orbitStaircaseChannel hε O` is $\varepsilon$-locally
differentially private. -/
theorem orbitStaircaseChannel_isEpsLDP {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 ≤ ε)
    (O : ProperSubsetOrbit G X) : (orbitStaircaseChannel hε O).IsEpsLDP ε := by
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [FiniteChannel.isEpsLDP_iff]
  intro x x' y
  have hw : 0 ≤ transitiveOrbitWeight G ε O := (transitiveOrbitWeight_pos ε O).le
  have hdiff : 0 ≤ Real.exp ε * staircaseMatrix X ε y.1 x - staircaseMatrix X ε y.1 x' := by
    by_cases hx : x ∈ y.1.1 <;> by_cases hx' : x' ∈ y.1.1 <;>
      simp only [staircaseMatrix_of_mem, staircaseMatrix_of_notMem, hx, hx',
        not_false_eq_true] <;> nlinarith
  have hEq : Real.exp ε * (orbitStaircaseChannel hε O).matrix y x -
      (orbitStaircaseChannel hε O).matrix y x' =
      transitiveOrbitWeight G ε O *
        (Real.exp ε * staircaseMatrix X ε y.1 x - staircaseMatrix X ε y.1 x') := by
    let y' : ProperSubsetOrbitMem O := y
    change Real.exp ε * (orbitStaircaseChannel hε O).matrix y' x -
        (orbitStaircaseChannel hε O).matrix y' x' = _
    rw [orbitStaircaseChannel_matrix_apply hε O y' x,
      orbitStaircaseChannel_matrix_apply hε O y' x']
    ring
  exact hEq ▸ mul_nonneg hw hdiff

private noncomputable def vertexGInvPolytope {G : Type*} {X : Type u} [Group G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (ε : ℝ) (O : ProperSubsetOrbit G X) :
    GInvMaxLDPPolytope G X ε := by
  classical
  refine ⟨Pi.single O (transitiveOrbitWeight G ε O), mem_gInvMaxLDPPolytopeSet_iff.mpr ⟨?_, ?_⟩⟩
  · intro O'
    by_cases h : O' = O
    · subst h; simp [(transitiveOrbitWeight_pos ε O').le]
    · simp [Pi.single_eq_of_ne h]
  · intro O_in
    rw [Fintype.sum_eq_single O fun O' hO' ↦ by simp [Pi.single_eq_of_ne hO'], Pi.single_eq_same]
    exact transitiveOrbitWeight_mul_orbitStaircaseWeight ε O_in O

private lemma blackwellEquiv_vertex_orbitStaircaseChannel {G : Type*} {X : Type u} [Group G]
    [Fintype X] [Nontrivial X] [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ}
    (hε : 0 ≤ ε) (O : ProperSubsetOrbit G X) :
    BlackwellEquiv (gInvExtremalLDPChannel hε (vertexGInvPolytope ε O))
      (orbitStaircaseChannel hε O) := by
  classical
  let Rest : Type u := Σ O' : {O' : ProperSubsetOrbit G X // O' ≠ O}, ProperSubsetOrbitMem O'.1
  let e : (Σ O' : ProperSubsetOrbit G X, ProperSubsetOrbitMem O') ≃
      ProperSubsetOrbitMem O ⊕ Rest :=
    { toFun := fun z ↦ if h : z.1 = O then Sum.inl (h ▸ z.2) else Sum.inr ⟨⟨z.1, h⟩, z.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl y => ⟨O, y⟩
        | Sum.inr r => ⟨r.1.1, r.2⟩
      left_inv := fun ⟨O', y⟩ ↦ by dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun s ↦ by
        rcases s with y | ⟨⟨O', hO'⟩, y⟩ <;> dsimp only
        · simp
        · simp [hO'] }
  have hrel : (gInvExtremalLDPChannel hε (vertexGInvPolytope ε O)).relabel e =
      (orbitStaircaseChannel hε O).zeroPad (Y := Rest) := by
    refine finiteChannel_eq_of_out_eq rfl fun s x ↦ ?_
    rcases s with y | ⟨⟨O', hO'⟩, y⟩
    · change (vertexGInvPolytope ε O).1 O * staircaseMatrix X ε y.1 x =
        transitiveOrbitWeight G ε O * staircaseMatrix X ε y.1 x
      simp [vertexGInvPolytope]
    · change (vertexGInvPolytope ε O).1 O' * staircaseMatrix X ε y.1 x = 0
      simp [vertexGInvPolytope, Pi.single_eq_of_ne hO']
  exact (blackwellEquiv_relabel _ e).trans
    (hrel ▸ blackwellEquiv_zeroPad (Y := Rest) (orbitStaircaseChannel hε O))

/-- For $\varepsilon > 0$ under a transitive action of $G$ on a nontrivial finite alphabet $X$,
every `orbitStaircaseChannel hε.le O` belongs to `gInvMaxLDPChannels G X ε`. -/
theorem orbitStaircaseChannel_mem_gInvMaxLDPChannels {G : Type*} {X : Type u} [Group G] [Fintype X]
    [Nontrivial X] [MulAction G X] [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 < ε)
    (O : ProperSubsetOrbit G X) :
    orbitStaircaseChannel hε.le O ∈ gInvMaxLDPChannels G X ε := by
  have hv_mem := gInvExtremalLDPChannel_mem_gInvMaxLDPChannels hε (vertexGInvPolytope ε O)
  have heq := blackwellEquiv_vertex_orbitStaircaseChannel hε.le O
  have hldp := orbitStaircaseChannel_isEpsLDP hε.le O
  have hmax : orbitStaircaseChannel hε.le O ∈ maxLDPChannels X ε :=
    mem_maxLDPChannels_iff.mpr <|
      IsMaximalIn.of_blackwellEquiv
        (mem_maxLDPChannels_iff.mp (mem_gInvMaxLDPChannels_iff.mp hv_mem).1)
        (mem_epsLDPChannels_iff.mpr hldp) heq
  let σ : GroupActionOn G (ProperSubsetOrbitMem O) :=
    { act := fun g y ↦ actOrbitMemEquiv O g y
      one_act := fun ⟨y, hy⟩ ↦ by simp [actOrbitMemEquiv]
      mul_act := fun g h ⟨y, hy⟩ ↦ by simp [actOrbitMemEquiv, actProperSubset_mul] }
  have hginv : (orbitStaircaseChannel hε.le O).IsGInvariant G := by
    refine FiniteChannel.isGInvariant_iff.mpr ⟨σ, FiniteChannel.isGInvariantWRT_iff.mpr fun g ↦ ?_⟩
    ext y x
    let y₀ : ProperSubsetOrbitMem O := y
    have h1 : actMatrix σ g (orbitStaircaseChannel hε.le O).matrix y x =
        (orbitStaircaseChannel hε.le O).matrix (σ.act g⁻¹ y₀) (g⁻¹ • x) :=
      actMatrix_apply σ g (orbitStaircaseChannel hε.le O).matrix y₀ x
    have h2 : (orbitStaircaseChannel hε.le O).matrix (σ.act g⁻¹ y₀) (g⁻¹ • x) =
        transitiveOrbitWeight G ε O *
          staircaseMatrix X ε (actProperSubset g⁻¹ y₀.1) (g⁻¹ • x) := rfl
    have h3 : transitiveOrbitWeight G ε O *
          staircaseMatrix X ε (actProperSubset g⁻¹ y₀.1) (g⁻¹ • x) =
        transitiveOrbitWeight G ε O * staircaseMatrix X ε y₀.1 x :=
      congrArg (transitiveOrbitWeight G ε O * ·) (staircaseMatrix_actProperSubset_inv ε g y₀.1 x)
    have h4 : transitiveOrbitWeight G ε O * staircaseMatrix X ε y₀.1 x =
        (orbitStaircaseChannel hε.le O).matrix y x := rfl
    exact ((h1.trans h2).trans h3).trans h4
  exact mem_gInvMaxLDPChannels_iff.mpr ⟨hmax,
    mem_gInvLDPChannels_iff.mpr ⟨mem_epsLDPChannels_iff.mpr hldp, hginv⟩⟩

private def weightedSimplex {n : Type*} [Fintype n] (r : n → ℝ) : Set (n → ℝ) :=
  {w : n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1}

private lemma mem_weightedSimplex_iff {n : Type*} [Fintype n] {r w : n → ℝ} :
    w ∈ weightedSimplex r ↔ (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1 := by rfl

private lemma convex_weightedSimplex {n : Type*} [Fintype n] (r : n → ℝ) :
    Convex ℝ (weightedSimplex r) := fun x hx y hy a b ha hb hab ↦ by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hlin : ∑ i : n, (a • x + b • y) i * r i =
      a * (∑ i : n, x i * r i) + b * (∑ i : n, y i * r i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hlin, hx.2, hy.2, mul_one, mul_one, hab]

private lemma exists_min_weightedSimplex_of_concaveOn {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {r : n → ℝ} (hr : ∀ i, 0 < r i) {f : (n → ℝ) → ℝ}
    (hf : ConcaveOn ℝ (weightedSimplex r) f) :
    ∃ i : n, Pi.single i (1 / r i) ∈ weightedSimplex r ∧
      ∀ w ∈ weightedSimplex r, f (Pi.single i (1 / r i)) ≤ f w := by
  have hmem : ∀ i : n, Pi.single i (1 / r i) ∈ weightedSimplex r := fun i ↦
    ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji, (hr i).le],
     by rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [Pi.single_eq_of_ne hji]),
          Pi.single_eq_same, one_div_mul_cancel (hr i).ne']⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : n ↦ f (Pi.single i (1 / r i))) Finset.univ_nonempty
  refine ⟨i₀, hmem i₀, fun w hw ↦ ?_⟩
  have hw_decomp : ∑ i ∈ Finset.univ, (w i * r i) • Pi.single i (1 / r i) = w := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_assoc,
      mul_one_div_cancel (hr j).ne', mul_one]
  have hjensen := hf.le_map_sum
    (fun i _ ↦ mul_nonneg (hw.1 i) (hr i).le) hw.2 (fun i _ ↦ hmem i)
  rw [hw_decomp] at hjensen
  have hmin_le : f (Pi.single i₀ (1 / r i₀)) ≤
      ∑ i ∈ Finset.univ, (w i * r i) • f (Pi.single i (1 / r i)) := by
    calc f (Pi.single i₀ (1 / r i₀))
        = (∑ i ∈ Finset.univ, w i * r i) * f (Pi.single i₀ (1 / r i₀)) := by
            rw [hw.2, one_mul]
      _ = ∑ i ∈ Finset.univ, (w i * r i) * f (Pi.single i₀ (1 / r i₀)) := Finset.sum_mul ..
      _ ≤ ∑ i ∈ Finset.univ, (w i * r i) • f (Pi.single i (1 / r i)) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hi₀_min i hi)
              (mul_nonneg (hw.1 i) (hr i).le)
  exact hmin_le.trans hjensen

/-- When a finite group $G$ acts transitively on a nontrivial finite alphabet $X$, $\varepsilon >
0$, and $R^*$ is $G$-invariant and satisfies the data-processing inequality, direct-sum
quasi-convexity, and concavity on fixed output alphabets, there exists a proper-subset orbit
$\mathcal{O} \in \mathcal{B}(X) / G$ whose single-orbit staircase channel
`orbitStaircaseChannel hε.le O` attains $\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R^*(Q)$. -/
theorem exists_orbitStaircaseChannel_eq_sInf {G : Type*} {X : Type u}
    [Group G] [Finite G] [Fintype X] [Nontrivial X] [MulAction G X]
    [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 < ε) {Rstar : FiniteChannel X → ℝ}
    (hdpi : SatisfiesDPI Rstar) (hginv : IsGInvariantMap G Rstar)
    (hdsq : SatisfiesDSQCVX Rstar) (hccv : SatisfiesCCV Rstar) :
    ∃ O : ProperSubsetOrbit G X,
      Rstar (orbitStaircaseChannel hε.le O) = sInf (Rstar '' epsLDPChannels X ε) := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let O_in₀ : InputOrbit G X := Quotient.mk (MulAction.orbitRel G X) x₀
  let r : ProperSubsetOrbit G X → ℝ := fun O ↦ 1 / transitiveOrbitWeight G ε O
  have hr_pos : ∀ O : ProperSubsetOrbit G X, 0 < r O :=
    fun O ↦ one_div_pos.mpr (transitiveOrbitWeight_pos ε O)
  have hr_eq : ∀ (O_in : InputOrbit G X) (O : ProperSubsetOrbit G X),
      orbitStaircaseWeight ε O_in O = r O := fun O_in O ↦
    eq_one_div_of_mul_eq_one_right (transitiveOrbitWeight_mul_orbitStaircaseWeight ε O_in O)
  have hpoly_iff : ∀ w : ProperSubsetOrbit G X → ℝ,
      w ∈ gInvMaxLDPPolytopeSet G X ε ↔ w ∈ weightedSimplex r := fun w ↦ by
    rw [mem_gInvMaxLDPPolytopeSet_iff, mem_weightedSimplex_iff]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h O_in ↦ ?_⟩
    · simpa [hr_eq O_in₀] using h O_in₀
    · simpa [hr_eq O_in] using h
  let f : (ProperSubsetOrbit G X → ℝ) → ℝ := fun w ↦
    if hw : w ∈ gInvMaxLDPPolytopeSet G X ε then
      Rstar (gInvExtremalLDPChannel hε.le ⟨w, hw⟩)
    else 0
  have hf_ccv : ConcaveOn ℝ (weightedSimplex r) f := by
    refine ⟨convex_weightedSimplex r, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
    have hw₁' : w₁ ∈ gInvMaxLDPPolytopeSet G X ε := (hpoly_iff w₁).mpr hw₁
    have hw₂' : w₂ ∈ gInvMaxLDPPolytopeSet G X ε := (hpoly_iff w₂).mpr hw₂
    have hw' : a • w₁ + b • w₂ ∈ gInvMaxLDPPolytopeSet G X ε :=
      (hpoly_iff _).mpr (convex_weightedSimplex r hw₁ hw₂ ha hb hab)
    simp only [f, hw₁', hw₂', hw', ↓reduceDIte]
    let Y : Type u := Σ O : ProperSubsetOrbit G X, ProperSubsetOrbitMem O
    let J : Type u := ULift.{u} Bool
    let p : J → ℝ := fun j ↦ if j.down then a else b
    have hp_nn : ∀ j : J, 0 ≤ p j := fun j ↦ by cases h : j.down <;> simp [p, h, ha, hb]
    have hp_sum : ∑ j : J, p j = 1 := by
      rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_bool]
      exact hab
    let Qmat : J → Matrix Y X ℝ := fun j ↦
      if j.down then (gInvExtremalLDPChannel hε.le ⟨w₁, hw₁'⟩).matrix
      else (gInvExtremalLDPChannel hε.le ⟨w₂, hw₂'⟩).matrix
    have hQmat : ∀ j : J, IsChannelMatrix (Qmat j) := fun j ↦ by
      cases h : j.down <;> simp only [Qmat, h]
      · exact (gInvExtremalLDPChannel hε.le ⟨w₂, hw₂'⟩).isChannelMatrix
      · exact (gInvExtremalLDPChannel hε.le ⟨w₁, hw₁'⟩).isChannelMatrix
    have hccv_ineq := satisfiesCCV_iff.mp hccv p hp_nn hp_sum Qmat hQmat
    rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_bool] at hccv_ineq
    have hT : FiniteChannel.ofMatrix (Qmat (ULift.up true)) (hQmat (ULift.up true)) =
        gInvExtremalLDPChannel hε.le ⟨w₁, hw₁'⟩ :=
      finiteChannel_eq_of_out_eq rfl fun _ _ ↦ rfl
    have hF : FiniteChannel.ofMatrix (Qmat (ULift.up false)) (hQmat (ULift.up false)) =
        gInvExtremalLDPChannel hε.le ⟨w₂, hw₂'⟩ :=
      finiteChannel_eq_of_out_eq rfl fun _ _ ↦ rfl
    have hCC : FiniteChannel.convexComb p hp_nn hp_sum Qmat hQmat =
        gInvExtremalLDPChannel hε.le ⟨a • w₁ + b • w₂, hw'⟩ := by
      refine finiteChannel_eq_of_out_eq rfl fun z x ↦ ?_
      change (∑ j : J, p j * Qmat j z x) =
        (a * w₁ z.1 + b * w₂ z.1) * staircaseMatrix X ε z.2.1 x
      rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_bool]
      have hTT : p (Equiv.ulift.symm true) = a := rfl
      have hFF : p (Equiv.ulift.symm false) = b := rfl
      have hQT : Qmat (Equiv.ulift.symm true) z x =
          w₁ z.1 * staircaseMatrix X ε z.2.1 x := rfl
      have hQF : Qmat (Equiv.ulift.symm false) z x =
          w₂ z.1 * staircaseMatrix X ε z.2.1 x := rfl
      rw [hTT, hFF, hQT, hQF]
      ring
    have hT' : Qmat (Equiv.ulift.symm true) = Qmat (ULift.up true) := rfl
    have hF' : Qmat (Equiv.ulift.symm false) = Qmat (ULift.up false) := rfl
    have hpT : p (Equiv.ulift.symm true) = a := rfl
    have hpF : p (Equiv.ulift.symm false) = b := rfl
    change p (Equiv.ulift.symm true) *
        Rstar (FiniteChannel.ofMatrix (Qmat (Equiv.ulift.symm true))
          (hQmat (Equiv.ulift.symm true))) +
        p (Equiv.ulift.symm false) *
          Rstar (FiniteChannel.ofMatrix (Qmat (Equiv.ulift.symm false))
            (hQmat (Equiv.ulift.symm false))) ≤
      Rstar (FiniteChannel.convexComb p hp_nn hp_sum Qmat hQmat) at hccv_ineq
    have hT'' : FiniteChannel.ofMatrix (Qmat (Equiv.ulift.symm true))
        (hQmat (Equiv.ulift.symm true)) = gInvExtremalLDPChannel hε.le ⟨w₁, hw₁'⟩ :=
      finiteChannel_eq_of_out_eq rfl fun _ _ ↦ rfl
    have hF'' : FiniteChannel.ofMatrix (Qmat (Equiv.ulift.symm false))
        (hQmat (Equiv.ulift.symm false)) = gInvExtremalLDPChannel hε.le ⟨w₂, hw₂'⟩ :=
      finiteChannel_eq_of_out_eq rfl fun _ _ ↦ rfl
    rw [hT'', hF'', hCC, hpT, hpF] at hccv_ineq
    simpa only [smul_eq_mul] using hccv_ineq
  have : Nonempty (ProperSubsetOrbit G X) := ProperSubsetOrbit.nonempty
  obtain ⟨O₀, hO₀_mem, hO₀_min⟩ := exists_min_weightedSimplex_of_concaveOn hr_pos hf_ccv
  refine ⟨O₀, ?_⟩
  have hO₀_le_sInf : Rstar (orbitStaircaseChannel hε.le O₀) ≤
      sInf (Rstar '' epsLDPChannels X ε) := by
    rw [sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope hε hdpi hginv hdsq]
    have _ : Nonempty (GInvMaxLDPPolytope G X ε) := ⟨vertexGInvPolytope ε O₀⟩
    refine le_ciInf fun w ↦ ?_
    have hw_min := hO₀_min w.1 ((hpoly_iff w.1).mp w.2)
    have h1div : 1 / r O₀ = transitiveOrbitWeight G ε O₀ := one_div_one_div _
    have hv_mem' : Pi.single O₀ (1 / r O₀) ∈ gInvMaxLDPPolytopeSet G X ε :=
      (hpoly_iff _).mpr hO₀_mem
    simp only [f, hv_mem', w.2, ↓reduceDIte] at hw_min
    have hv_eq : (⟨Pi.single O₀ (1 / r O₀), hv_mem'⟩ : GInvMaxLDPPolytope G X ε) =
        vertexGInvPolytope ε O₀ := by ext O'; simp [vertexGInvPolytope, h1div]
    rw [hv_eq, hdpi.eq_of_blackwellEquiv (blackwellEquiv_vertex_orbitStaircaseChannel hε.le O₀)]
      at hw_min
    exact hw_min
  have hsInf_le : sInf (Rstar '' epsLDPChannels X ε) ≤ Rstar (orbitStaircaseChannel hε.le O₀) :=
    csInf_le (hdpi.bddBelow _) ⟨_, mem_epsLDPChannels_iff.mpr
      (orbitStaircaseChannel_isEpsLDP hε.le O₀), rfl⟩
  exact le_antisymm hO₀_le_sInf hsInf_le

/-- Finite orbit-minimization formula for optimal PUT under a transitive finite group action and
concavity: $\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R^*(Q) =
\min_{\mathcal{O} \in \mathcal{B}(X)/G} R^*(w_{\mathcal{O}} S_{X, \mathcal{O}, \varepsilon})$. -/
theorem sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel {G : Type*} {X : Type u}
    [Group G] [Finite G] [Fintype X] [Nontrivial X] [MulAction G X]
    [MulAction.IsPretransitive G X] {ε : ℝ} (hε : 0 < ε) {Rstar : FiniteChannel X → ℝ}
    (hdpi : SatisfiesDPI Rstar) (hginv : IsGInvariantMap G Rstar)
    (hdsq : SatisfiesDSQCVX Rstar) (hccv : SatisfiesCCV Rstar) :
    sInf (Rstar '' epsLDPChannels X ε) =
      Finset.univ.inf' ProperSubsetOrbit.univ_nonempty
        (fun O : ProperSubsetOrbit G X ↦ Rstar (orbitStaircaseChannel hε.le O)) := by
  obtain ⟨O₀, hO₀⟩ := exists_orbitStaircaseChannel_eq_sInf hε hdpi hginv hdsq hccv
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' ProperSubsetOrbit.univ_nonempty _ fun O _ ↦ ?_
    exact csInf_le (hdpi.bddBelow _)
      ⟨_, mem_epsLDPChannels_iff.mpr (orbitStaircaseChannel_isEpsLDP hε.le O), rfl⟩
  · rw [← hO₀]
    exact Finset.inf'_le (fun O : ProperSubsetOrbit G X ↦ Rstar (orbitStaircaseChannel hε.le O))
      (Finset.mem_univ O₀)

/-! ### 3. Subset selection mechanism under symmetric-group invariance (Remark 6) -/

/-- Normalization weight $w_k = \frac{m}{\binom{m}{k} (k e^\varepsilon + m - k)}$ of the $k$-subset
selection mechanism on an alphabet of size $m$. -/
@[expose] noncomputable def subsetSelectionWeight (m : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  (m : ℝ) / ((Nat.choose m k : ℝ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)))

private lemma card_kSubsets_eq_choose (X : Type u) [Fintype X] (k : ℕ) :
    Fintype.card {y : Finset X // y.card = k} = Nat.choose (Fintype.card X) k := by
  classical
  have hfilt : (Finset.univ : Finset (Finset X)).filter (fun y : Finset X ↦ y.card = k) =
      Finset.powersetCard k (Finset.univ : Finset X) := by
    ext y; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_univ]

private lemma subsetSelectionWeight_pos {m k : ℕ} (ε : ℝ) (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    0 < subsetSelectionWeight m ε k := by
  have hm : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hk₂.le)
  have hchoose : (0 : ℝ) < Nat.choose m k := Nat.cast_pos.mpr (Nat.choose_pos hk₂.le)
  have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hk₂' : (k : ℝ) < m := by exact_mod_cast hk₂
  exact div_pos hm (mul_pos hchoose (by nlinarith [Real.exp_pos ε]))

private lemma exists_perm_actProperSubset_eq_of_card_eq {X : Type u} [Fintype X]
    {y₁ y₂ : ProperSubset X} (hcard : y₁.1.card = y₂.1.card) :
    ∃ σ : Equiv.Perm X, actProperSubset σ y₁ = y₂ := by
  classical
  let e₁ : {x : X // x ∈ y₁.1} ≃ {x : X // x ∈ y₂.1} :=
    Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : {x : X // x ∉ y₁.1} ≃ {x : X // x ∉ y₂.1} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let σ : Equiv.Perm X :=
    (Equiv.sumCompl (· ∈ y₁.1)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ y₂.1)))
  refine ⟨σ, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    dsimp [actProperSubset] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    change σ w ∈ y₂.1
    dsimp [σ]
    rw [Equiv.sumCompl_symm_apply_of_pos hw]
    exact (e₁ ⟨w, hw⟩).2
  · rw [card_actProperSubset, hcard]

private def permOrbitMemEquivKSubsets {X : Type u} [Fintype X]
    (O : ProperSubsetOrbit (Equiv.Perm X) X) :
    ProperSubsetOrbitMem O ≃ {y : Finset X // y.card = orbitSubsetSize O} :=
  let k := orbitSubsetSize O
  have hk₁ := one_le_orbitSubsetSize O
  have hk₂ := orbitSubsetSize_lt_card O
  have hmem_iff : ∀ y : ProperSubset X,
      Quotient.mk (@MulAction.orbitRel (Equiv.Perm X) (ProperSubset X) _
        (instMulActionProperSubset (Equiv.Perm X) X)) y = O ↔ y.1.card = k := fun y ↦ by
    refine ⟨fun hy ↦ (orbitSubsetSize_mk (G := Equiv.Perm X) y).symm.trans
      (congrArg orbitSubsetSize hy), fun hcard ↦ ?_⟩
    obtain ⟨y₀, hy₀⟩ := instNonemptyProperSubsetOrbitMem O
    have hy₀_card : y₀.1.card = k :=
      (orbitSubsetSize_mk (G := Equiv.Perm X) y₀).symm.trans (congrArg orbitSubsetSize hy₀)
    obtain ⟨σ, hσ⟩ := exists_perm_actProperSubset_eq_of_card_eq (hy₀_card.trans hcard.symm)
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨σ, hσ⟩)).trans hy₀
  { toFun := fun y ↦ ⟨y.1.1, (hmem_iff y.1).mp y.2⟩
    invFun := fun s ↦ ⟨⟨s.1, Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans_eq
      s.2.symm)), fun huniv ↦ hk₂.ne (by simpa [huniv] using s.2.symm)⟩,
      (hmem_iff _).mpr s.2⟩
    left_inv := fun y ↦ by ext x; rfl
    right_inv := fun s ↦ by ext x; rfl }

private lemma sum_subsetSelection_col {X : Type u} [Fintype X] (ε : ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X) (x : X) :
    ∑ y : {y : Finset X // y.card = k},
      subsetSelectionWeight (Fintype.card X) ε k *
        (let _ := Classical.decPred (· ∈ y.1); if x ∈ y.1 then Real.exp ε else 1) = 1 := by
  classical
  have : MulAction.IsPretransitive (Equiv.Perm X) X :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, by simp [Equiv.Perm.smul_def]⟩⟩
  have hcard_pos : 0 < Fintype.card {y : Finset X // y.card = k} := by
    rw [card_kSubsets_eq_choose]
    exact Nat.choose_pos hk₂.le
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp hcard_pos
  let y₀ : ProperSubset X :=
    ⟨s₀.1, Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans_eq s₀.2.symm)),
      fun huniv ↦ hk₂.ne (by simpa [huniv] using s₀.2.symm)⟩
  let O : ProperSubsetOrbit (Equiv.Perm X) X := Quotient.mk _ y₀
  have hO_size : orbitSubsetSize O = k := s₀.2
  let e : ProperSubsetOrbitMem O ≃ {y : Finset X // y.card = k} :=
    (permOrbitMemEquivKSubsets O).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hO_size])
  have hoc : orbitCard O = Nat.choose (Fintype.card X) k := by
    rw [orbitCard_def, Fintype.card_congr e, card_kSubsets_eq_choose]
  have hw_eq : subsetSelectionWeight (Fintype.card X) ε k =
      transitiveOrbitWeight (Equiv.Perm X) ε O := by
    rw [transitiveOrbitWeight_def, subsetSelectionWeight, hoc, hO_size]
  rw [← e.sum_comp]
  have hterm : ∀ y : ProperSubsetOrbitMem O,
      subsetSelectionWeight (Fintype.card X) ε k *
        (let _ := Classical.decPred (· ∈ (e y).1); if x ∈ (e y).1 then Real.exp ε else 1) =
      transitiveOrbitWeight (Equiv.Perm X) ε O * staircaseMatrix X ε y.1 x := fun y ↦ by
    have hey : (e y).1 = y.1.1 := rfl
    rw [hw_eq, hey]
    congr 1
    dsimp only
    by_cases hx : x ∈ y.1.1
    · rw [staircaseMatrix_of_mem ε hx]
      split_ifs
      rfl
    · rw [staircaseMatrix_of_notMem ε hx]
      split_ifs
      rfl
  simp_rw [hterm, ← Finset.mul_sum, ← orbitStaircaseWeight_mk_eq_sum]
  exact transitiveOrbitWeight_mul_orbitStaircaseWeight ε
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm X) X) x) O

/-- The $k$-subset selection channel on $X$ ($1 \le k < |X|$), outputting a $k$-element subset
$y \subseteq X$ with transition probability $w_k e^\varepsilon$ if $x \in y$ and $w_k$ otherwise. -/
@[expose] noncomputable def subsetSelectionChannel (X : Type u) [Fintype X] {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X) : FiniteChannel X where
  Out := {y : Finset X // y.card = k}
  matrix := Matrix.of fun y x ↦
    subsetSelectionWeight (Fintype.card X) ε k *
      (let _ := Classical.decPred (· ∈ y.1); if x ∈ y.1 then Real.exp ε else 1)
  nonneg y x := by
    refine mul_nonneg (subsetSelectionWeight_pos ε hk₁ hk₂).le (zero_le_one.trans ?_)
    dsimp only
    split_ifs
    · exact Real.one_le_exp hε
    · exact le_rfl
  col_sum x := by exact sum_subsetSelection_col ε hk₁ hk₂ x

@[simp, grind =] theorem subsetSelectionChannel_out (X : Type u) [Fintype X] {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X) :
    (subsetSelectionChannel X hε k hk₁ hk₂).Out = {y : Finset X // y.card = k} := by rfl

@[simp, grind =] theorem subsetSelectionChannel_matrix_apply (X : Type u) [Fintype X] {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X)
    (y : {y : Finset X // y.card = k}) (x : X) :
    (subsetSelectionChannel X hε k hk₁ hk₂).matrix y x =
      subsetSelectionWeight (Fintype.card X) ε k *
        (let _ := Classical.decPred (· ∈ y.1); if x ∈ y.1 then Real.exp ε else 1) := by rfl

/-- For $\varepsilon \ge 0$ and $1 \le k < |X|$, `subsetSelectionChannel X hε k hk₁ hk₂` belongs
to `epsLDPChannels X ε`. -/
theorem subsetSelectionChannel_mem_epsLDPChannels (X : Type u) [Fintype X] {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X) :
    subsetSelectionChannel X hε k hk₁ hk₂ ∈ epsLDPChannels X ε := by
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hw : 0 ≤ subsetSelectionWeight (Fintype.card X) ε k :=
    (subsetSelectionWeight_pos ε hk₁ hk₂).le
  rw [mem_epsLDPChannels_iff, FiniteChannel.isEpsLDP_iff]
  intro x x' y
  let y' : {y : Finset X // y.card = k} := y
  change 0 ≤ Real.exp ε * (subsetSelectionChannel X hε k hk₁ hk₂).matrix y' x -
    (subsetSelectionChannel X hε k hk₁ hk₂).matrix y' x'
  rw [subsetSelectionChannel_matrix_apply, subsetSelectionChannel_matrix_apply]
  dsimp only
  split_ifs
  · have h1 : Real.exp ε * (subsetSelectionWeight (Fintype.card X) ε k * Real.exp ε) -
        subsetSelectionWeight (Fintype.card X) ε k * Real.exp ε =
        subsetSelectionWeight (Fintype.card X) ε k * Real.exp ε * (Real.exp ε - 1) := by ring
    rw [h1]
    exact mul_nonneg (mul_nonneg hw (Real.exp_pos ε).le) (sub_nonneg.mpr hexp)
  · have h1 : Real.exp ε * (subsetSelectionWeight (Fintype.card X) ε k * Real.exp ε) -
        subsetSelectionWeight (Fintype.card X) ε k * 1 =
        subsetSelectionWeight (Fintype.card X) ε k * (Real.exp ε * Real.exp ε - 1) := by ring
    rw [h1]
    exact mul_nonneg hw (by nlinarith)
  · have h1 : Real.exp ε * (subsetSelectionWeight (Fintype.card X) ε k * 1) -
        subsetSelectionWeight (Fintype.card X) ε k * Real.exp ε = 0 := by ring
    rw [h1]
  · have h1 : Real.exp ε * (subsetSelectionWeight (Fintype.card X) ε k * 1) -
        subsetSelectionWeight (Fintype.card X) ε k * 1 =
        subsetSelectionWeight (Fintype.card X) ε k * (Real.exp ε - 1) := by ring
    rw [h1]
    exact mul_nonneg hw (sub_nonneg.mpr hexp)

private lemma blackwellEquiv_orbitStaircase_subsetSelection {X : Type u} [Fintype X]
    [MulAction.IsPretransitive (Equiv.Perm X) X] {ε : ℝ} (hε : 0 ≤ ε)
    (O : ProperSubsetOrbit (Equiv.Perm X) X) :
    BlackwellEquiv (orbitStaircaseChannel (G := Equiv.Perm X) hε O)
      (subsetSelectionChannel X hε (orbitSubsetSize O)
        (one_le_orbitSubsetSize O) (orbitSubsetSize_lt_card O)) := by
  let k := orbitSubsetSize O
  have hk₁ := one_le_orbitSubsetSize O
  have hk₂ := orbitSubsetSize_lt_card O
  let e := permOrbitMemEquivKSubsets O
  have hoc : orbitCard O = Nat.choose (Fintype.card X) k := by
    rw [orbitCard_def, Fintype.card_congr e, card_kSubsets_eq_choose]
  have hw_eq : transitiveOrbitWeight (Equiv.Perm X) ε O =
      subsetSelectionWeight (Fintype.card X) ε k := by
    rw [transitiveOrbitWeight_def, subsetSelectionWeight, hoc]
  have hrel : (orbitStaircaseChannel (G := Equiv.Perm X) hε O).relabel e =
      subsetSelectionChannel X hε k hk₁ hk₂ := by
    refine finiteChannel_eq_of_out_eq rfl fun s x ↦ ?_
    change transitiveOrbitWeight (Equiv.Perm X) ε O * staircaseMatrix X ε (e.symm s).1 x =
      subsetSelectionWeight (Fintype.card X) ε k *
        (let _ := Classical.decPred (· ∈ s.1); if x ∈ s.1 then Real.exp ε else 1)
    rw [hw_eq]
    congr 1
    dsimp only
    by_cases hx : x ∈ s.1
    · have hx' : x ∈ (e.symm s).1.1 := hx
      rw [staircaseMatrix_of_mem ε hx']
      split_ifs
      rfl
    · have hx' : x ∉ (e.symm s).1.1 := hx
      rw [staircaseMatrix_of_notMem ε hx']
      split_ifs
      rfl
  exact hrel ▸ blackwellEquiv_relabel (orbitStaircaseChannel (G := Equiv.Perm X) hε O) e

/-- Under $\mathrm{Sym}(X)$-invariance (`IsGInvariantMap (Equiv.Perm X) Rstar`), the
data-processing inequality, direct-sum quasi-convexity, and concavity on fixed output alphabets on
a nontrivial finite alphabet $X$ with $\varepsilon > 0$, some $k$-subset selection channel
($1 \le k < |X|$) attains $\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R^*(Q)$ and minimizes $R^*$
among all subset selection channels. -/
theorem perm_sInf_epsLDPChannels_eq_subsetSelection {X : Type u} [Fintype X] [Nontrivial X]
    {ε : ℝ} (hε : 0 < ε) {Rstar : FiniteChannel X → ℝ}
    (hdpi : SatisfiesDPI Rstar) (hginv : IsGInvariantMap (Equiv.Perm X) Rstar)
    (hdsq : SatisfiesDSQCVX Rstar) (hccv : SatisfiesCCV Rstar) :
    ∃ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card X),
      Rstar (subsetSelectionChannel X hε.le k hk₁ hk₂) = sInf (Rstar '' epsLDPChannels X ε) ∧
        ∀ (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j < Fintype.card X),
          Rstar (subsetSelectionChannel X hε.le k hk₁ hk₂) ≤
            Rstar (subsetSelectionChannel X hε.le j hj₁ hj₂) := by
  classical
  have htrans : MulAction.IsPretransitive (Equiv.Perm X) X :=
    ⟨fun x y ↦ ⟨Equiv.swap x y, by simp [Equiv.Perm.smul_def]⟩⟩
  obtain ⟨O, hO⟩ := exists_orbitStaircaseChannel_eq_sInf (G := Equiv.Perm X)
    hε hdpi hginv hdsq hccv
  let k := orbitSubsetSize O
  have hk₁ := one_le_orbitSubsetSize O
  have hk₂ := orbitSubsetSize_lt_card O
  have heq := blackwellEquiv_orbitStaircase_subsetSelection hε.le O
  have hk_opt : Rstar (subsetSelectionChannel X hε.le k hk₁ hk₂) =
      sInf (Rstar '' epsLDPChannels X ε) :=
    (hdpi.eq_of_blackwellEquiv heq).symm.trans hO
  refine ⟨k, hk₁, hk₂, hk_opt, fun j hj₁ hj₂ ↦ ?_⟩
  rw [hk_opt]
  exact csInf_le (hdpi.bddBelow _)
    ⟨_, subsetSelectionChannel_mem_epsLDPChannels X hε.le j hj₁ hj₂, rfl⟩

/-! ### 4. Concrete non-degenerate witness on `Fin 3` with `Equiv.Perm (Fin 3)` symmetry -/

/-- Unconditional non-degenerate joint-hypothesis witness on $X = \mathrm{Fin}\ 3$, non-abelian
$G = \mathrm{Sym}(\mathrm{Fin}\ 3)$, and $\varepsilon = 1$, witnessing nonemptiness of
`GInvMaxLDPPolytope`, `gInvExtremalLDPChannel_mem_gInvMaxLDPChannels` on a concrete orbit
weight, `orbitStaircaseChannel_mem_gInvMaxLDPChannels`, `subsetSelectionChannel` privacy, and
the optimal PUT reductions (`sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope`,
`sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel`, and
`perm_sInf_epsLDPChannels_eq_subsetSelection`). -/
theorem nonvacuity_groupInvariantPUT :
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
    Nonempty (GInvMaxLDPPolytope (Equiv.Perm (Fin 3)) (Fin 3) 1) ∧
    (∃ (w : GInvMaxLDPPolytope (Equiv.Perm (Fin 3)) (Fin 3) 1)
      (O : ProperSubsetOrbit (Equiv.Perm (Fin 3)) (Fin 3)),
      0 < w.1 O ∧
      gInvExtremalLDPChannel zero_le_one w ∈ gInvMaxLDPChannels (Equiv.Perm (Fin 3)) (Fin 3) 1 ∧
      orbitStaircaseChannel zero_le_one O ∈ gInvMaxLDPChannels (Equiv.Perm (Fin 3)) (Fin 3) 1) ∧
    subsetSelectionChannel (Fin 3) zero_le_one 1 (by omega) (by decide) ∈
      epsLDPChannels (Fin 3) 1 ∧
    (∃ (S : DecisionScenario (Fin 3) (Fin 3) (Fin 3)) (prior : Measure (Fin 3))
      (_ : IsProbabilityMeasure prior),
      S.model 0 0 ≠ S.model 0 1 ∧ S.loss 0 0 ≠ S.loss 0 1 ∧
      sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1) =
        (⨅ w : GInvMaxLDPPolytope (Equiv.Perm (Fin 3)) (Fin 3) 1,
          S.optBayesRisk prior (gInvExtremalLDPChannel zero_le_one w)) ∧
      sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1) =
        Finset.univ.inf' ProperSubsetOrbit.univ_nonempty
          (fun O : ProperSubsetOrbit (Equiv.Perm (Fin 3)) (Fin 3) ↦
            S.optBayesRisk prior (orbitStaircaseChannel zero_le_one O)) ∧
      (∃ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin 3)),
        S.optBayesRisk prior (subsetSelectionChannel (Fin 3) zero_le_one k hk₁ hk₂) =
          sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1))) := by
  let y₀ : ProperSubset (Fin 3) := ⟨{0}, Finset.singleton_nonempty 0, fun h ↦ by
    have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ Finset.mem_univ 1
    simp at this⟩
  let O₀ : ProperSubsetOrbit (Equiv.Perm (Fin 3)) (Fin 3) := Quotient.mk _ y₀
  let w₀ : GInvMaxLDPPolytope (Equiv.Perm (Fin 3)) (Fin 3) 1 := vertexGInvPolytope 1 O₀
  have hw₀_pos : 0 < w₀.1 O₀ := by
    classical
    change 0 < (Pi.single O₀ (transitiveOrbitWeight (Equiv.Perm (Fin 3)) 1 O₀) :
      ProperSubsetOrbit (Equiv.Perm (Fin 3)) (Fin 3) → ℝ) O₀
    rw [Pi.single_eq_same]
    exact transitiveOrbitWeight_pos 1 O₀
  let S : DecisionScenario (Fin 3) (Fin 3) (Fin 3) :=
    { model := fun θ x ↦ if x = θ then 1 else 0
      model_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      model_sum := fun θ ↦ by simp
      model_measurable := fun _ ↦ Measurable.of_discrete
      loss := fun θ a ↦ if θ = a then 0 else 1
      loss_measurable := Measurable.of_discrete
      loss_bdd := ⟨1, fun _ _ ↦ by split_ifs <;> norm_num⟩ }
  let prior : Measure (Fin 3) := ((3 : ENNReal)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure prior := ⟨by
    simp only [prior, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hS_inv : S.IsGInvariant (Equiv.Perm (Fin 3)) :=
    DecisionScenario.isGInvariant_iff.mpr
      ⟨fun g θ x ↦ by simp [S, Equiv.Perm.smul_def, g.injective.eq_iff],
       fun g θ a ↦ by simp [S, Equiv.Perm.smul_def, g.injective.eq_iff]⟩
  have hpr_inv : IsGInvariantPrior (Equiv.Perm (Fin 3)) prior :=
    isGInvariantPrior_iff.mpr fun g B _ ↦ by
      simp only [prior, smul_apply, smul_eq_mul,
        Measure.count_injective_image (MulAction.injective g)]
  have : MeasurableConstSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨fun _ ↦ Measurable.of_discrete⟩
  obtain ⟨k, hk₁, hk₂, hk_opt, _⟩ := perm_sInf_epsLDPChannels_eq_subsetSelection zero_lt_one
    (S.optBayesRisk_satisfiesDPI prior) (S.optBayesRisk_isGInvariantMap hS_inv hpr_inv)
    (S.optBayesRisk_satisfiesDSQCVX prior) (S.optBayesRisk_satisfiesCCV prior)
  exact ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩, ⟨w₀⟩,
    ⟨w₀, O₀, hw₀_pos, gInvExtremalLDPChannel_mem_gInvMaxLDPChannels zero_lt_one w₀,
      orbitStaircaseChannel_mem_gInvMaxLDPChannels zero_lt_one O₀⟩,
    subsetSelectionChannel_mem_epsLDPChannels (Fin 3) zero_le_one 1 (by omega) (by decide),
    S, prior, hprob, by norm_num [S], by norm_num [S],
    sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope zero_lt_one
      (S.optBayesRisk_satisfiesDPI prior) (S.optBayesRisk_isGInvariantMap hS_inv hpr_inv)
      (S.optBayesRisk_satisfiesDSQCVX prior),
    sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel zero_lt_one
      (S.optBayesRisk_satisfiesDPI prior) (S.optBayesRisk_isGInvariantMap hS_inv hpr_inv)
      (S.optBayesRisk_satisfiesDSQCVX prior) (S.optBayesRisk_satisfiesCCV prior),
    ⟨k, hk₁, hk₂, hk_opt⟩⟩

end Papers.arxiv_2605_02319

end
