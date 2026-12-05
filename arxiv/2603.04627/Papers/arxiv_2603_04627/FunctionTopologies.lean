module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04627.Completion

/-!
# Function-Space Uniform Convergence Topologies and Special Cases

Formalization of `\label{CmpCntRmk}` (net characterizations of closedness, compactness, and
continuity) and Section 5 (`\label{TpUnfCnvDfn}`, lines 661–682, plus footnote 16–17) of Earnest
Akofor, *Completeness of topological spaces: An induction-free review* (`arXiv:2603.04627v1`,
`Completeness.tex`), verified under standard Lean axioms.

## Main declarations

- **Net characterizations (`\label{CmpCntRmk}`, Footnote 16)**:
  `BaseSpace.isClosed_iff_forall_tendsto`,
  `BaseSpace.compactSpace_iff_forall_directedNet_exists_subnet_tendsto`,
  `BaseSpace.continuous_iff_forall_tendsto`, `BaseSpace.topologicalSpace_le_iff_forall_tendsto`.
- **$\mathcal{Z}$-uniform convergence and topologies**:
  `BaseSpace.TendstoUniformlyOnBase`, `BaseSpace.TendstoUniformlyOnBaseSub`,
  `BaseSpace.TendstoUniformlyBase`, `BaseSpace.TendstoUniformlyBaseSub`,
  `BaseSpace.TendstoUniformlyOnFamily`, `BaseSpace.TendstoUniformlyOnFamilySub`,
  `BaseSpace.tendstoUniformlyBase_iff_singleton_univ`,
  `BaseSpace.tendstoUniformlyBase_iff_powerset`, `BaseSpace.IsUniformlyClosedOnFamily`,
  `BaseSpace.IsUniformlyClosedOnFamilyUniv`, `BaseSpace.homTube`,
  `BaseSpace.homUniformOnSubbase`, `BaseSpace.homUniformOnTopology`,
  `BaseSpace.homUniformOnSubTopology`, `BaseSpace.UniformOnSpace`,
  `BaseSpace.tendsto_homUniformOnTopology_iff`, `BaseSpace.tendsto_uniformOnSpace_iff`,
  `BaseSpace.tendsto_homUniformOnSubTopology_iff`,
  `BaseSpace.isClosed_homUniformOnTopology_iff`, `BaseSpace.isClosed_uniformOnSpace_iff`,
  `BaseSpace.isClosed_homUniformOnSubTopology_iff`.
- **Literal box-type topology and Cantor counterexample**:
  `BaseSpace.boxUniformOnSubbase`, `BaseSpace.boxUniformOnTopology`,
  `BaseSpace.exists_isClosed_boxUniform_not_isUniformlyClosed_cantor`,
  `BaseSpace.boxUniformOnTopology_ne_homUniformTopology_cantor`.
- **Special cases ($\tau_{uc}$, $\tau_p$, $\tau_{cc}$, $\tau_{c_p c}$)**:
  `BaseSpace.homUniformTopology`, `BaseSpace.UniformSpaceFn`,
  `BaseSpace.tendsto_uniformSpaceFn_iff`, `BaseSpace.homUniformTopology_eq_powerset`,
  `BaseSpace.singletonFamily`, `BaseSpace.sUnion_singletonFamily_eq_univ`,
  `BaseSpace.homPointwiseTopology`, `BaseSpace.tendstoUniformlyOnBase_singleton_iff`,
  `BaseSpace.homPointwiseTopology_eq_pi`,
  `BaseSpace.homUniformOnTopology_le_pi_of_sUnion_eq_univ`, `BaseSpace.compactFamily`,
  `BaseSpace.sUnion_compactFamily_eq_univ`, `BaseSpace.homCompactConvTopology`,
  `BaseSpace.completeFamily`, `BaseSpace.homCompleteConvTopology`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`):
  - `\label{CmpCntRmk}` (lines 370–372): `isClosed_iff_forall_tendsto`,
    `compactSpace_iff_forall_directedNet_exists_subnet_tendsto`, `continuous_iff_forall_tendsto`.
  - `\label{TpUnfCnvDfn}` & footnotes 16–17 (lines 661–682):
    `topologicalSpace_le_iff_forall_tendsto`, `TendstoUniformlyOnBase`, `TendstoUniformlyBase`,
    `TendstoUniformlyOnFamily`, `IsUniformlyClosedOnFamily`, `homUniformOnTopology`,
    `UniformOnSpace`, `homUniformTopology`, `UniformSpaceFn`, `homPointwiseTopology`,
    `homCompactConvTopology`, `homCompleteConvTopology`.

## Formalization notes

- In `\label{TpUnfCnvDfn}` (lines 667–669), the literal subbase $[Z, O]_{uc|_{\mathcal{Z}}}$ for
  arbitrary $O \in \tau_X^Y$ generates a box-type topology (`boxUniformOnTopology`) strictly finer
  than the topology whose closed sets are the $\mathcal{Z}$-uniformly closed sets
  (`exists_isClosed_boxUniform_not_isUniformlyClosed_cantor`,
  `boxUniformOnTopology_ne_homUniformTopology_cantor`); restricting $O$ to homogeneous
  grade-$\varepsilon$ families in $\mathcal{B}_{X, \varepsilon}$ (`homUniformOnSubbase`) yields
  the exact closed-set and net-convergence characterization.
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology

universe u v w

namespace BaseSpace

/-! ### Net characterizations of closedness, compactness, continuity, and topology order -/

section NetTopologies

/-- Remark 3.5(i): a subset `C : Set α` is closed iff every convergent net
in `C` has its limits in `C`. -/
theorem isClosed_iff_forall_tendsto {α : Type u} [TopologicalSpace α] (C : Set α) :
    IsClosed C ↔
      ∀ (u : DirectedNet α) (x : α), (∀ i : u.index, u.toFun i ∈ C) → u.Tendsto x → x ∈ C := by
  rw [← closure_subset_iff_isClosed]
  refine ⟨fun h u x hu hux ↦ h (mem_closure_iff_exists_isNetTendsto.mpr
    ⟨u.index, u.rel, u.toFun, u.directed, hu, hux⟩), fun h x hx ↦ ?_⟩
  obtain ⟨D, r, y, hr, hyC, hyx⟩ := mem_closure_iff_exists_isNetTendsto.mp hx
  exact h (DirectedNet.ofRel r hr y) x hyC hyx

/-- Remark 3.5(ii): a space `X` is compact iff every `DirectedNet X`
admits a convergent subnet. -/
theorem compactSpace_iff_forall_directedNet_exists_subnet_tendsto
    (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔
      ∀ u : DirectedNet X, ∃ v : DirectedNet X, v.IsSubnetOf u ∧ ∃ x : X, v.Tendsto x := by
  constructor
  · intro _ u
    obtain ⟨D, r, y, x, hv_sub, hv_tend⟩ :=
      (compactSpace_iff_forall_net_exists_kelleySubnet_tendsto X).mp ‹CompactSpace X›
        u.index u.rel u.toFun u.directed
    exact ⟨DirectedNet.ofRel r hv_sub.1 y,
      DirectedNet.isSubnetOf_iff.mpr (isKelleySubnet_iff.mp hv_sub).2, x, hv_tend⟩
  · intro h
    rw [compactSpace_iff_forall_net_exists_kelleySubnet_tendsto]
    intro D r x hr
    obtain ⟨v, hv_sub, a, ha⟩ := h (DirectedNet.ofRel r hr x)
    obtain ⟨φ, hφ_eq, hφ⟩ := DirectedNet.isSubnetOf_iff.mp hv_sub
    exact ⟨v.index, v.rel, v.toFun, a, ⟨v.directed, φ, hφ_eq, hφ⟩, ha⟩

/-- Remark 3.5(iii): a map `f : X → Y` is continuous iff it preserves
convergence of `DirectedNet`s. -/
theorem continuous_iff_forall_tendsto {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    Continuous f ↔
      ∀ (u : DirectedNet X) (x : X), u.Tendsto x → (u.comp f).Tendsto (f x) := by
  refine ⟨fun hf u x hu ↦ hu.comp hf, fun h ↦ ?_⟩
  rw [continuous_iff_isClosed]
  intro C hC
  rw [isClosed_iff_forall_tendsto]
  intro u x hu hux
  exact (isClosed_iff_forall_tendsto C).mp hC (u.comp f) (f x) hu (h u x hux)

/-- A topology `t₁` on `α` is finer than `t₂` (`t₁ ≤ t₂`, meaning every `t₂`-open set is
`t₁`-open) if and only if every net converging in `t₁` also converges to the same limit in `t₂`. -/
theorem topologicalSpace_le_iff_forall_tendsto {α : Type u} (t₁ t₂ : TopologicalSpace α) :
    t₁ ≤ t₂ ↔ ∀ (u : DirectedNet α) (x : α),
      @DirectedNet.Tendsto α t₁ u x → @DirectedNet.Tendsto α t₂ u x := by
  rw [le_iff_nhds]
  refine ⟨fun h u x hu ↦ ?_, fun h x ↦ ?_⟩
  · rw [@DirectedNet.tendsto_iff_netFilter_le α t₂]
    exact (@DirectedNet.tendsto_iff_netFilter_le α t₁).mp hu |>.trans (h x)
  · have hne : (@nhds α t₁ x).NeBot := @nhds_neBot α t₁ x
    let u : DirectedNet α := @DirectedNet.ofFilter α (@nhds α t₁ x) hne
    have hu₁ : @DirectedNet.Tendsto α t₁ u x := by
      rw [@DirectedNet.tendsto_ofFilter_iff α t₁ (@nhds α t₁ x) hne x]
    simpa only [@DirectedNet.tendsto_ofFilter_iff α t₂ (@nhds α t₁ x) hne x, u] using h u x hu₁

end NetTopologies

/-! ### $\mathcal{Z}$-uniform convergence and homogeneous $\mathcal{Z}$-uniform topologies -/

section UniformConvergenceAndTopologies

variable {Y X : Type u} {E : Type v} {EY : Type w}

/-- Uniform convergence of a net `u : DirectedNet (Y → X)` to `f : Y → X` on a subset `Z : Set Y`
with respect to a graded base `BX : GradedBase X E`. -/
def TendstoUniformlyOnBase [TopologicalSpace X] (BX : GradedBase X E) (u : DirectedNet (Y → X))
    (f : Y → X) (Z : Set Y) : Prop :=
  ∀ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε ∧ f y ∈ O y) →
    ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → ∀ y ∈ Z, u.toFun i y ∈ O y

theorem tendstoUniformlyOnBase_def [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) (Z : Set Y) :
    TendstoUniformlyOnBase BX u f Z =
      ∀ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε ∧ f y ∈ O y) →
        ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → ∀ y ∈ Z, u.toFun i y ∈ O y := by rfl

@[simp, grind =]
theorem tendstoUniformlyOnBase_iff [TopologicalSpace X] {BX : GradedBase X E}
    {u : DirectedNet (Y → X)} {f : Y → X} {Z : Set Y} :
    TendstoUniformlyOnBase BX u f Z ↔
      ∀ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε ∧ f y ∈ O y) →
        ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → ∀ y ∈ Z, u.toFun i y ∈ O y := by exact Iff.rfl

/-- Uniform convergence on `Z : Set Y` for a net `u : DirectedNet F` and limit `f : F` in a
function subset `F : Set (Y → X)`. -/
def TendstoUniformlyOnBaseSub [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (u : DirectedNet F) (f : F) (Z : Set Y) : Prop :=
  TendstoUniformlyOnBase BX (u.comp Subtype.val) f.1 Z

theorem tendstoUniformlyOnBaseSub_def [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (u : DirectedNet F) (f : F) (Z : Set Y) :
    TendstoUniformlyOnBaseSub BX F u f Z =
      TendstoUniformlyOnBase BX (u.comp Subtype.val) f.1 Z := by rfl

@[simp, grind =]
theorem tendstoUniformlyOnBaseSub_iff [TopologicalSpace X] {BX : GradedBase X E}
    {F : Set (Y → X)} {u : DirectedNet F} {f : F} {Z : Set Y} :
    TendstoUniformlyOnBaseSub BX F u f Z ↔
      TendstoUniformlyOnBase BX (u.comp Subtype.val) f.1 Z := by exact Iff.rfl

/-- Global uniform convergence of `u : DirectedNet (Y → X)` to `f : Y → X` on `Set.univ` with
respect to `BX`. -/
def TendstoUniformlyBase [TopologicalSpace X] (BX : GradedBase X E) (u : DirectedNet (Y → X))
    (f : Y → X) : Prop :=
  TendstoUniformlyOnBase BX u f Set.univ

theorem tendstoUniformlyBase_def [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) :
    TendstoUniformlyBase BX u f = TendstoUniformlyOnBase BX u f Set.univ := by rfl

@[simp, grind =]
theorem tendstoUniformlyBase_iff [TopologicalSpace X] {BX : GradedBase X E}
    {u : DirectedNet (Y → X)} {f : Y → X} :
    TendstoUniformlyBase BX u f ↔
      ∀ (ε : E) (O : Y → Set X), (∀ y : Y, O y ∈ BX.cover ε ∧ f y ∈ O y) →
        ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → ∀ y : Y, u.toFun i y ∈ O y := by
  simp [tendstoUniformlyBase_def]

/-- Global uniform convergence on `Set.univ` within a function subset `F : Set (Y → X)`. -/
def TendstoUniformlyBaseSub [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (u : DirectedNet F) (f : F) : Prop :=
  TendstoUniformlyBase BX (u.comp Subtype.val) f.1

theorem tendstoUniformlyBaseSub_def [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (u : DirectedNet F) (f : F) :
    TendstoUniformlyBaseSub BX F u f = TendstoUniformlyBase BX (u.comp Subtype.val) f.1 := by rfl

@[simp, grind =]
theorem tendstoUniformlyBaseSub_iff [TopologicalSpace X] {BX : GradedBase X E} {F : Set (Y → X)}
    {u : DirectedNet F} {f : F} :
    TendstoUniformlyBaseSub BX F u f ↔ TendstoUniformlyBase BX (u.comp Subtype.val) f.1 := by
  exact Iff.rfl

/-- Family-indexed uniform convergence of `u : DirectedNet (Y → X)` to `f : Y → X` across every
member `Z ∈ 𝔖`. -/
def TendstoUniformlyOnFamily [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) (𝔖 : Set (Set Y)) : Prop :=
  ∀ Z ∈ 𝔖, TendstoUniformlyOnBase BX u f Z

theorem tendstoUniformlyOnFamily_def [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) (𝔖 : Set (Set Y)) :
    TendstoUniformlyOnFamily BX u f 𝔖 = ∀ Z ∈ 𝔖, TendstoUniformlyOnBase BX u f Z := by rfl

@[simp, grind =]
theorem tendstoUniformlyOnFamily_iff [TopologicalSpace X] {BX : GradedBase X E}
    {u : DirectedNet (Y → X)} {f : Y → X} {𝔖 : Set (Set Y)} :
    TendstoUniformlyOnFamily BX u f 𝔖 ↔ ∀ Z ∈ 𝔖, TendstoUniformlyOnBase BX u f Z := by exact Iff.rfl

/-- Family-indexed uniform convergence across `𝔖 : Set (Set Y)` within `F : Set (Y → X)`. -/
def TendstoUniformlyOnFamilySub [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (u : DirectedNet F) (f : F) (𝔖 : Set (Set Y)) : Prop :=
  ∀ Z ∈ 𝔖, TendstoUniformlyOnBaseSub BX F u f Z

theorem tendstoUniformlyOnFamilySub_def [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (u : DirectedNet F) (f : F) (𝔖 : Set (Set Y)) :
    TendstoUniformlyOnFamilySub BX F u f 𝔖 = ∀ Z ∈ 𝔖, TendstoUniformlyOnBaseSub BX F u f Z := by rfl

@[simp, grind =]
theorem tendstoUniformlyOnFamilySub_iff [TopologicalSpace X] {BX : GradedBase X E}
    {F : Set (Y → X)} {u : DirectedNet F} {f : F} {𝔖 : Set (Set Y)} :
    TendstoUniformlyOnFamilySub BX F u f 𝔖 ↔
      TendstoUniformlyOnFamily BX (u.comp Subtype.val) f.1 𝔖 := by
  simp [tendstoUniformlyOnFamilySub_def]

/-- Global uniform convergence coincides with family uniform convergence on `{Set.univ}`. -/
theorem tendstoUniformlyBase_iff_singleton_univ [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) :
    TendstoUniformlyBase BX u f ↔ TendstoUniformlyOnFamily BX u f {Set.univ} := by
  simp

/-- Global uniform convergence coincides with family uniform convergence across the full power set
`Set.univ : Set (Set Y)`. -/
theorem tendstoUniformlyBase_iff_powerset [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) :
    TendstoUniformlyBase BX u f ↔ TendstoUniformlyOnFamily BX u f Set.univ := by
  classical
  refine ⟨fun h Z _ ε O hO ↦ ?_, fun h ↦ h Set.univ trivial⟩
  let O' : Y → Set X := fun y ↦ if y ∈ Z then O y else (BX.isCover ε (f y)).choose
  have hO' : ∀ y : Y, O' y ∈ BX.cover ε ∧ f y ∈ O' y := fun y ↦ by
    by_cases hy : y ∈ Z <;> simp only [O', hy, ↓reduceIte]
    exacts [hO y hy, (BX.isCover ε (f y)).choose_spec]
  obtain ⟨i₀, hi₀⟩ := tendstoUniformlyBase_iff.mp h ε O' hO'
  exact ⟨i₀, fun i hi y hy ↦ by simpa only [O', hy, ↓reduceIte] using hi₀ i hi y⟩

/-- A subset `C : Set F` of `F : Set (Y → X)` is `𝔖`-uniformly closed if every net in `C` that
converges `𝔖`-uniformly to `f : F` has its limit `f` in `C`. -/
def IsUniformlyClosedOnFamily [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (𝔖 : Set (Set Y)) (C : Set F) : Prop :=
  ∀ (u : DirectedNet F) (f : F), (∀ i : u.index, u.toFun i ∈ C) →
    TendstoUniformlyOnFamilySub BX F u f 𝔖 → f ∈ C

theorem isUniformlyClosedOnFamily_def [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (𝔖 : Set (Set Y)) (C : Set F) :
    IsUniformlyClosedOnFamily BX F 𝔖 C =
      ∀ (u : DirectedNet F) (f : F), (∀ i : u.index, u.toFun i ∈ C) →
        TendstoUniformlyOnFamilySub BX F u f 𝔖 → f ∈ C := by rfl

@[simp, grind =]
theorem isUniformlyClosedOnFamily_iff [TopologicalSpace X] {BX : GradedBase X E}
    {F : Set (Y → X)} {𝔖 : Set (Set Y)} {C : Set F} :
    IsUniformlyClosedOnFamily BX F 𝔖 C ↔
      ∀ (u : DirectedNet F) (f : F), (∀ i : u.index, u.toFun i ∈ C) →
        TendstoUniformlyOnFamilySub BX F u f 𝔖 → f ∈ C := by exact Iff.rfl

/-- Ambient `𝔖`-uniform closedness of a subset `C : Set (Y → X)`. -/
def IsUniformlyClosedOnFamilyUniv [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y))
    (C : Set (Y → X)) : Prop :=
  ∀ (u : DirectedNet (Y → X)) (f : Y → X), (∀ i : u.index, u.toFun i ∈ C) →
    TendstoUniformlyOnFamily BX u f 𝔖 → f ∈ C

theorem isUniformlyClosedOnFamilyUniv_def [TopologicalSpace X] (BX : GradedBase X E)
    (𝔖 : Set (Set Y)) (C : Set (Y → X)) :
    IsUniformlyClosedOnFamilyUniv BX 𝔖 C =
      ∀ (u : DirectedNet (Y → X)) (f : Y → X), (∀ i : u.index, u.toFun i ∈ C) →
        TendstoUniformlyOnFamily BX u f 𝔖 → f ∈ C := by rfl

@[simp, grind =]
theorem isUniformlyClosedOnFamilyUniv_iff [TopologicalSpace X] {BX : GradedBase X E}
    {𝔖 : Set (Set Y)} {C : Set (Y → X)} :
    IsUniformlyClosedOnFamilyUniv BX 𝔖 C ↔
      ∀ (u : DirectedNet (Y → X)) (f : Y → X), (∀ i : u.index, u.toFun i ∈ C) →
        TendstoUniformlyOnFamily BX u f 𝔖 → f ∈ C := by exact Iff.rfl

/-- The tube `[Z, O] = {g : Y → X | ∀ y ∈ Z, g y ∈ O y}` associated to `Z : Set Y` and
`O : Y → Set X`. -/
def homTube (Z : Set Y) (O : Y → Set X) : Set (Y → X) :=
  {g : Y → X | ∀ y ∈ Z, g y ∈ O y}

theorem homTube_def (Z : Set Y) (O : Y → Set X) :
    homTube Z O = {g : Y → X | ∀ y ∈ Z, g y ∈ O y} := by rfl

@[simp, grind =]
theorem mem_homTube_iff {Z : Set Y} {O : Y → Set X} {g : Y → X} :
    g ∈ homTube Z O ↔ ∀ y ∈ Z, g y ∈ O y := by exact Iff.rfl

/-- Homogeneous `𝔖`-uniform subbase consisting of tubes `homTube Z O` where `Z ∈ 𝔖` and every
`O y` (`y ∈ Z`) lies in a single grade cover `BX.cover ε`. -/
def homUniformOnSubbase [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) :
    Set (Set (Y → X)) :=
  {s : Set (Y → X) |
    ∃ Z ∈ 𝔖, ∃ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε) ∧ s = homTube Z O}

theorem homUniformOnSubbase_def [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) :
    homUniformOnSubbase BX 𝔖 =
      {s : Set (Y → X) |
        ∃ Z ∈ 𝔖, ∃ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε) ∧ s = homTube Z O} := by rfl

@[simp, grind =]
theorem mem_homUniformOnSubbase_iff [TopologicalSpace X] {BX : GradedBase X E}
    {𝔖 : Set (Set Y)} {s : Set (Y → X)} :
    s ∈ homUniformOnSubbase BX 𝔖 ↔
      ∃ Z ∈ 𝔖, ∃ (ε : E) (O : Y → Set X), (∀ y ∈ Z, O y ∈ BX.cover ε) ∧ s = homTube Z O := by
  exact Iff.rfl

/-- The topology of `𝔖`-uniform convergence generated on `Y → X` by `homUniformOnSubbase BX 𝔖`. -/
@[expose, instance_reducible]
def homUniformOnTopology [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) :
    TopologicalSpace (Y → X) :=
  TopologicalSpace.generateFrom (homUniformOnSubbase BX 𝔖)

theorem homUniformOnTopology_def [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) :
    homUniformOnTopology BX 𝔖 = TopologicalSpace.generateFrom (homUniformOnSubbase BX 𝔖) := by rfl

/-- The subspace topology of `𝔖`-uniform convergence induced on `F : Set (Y → X)`. -/
@[expose, instance_reducible]
def homUniformOnSubTopology [TopologicalSpace X] (BX : GradedBase X E) (F : Set (Y → X))
    (𝔖 : Set (Set Y)) : TopologicalSpace F :=
  (homUniformOnTopology BX 𝔖).induced Subtype.val

theorem homUniformOnSubTopology_def [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (𝔖 : Set (Set Y)) :
    homUniformOnSubTopology BX F 𝔖 = (homUniformOnTopology BX 𝔖).induced Subtype.val := by rfl

/-- Type alias equipping `Y → X` with `homUniformOnTopology BX 𝔖`. -/
abbrev UniformOnSpace [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) : Type u :=
  WithTopology (Y → X) (homUniformOnTopology BX 𝔖)

/-- Net convergence in `homUniformOnTopology BX 𝔖` holds if and only if the net converges
`𝔖`-uniformly (`TendstoUniformlyOnFamily BX u f 𝔖`). -/
theorem tendsto_homUniformOnTopology_iff [TopologicalSpace X] (BX : GradedBase X E)
    (𝔖 : Set (Set Y)) (u : DirectedNet (Y → X)) (f : Y → X) :
    @DirectedNet.Tendsto (Y → X) (homUniformOnTopology BX 𝔖) u f ↔
      TendstoUniformlyOnFamily BX u f 𝔖 := by
  rw [@DirectedNet.tendsto_iff_netFilter_le (Y → X) (homUniformOnTopology BX 𝔖),
    homUniformOnTopology_def, TopologicalSpace.nhds_generateFrom, le_iInf₂_iff]
  refine ⟨fun h Z hZ ε O hO ↦ ?_, fun h s ⟨hfs, hsub⟩ ↦ ?_⟩
  · have hmem : homTube Z O ∈ u.netFilter := le_principal_iff.mp <|
      h (homTube Z O) ⟨fun y hy ↦ (hO y hy).2, ⟨Z, hZ, ε, O, fun y hy ↦ (hO y hy).1, rfl⟩⟩
    simpa only [DirectedNet.mem_netFilter_iff, mem_homTube_iff] using hmem
  · obtain ⟨Z, hZ, ε, O, hO, rfl⟩ := mem_homUniformOnSubbase_iff.mp hsub
    rw [le_principal_iff, DirectedNet.mem_netFilter_iff]
    exact h Z hZ ε O fun y hy ↦ ⟨hO y hy, hfs y hy⟩

/-- Net convergence in `UniformOnSpace BX 𝔖` coincides with `𝔖`-uniform convergence of the
underlying function net. -/
theorem tendsto_uniformOnSpace_iff [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y))
    (u : DirectedNet (UniformOnSpace BX 𝔖)) (f : UniformOnSpace BX 𝔖) :
    u.Tendsto f ↔
      TendstoUniformlyOnFamily BX (u.comp WithTopology.ofTopology)
        (WithTopology.ofTopology f) 𝔖 := by
  rw [← tendsto_homUniformOnTopology_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @DirectedNet.Tendsto.comp (UniformOnSpace BX 𝔖) _ (Y → X)
      (homUniformOnTopology BX 𝔖) u f WithTopology.ofTopology
      (WithTopology.continuous_ofTopology (t := homUniformOnTopology BX 𝔖)) h
  · have hcomp := @DirectedNet.Tendsto.comp (Y → X) (homUniformOnTopology BX 𝔖)
      (UniformOnSpace BX 𝔖) _ (u.comp WithTopology.ofTopology) (WithTopology.ofTopology f)
      (WithTopology.toTopology (homUniformOnTopology BX 𝔖))
      (WithTopology.continuous_toTopology (t := homUniformOnTopology BX 𝔖)) h
    have heq : (u.comp WithTopology.ofTopology).comp
        (WithTopology.toTopology (homUniformOnTopology BX 𝔖)) = u := by
      cases u; rfl
    rwa [heq] at hcomp

/-- Net convergence in `homUniformOnSubTopology BX F 𝔖` coincides with `𝔖`-uniform convergence in
`F : Set (Y → X)`. -/
theorem tendsto_homUniformOnSubTopology_iff [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (𝔖 : Set (Set Y)) (u : DirectedNet F) (f : F) :
    @DirectedNet.Tendsto F (homUniformOnSubTopology BX F 𝔖) u f ↔
      TendstoUniformlyOnFamilySub BX F u f 𝔖 := by
  rw [@DirectedNet.tendsto_iff_netFilter_le F (homUniformOnSubTopology BX F 𝔖),
    homUniformOnSubTopology_def, @nhds_induced (Y → X) F (homUniformOnTopology BX 𝔖) Subtype.val f,
    ← Filter.map_le_iff_le_comap, ← DirectedNet.netFilter_comp,
    ← @DirectedNet.tendsto_iff_netFilter_le (Y → X) (homUniformOnTopology BX 𝔖),
    tendsto_homUniformOnTopology_iff, tendstoUniformlyOnFamilySub_iff]

/-- A subset `C : Set (Y → X)` is closed in `homUniformOnTopology BX 𝔖` if and only if `C` is
`𝔖`-uniformly closed (`IsUniformlyClosedOnFamilyUniv BX 𝔖 C`). -/
theorem isClosed_homUniformOnTopology_iff [TopologicalSpace X] (BX : GradedBase X E)
    (𝔖 : Set (Set Y)) (C : Set (Y → X)) :
    @IsClosed (Y → X) (homUniformOnTopology BX 𝔖) C ↔ IsUniformlyClosedOnFamilyUniv BX 𝔖 C := by
  rw [@isClosed_iff_forall_tendsto (Y → X) (homUniformOnTopology BX 𝔖) C,
    isUniformlyClosedOnFamilyUniv_iff]
  exact forall₂_congr fun u f ↦ imp_congr_right fun _ ↦
    imp_congr_left (tendsto_homUniformOnTopology_iff BX 𝔖 u f)

/-- Closedness in `UniformOnSpace BX 𝔖` coincides with `IsUniformlyClosedOnFamilyUniv` on the
underlying set of functions. -/
theorem isClosed_uniformOnSpace_iff [TopologicalSpace X] (BX : GradedBase X E)
    (𝔖 : Set (Set Y)) (C : Set (UniformOnSpace BX 𝔖)) :
    IsClosed C ↔
      IsUniformlyClosedOnFamilyUniv BX 𝔖
        (WithTopology.toTopology (homUniformOnTopology BX 𝔖) ⁻¹' C) := by
  rw [WithTopology.isClosed_iff, isClosed_homUniformOnTopology_iff]

/-- A subset `C : Set F` is closed in `homUniformOnSubTopology BX F 𝔖` if and only if `C` is
`𝔖`-uniformly closed (`IsUniformlyClosedOnFamily BX F 𝔖 C`). -/
theorem isClosed_homUniformOnSubTopology_iff [TopologicalSpace X] (BX : GradedBase X E)
    (F : Set (Y → X)) (𝔖 : Set (Set Y)) (C : Set F) :
    @IsClosed F (homUniformOnSubTopology BX F 𝔖) C ↔ IsUniformlyClosedOnFamily BX F 𝔖 C := by
  rw [@isClosed_iff_forall_tendsto F (homUniformOnSubTopology BX F 𝔖) C,
    isUniformlyClosedOnFamily_iff]
  exact forall₂_congr fun u f ↦ imp_congr_right fun _ ↦
    imp_congr_left (tendsto_homUniformOnSubTopology_iff BX F 𝔖 u f)

/-- Box-type subbase of unconstrained open tubes `homTube Z O` where `Z ∈ 𝔖` and each `O y` is an
arbitrary open set in `X`. -/
def boxUniformOnSubbase [TopologicalSpace X] (𝔖 : Set (Set Y)) : Set (Set (Y → X)) :=
  {s : Set (Y → X) | ∃ Z ∈ 𝔖, ∃ O : Y → Set X, (∀ y ∈ Z, IsOpen (O y)) ∧ s = homTube Z O}

theorem boxUniformOnSubbase_def [TopologicalSpace X] (𝔖 : Set (Set Y)) :
    boxUniformOnSubbase (X := X) 𝔖 =
      {s : Set (Y → X) |
        ∃ Z ∈ 𝔖, ∃ O : Y → Set X, (∀ y ∈ Z, IsOpen (O y)) ∧ s = homTube Z O} := by rfl

@[simp, grind =]
theorem mem_boxUniformOnSubbase_iff [TopologicalSpace X] {𝔖 : Set (Set Y)} {s : Set (Y → X)} :
    s ∈ boxUniformOnSubbase (X := X) 𝔖 ↔
      ∃ Z ∈ 𝔖, ∃ O : Y → Set X, (∀ y ∈ Z, IsOpen (O y)) ∧ s = homTube Z O := by
  exact Iff.rfl

/-- Box-type topology generated on `Y → X` by `boxUniformOnSubbase 𝔖`. -/
@[instance_reducible]
def boxUniformOnTopology [TopologicalSpace X] (𝔖 : Set (Set Y)) : TopologicalSpace (Y → X) :=
  TopologicalSpace.generateFrom (boxUniformOnSubbase 𝔖)

theorem boxUniformOnTopology_def [TopologicalSpace X] (𝔖 : Set (Set Y)) :
    boxUniformOnTopology (X := X) 𝔖 =
      TopologicalSpace.generateFrom (boxUniformOnSubbase 𝔖) := by rfl

/-- Counterexample showing that the literal box-type subbase generates closed sets that fail to be
`{Set.univ}`-uniformly closed on Cantor-valued sequences `ℕ → (ℕ → Bool)`. -/
theorem exists_isClosed_boxUniform_not_isUniformlyClosed_cantor :
    ∃ C : Set (ℕ → (ℕ → Bool)),
      @IsClosed (ℕ → (ℕ → Bool)) (boxUniformOnTopology {Set.univ}) C ∧
      ¬ IsUniformlyClosedOnFamilyUniv cantorGradedBase {Set.univ} C := by
  let U : Set (ℕ → (ℕ → Bool)) :=
    homTube Set.univ (fun n ↦ cantorCylinder (n + 1) (fun _ ↦ false))
  refine ⟨Uᶜ, ?_, fun hcl ↦ ?_⟩
  · rw [@isClosed_compl_iff (ℕ → (ℕ → Bool)) (boxUniformOnTopology {Set.univ})]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (ℕ → (ℕ → Bool)) _ U
      ⟨Set.univ, rfl, _, fun n _ ↦ (isClopen_cantorCylinder (n + 1) _).isOpen, rfl⟩
  · let g : ℕ → (ℕ → (ℕ → Bool)) := fun k n m ↦ decide (k < m)
    let f₀ : ℕ → (ℕ → Bool) := fun _ _ ↦ false
    have hgC : ∀ i : (DirectedNet.ofSeq g).index, (DirectedNet.ofSeq g).toFun i ∈ Uᶜ := by
      intro i hiU
      have hmem := mem_cantorCylinder_iff.mp (hiU (i.down + 1) trivial)
        ⟨i.down + 1, by omega⟩
      change decide (i.down < i.down + 1) = false at hmem
      simp at hmem
    have hconv : TendstoUniformlyOnFamily cantorGradedBase (DirectedNet.ofSeq g) f₀ {Set.univ} := by
      rw [← tendstoUniformlyBase_iff_singleton_univ, tendstoUniformlyBase_iff]
      intro ε O hO
      refine ⟨ULift.up ε, fun i hi n ↦ ?_⟩
      obtain ⟨p, hp⟩ := mem_cantorGradedBase_cover_iff.mp (hO n).1
      rw [← hp, mem_cantorCylinder_iff]
      intro m
      have hpm : p m = false := (mem_cantorCylinder_iff.mp (hp ▸ (hO n).2) m).symm
      have hge : ε ≤ i.down := hi
      have hnot : ¬ (i.down < m.1) := by omega
      change decide (i.down < m.1) = p m
      simp [hnot, hpm]
    exact hcl (DirectedNet.ofSeq g) f₀ hgC hconv (fun _ _ _ ↦ rfl)

/-- The box-type topology `boxUniformOnTopology {Set.univ}` differs from `homUniformOnTopology
cantorGradedBase {Set.univ}` on `ℕ → (ℕ → Bool)`. -/
theorem boxUniformOnTopology_ne_homUniformTopology_cantor :
    boxUniformOnTopology (X := ℕ → Bool) ({Set.univ} : Set (Set ℕ)) ≠
      homUniformOnTopology cantorGradedBase {Set.univ} := by
  intro heq
  obtain ⟨C, hC_box, hC_not⟩ := exists_isClosed_boxUniform_not_isUniformlyClosed_cantor
  rw [heq, isClosed_homUniformOnTopology_iff] at hC_box
  exact hC_not hC_box

/-! ### Four special cases of $\tau_{uc|_{\mathcal{Z}}}$ -/

/-- The topology of global uniform convergence (`{Set.univ}`-uniform convergence) on `Y → X`. -/
@[expose, instance_reducible]
def homUniformTopology [TopologicalSpace X] (BX : GradedBase X E) : TopologicalSpace (Y → X) :=
  homUniformOnTopology BX {Set.univ}

theorem homUniformTopology_def [TopologicalSpace X] (BX : GradedBase X E) :
    homUniformTopology (Y := Y) BX = homUniformOnTopology BX {Set.univ} := by rfl

/-- Type alias equipping `Y → X` with the topology of global uniform convergence
`homUniformTopology BX`. -/
abbrev UniformSpaceFn [TopologicalSpace X] (BX : GradedBase X E) : Type u :=
  UniformOnSpace (Y := Y) BX {Set.univ}

/-- Net convergence in `UniformSpaceFn BX` coincides with `TendstoUniformlyBase`. -/
theorem tendsto_uniformSpaceFn_iff [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (UniformSpaceFn (Y := Y) BX)) (f : UniformSpaceFn (Y := Y) BX) :
    u.Tendsto f ↔
      TendstoUniformlyBase BX (u.comp WithTopology.ofTopology) (WithTopology.ofTopology f) := by
  rw [tendsto_uniformOnSpace_iff, ← tendstoUniformlyBase_iff_singleton_univ]

/-- The topology of `{Set.univ}`-uniform convergence coincides with the topology of
`Set.univ`-uniform convergence across the full power set of `Y`. -/
theorem homUniformTopology_eq_powerset [TopologicalSpace X] (BX : GradedBase X E) :
    homUniformTopology (Y := Y) BX = homUniformOnTopology BX Set.univ := by
  refine le_antisymm ?_ ?_ <;> rw [topologicalSpace_le_iff_forall_tendsto] <;> intro u f h
  · rw [tendsto_homUniformOnTopology_iff, ← tendstoUniformlyBase_iff_powerset,
      tendstoUniformlyBase_iff_singleton_univ, ← tendsto_homUniformOnTopology_iff]
    exact h
  · rw [homUniformTopology_def, tendsto_homUniformOnTopology_iff,
      ← tendstoUniformlyBase_iff_singleton_univ, tendstoUniformlyBase_iff_powerset,
      ← tendsto_homUniformOnTopology_iff]
    exact h

/-- The family `{ {y} | y : Y }` of all singleton subsets of `Y`. -/
def singletonFamily (Y : Type u) : Set (Set Y) :=
  Set.range fun y : Y ↦ ({y} : Set Y)

theorem singletonFamily_def (Y : Type u) :
    singletonFamily Y = Set.range fun y : Y ↦ ({y} : Set Y) := by rfl

@[simp, grind =]
theorem mem_singletonFamily_iff {S : Set Y} :
    S ∈ singletonFamily Y ↔ ∃ y : Y, ({y} : Set Y) = S := by exact Iff.rfl

/-- The singleton family covers `Y`. -/
theorem sUnion_singletonFamily_eq_univ : ⋃₀ singletonFamily Y = Set.univ := by
  ext y; simp [singletonFamily]

/-- The topology of pointwise convergence defined via `singletonFamily Y`. -/
@[expose, instance_reducible]
def homPointwiseTopology [TopologicalSpace X] (BX : GradedBase X E) : TopologicalSpace (Y → X) :=
  homUniformOnTopology BX (singletonFamily Y)

theorem homPointwiseTopology_def [TopologicalSpace X] (BX : GradedBase X E) :
    homPointwiseTopology (Y := Y) BX = homUniformOnTopology BX (singletonFamily Y) := by rfl

/-- Uniform convergence on `{y}` coincides with convergence of the evaluated net `g ↦ g y` in `X`.
-/
theorem tendstoUniformlyOnBase_singleton_iff [TopologicalSpace X] (BX : GradedBase X E)
    (u : DirectedNet (Y → X)) (f : Y → X) (y : Y) :
    TendstoUniformlyOnBase BX u f {y} ↔ (u.comp (fun g ↦ g y)).Tendsto (f y) := by
  rw [← BX.approaches_const_iff_tendsto, BX.approaches_const_iff_forall_mem,
    tendstoUniformlyOnBase_iff]
  refine ⟨fun h ε s hs hfs ↦ ?_, fun h ε O hO ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := h ε (fun _ ↦ s) (fun z hz ↦ by subst hz; exact ⟨hs, hfs⟩)
    exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi y rfl⟩
  · obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp
      (h ε (O y) (hO y rfl).1 (hO y rfl).2)
    exact ⟨i₀, fun i hi z hz ↦ by subst hz; exact hi₀ i hi⟩

/-- The topology `homPointwiseTopology BX` equals the product topology `Pi.topologicalSpace` on
`Y → X`. -/
theorem homPointwiseTopology_eq_pi [TopologicalSpace X] (BX : GradedBase X E) :
    homPointwiseTopology (Y := Y) BX = Pi.topologicalSpace := by
  have hconv : ∀ (u : DirectedNet (Y → X)) (f : Y → X),
      @DirectedNet.Tendsto (Y → X) (homPointwiseTopology BX) u f ↔
        @DirectedNet.Tendsto (Y → X) Pi.topologicalSpace u f := by
    intro u f
    rw [homPointwiseTopology_def, tendsto_homUniformOnTopology_iff, tendstoUniformlyOnFamily_iff,
      @DirectedNet.tendsto_iff_netFilter_le (Y → X) Pi.topologicalSpace, nhds_pi, Filter.le_pi]
    refine ⟨fun h y ↦ ?_, ?_⟩
    · have hu := h {y} (mem_singletonFamily_iff.mpr ⟨y, rfl⟩)
      rw [tendstoUniformlyOnBase_singleton_iff BX, DirectedNet.tendsto_iff_netFilter_le,
        DirectedNet.netFilter_comp] at hu
      exact hu
    · rintro h Z ⟨y, rfl⟩
      rw [tendstoUniformlyOnBase_singleton_iff BX, DirectedNet.tendsto_iff_netFilter_le,
        DirectedNet.netFilter_comp]
      exact h y
  refine le_antisymm ?_ ?_ <;> rw [topologicalSpace_le_iff_forall_tendsto] <;> intro u f hu
  exacts [(hconv u f).mp hu, (hconv u f).mpr hu]

/-- Whenever `𝔖` covers `Y` (`⋃₀ 𝔖 = Set.univ`), `homUniformOnTopology BX 𝔖` refines the product
topology `Pi.topologicalSpace`. -/
theorem homUniformOnTopology_le_pi_of_sUnion_eq_univ [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (hcov : ⋃₀ 𝔖 = Set.univ) :
    homUniformOnTopology BX 𝔖 ≤ Pi.topologicalSpace := by
  classical
  rw [← homPointwiseTopology_eq_pi (Y := Y) BX, topologicalSpace_le_iff_forall_tendsto]
  intro u f hu
  rw [homPointwiseTopology_def, tendsto_homUniformOnTopology_iff, tendstoUniformlyOnFamily_iff]
  rw [tendsto_homUniformOnTopology_iff, tendstoUniformlyOnFamily_iff] at hu
  rintro _ ⟨y, rfl⟩ ε O hO
  obtain ⟨Z, hZ, hyZ⟩ := Set.sUnion_eq_univ_iff.mp hcov y
  let O' : Y → Set X := fun z ↦ if z = y then O y else (BX.isCover ε (f z)).choose
  have hO' : ∀ z ∈ Z, O' z ∈ BX.cover ε ∧ f z ∈ O' z := fun z _ ↦ by
    by_cases hzy : z = y <;> simp only [O', hzy, ↓reduceIte]
    exacts [hO y rfl, (BX.isCover ε (f z)).choose_spec]
  obtain ⟨i₀, hi₀⟩ := hu Z hZ ε O' hO'
  exact ⟨i₀, fun i hi z hz ↦ by
    subst hz; simpa only [O', ↓reduceIte] using hi₀ i hi z hyZ⟩

/-- The family of all compact subsets of a topological space `Y`. -/
def compactFamily (Y : Type u) [TopologicalSpace Y] : Set (Set Y) :=
  {K : Set Y | IsCompact K}

theorem compactFamily_def (Y : Type u) [TopologicalSpace Y] :
    compactFamily Y = {K : Set Y | IsCompact K} := by rfl

@[simp, grind =]
theorem mem_compactFamily_iff [TopologicalSpace Y] {K : Set Y} :
    K ∈ compactFamily Y ↔ IsCompact K := by exact Iff.rfl

/-- Every point of `Y` lies in a compact singleton, so `compactFamily Y` covers `Y`. -/
theorem sUnion_compactFamily_eq_univ [TopologicalSpace Y] : ⋃₀ compactFamily Y = Set.univ :=
  Set.sUnion_eq_univ_iff.mpr fun y ↦ ⟨{y}, isCompact_singleton, rfl⟩

/-- The topology of compact convergence (`compactFamily Y`-uniform convergence) on `Y → X`. -/
@[expose, instance_reducible]
def homCompactConvTopology [TopologicalSpace Y] [TopologicalSpace X] (BX : GradedBase X E) :
    TopologicalSpace (Y → X) :=
  homUniformOnTopology BX (compactFamily Y)

theorem homCompactConvTopology_def [TopologicalSpace Y] [TopologicalSpace X]
    (BX : GradedBase X E) :
    homCompactConvTopology (Y := Y) BX = homUniformOnTopology BX (compactFamily Y) := by rfl

/-- The family of all `BY`-complete subsets of `Y`. -/
def completeFamily [TopologicalSpace Y] (BY : GradedBase Y EY) : Set (Set Y) :=
  {C : Set Y | (BY.restrict C).IsComplete}

theorem completeFamily_def [TopologicalSpace Y] (BY : GradedBase Y EY) :
    completeFamily BY = {C : Set Y | (BY.restrict C).IsComplete} := by rfl

@[simp, grind =]
theorem mem_completeFamily_iff [TopologicalSpace Y] {BY : GradedBase Y EY} {C : Set Y} :
    C ∈ completeFamily BY ↔ (BY.restrict C).IsComplete := by exact Iff.rfl

/-- The topology of complete convergence (`completeFamily BY`-uniform convergence) on `Y → X`. -/
@[expose, instance_reducible]
def homCompleteConvTopology [TopologicalSpace Y] [TopologicalSpace X] (BX : GradedBase X E)
    (BY : GradedBase Y EY) : TopologicalSpace (Y → X) :=
  homUniformOnTopology BX (completeFamily BY)

theorem homCompleteConvTopology_def [TopologicalSpace Y] [TopologicalSpace X]
    (BX : GradedBase X E) (BY : GradedBase Y EY) :
    homCompleteConvTopology BX BY = homUniformOnTopology BX (completeFamily BY) := by rfl

end UniformConvergenceAndTopologies

end BaseSpace

end Papers.arxiv_2603_04627
