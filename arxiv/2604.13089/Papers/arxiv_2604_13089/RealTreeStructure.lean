module

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Papers.arxiv_2604_13089.SaturatedModel
public import TauCeti.Topology.MetricSpace.Length

/-!
# Metric $\mathbb{R}$-Tree Structure of Shnirelman's Asymptotic Space (Theorem 6.2)

This module formalizes Section 6.2 of Alexander Shnirelman's *"On the Structure of Asymptotic Space
of the Lobachevsky Plane"* (`arXiv:2604.13089v1`, `main.tex:728–764`), proving that for any
saturated nonstandard model $M$ and any positive infinitesimal $\varepsilon \in {}^*\mathbb{R}_M$,
the asymptotic hyperbolic space $\mathcal{H}_{0, M} \simeqᵢ \mathcal{F}_M$ is a metric
$\mathbb{R}$-tree (`Metric.IsRealTree`) with unique geodesic segments between any two points.

## Main declarations

- `heightClassAt`, `heightOfClass_heightClassAt`: explicit representative class
  $\lambda_g = \lambda(e^{-g/\varepsilon}) \in (\bot, \lambda_0]$ achieving prescribed finite height
  $g(\lambda_g) = g$ for every $g \in \mathbb{R}_{\ge 0}$ (`main.tex:733`).
- `truncateFunctionData`, `treeBranchHeight_truncateFunctionData_self`,
  `dist_mk_truncateFunctionData_self`, `treeBranchHeight_truncateFunctionData_left`,
  `dist_mk_truncateFunctionData_le`, `mk_truncateFunctionData_eq_of_le_treeBranchHeight`:
  truncation $f|_{[\lambda_g, \lambda_0]}$ of elements of $\mathcal{F}_M$ and branch-height/metric
  identities along vertical segments.
- `explicitTreeGeodesic`, `isGeodesicSegment_explicitTreeGeodesic`,
  `instIsGeodesicSpaceAsymptoticTreeSpace`: Shnirelman's explicit piecewise-linear height schedule
  `(6.1)` and path `(6.2)` (`main.tex:739–756`), proving that $\mathcal{F}_M$ is geodesically
  connected.
- `four_point_treeBranchHeight`, `instIsGromovHyperbolicWithZeroAsymptoticTreeSpace`,
  `theorem_6_2_isRealTree_treeSpace`, `instIsRealTreeAsymptoticTreeSpace`,
  `theorem_6_2_geodesic_unique`, `theorem_6_2_isRealTree_hyperbolicAsympSpace`:
  **Theorem 6.2** (`main.tex:728`), establishing Gromov $0$-hyperbolicity, `Metric.IsRealTree`,
  and uniqueness of geodesic paths on $\mathcal{F}_M$ and $\mathcal{H}_{0, M}$ for saturated
  models $M$.
-/

@[expose] public section

namespace Papers.arxiv_2604_13089

section RealTreeStructure

open scoped Cardinal

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-! ### 1. Prescribed-Height Classes and Function Truncation (`main.tex:733–737`) -/

/-- Representative Archimedean class $\lambda_g = \lambda(e^{-g/\varepsilon})$ realizing height
$g \in \mathbb{R}_{\ge 0}$ (`main.tex:733`). -/
noncomputable def heightClassAt (ε : K) (g : ℝ) : ArchClassGroup K :=
  archClassOf (NonstandardRealExt.starExp (-(NonstandardRealExt.toReal g * ε⁻¹)))

theorem heightOfClass_heightClassAt {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) {g : ℝ} (hg0 : 0 ≤ g) :
    ⊥ < heightClassAt K ε g ∧ heightClassAt K ε g ≤ archClassOne K ∧
      0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K (heightClassAt K ε g)|) ∧
      heightOfClass K ε (heightClassAt K ε g) = g := by
  have hgK : 0 ≤ NonstandardRealExt.toReal (K := K) g :=
    map_nonneg NonstandardRealExt.toReal hg0
  have hρ : 0 ≤ NonstandardRealExt.toReal (K := K) g * ε⁻¹ :=
    mul_nonneg hgK (inv_nonneg.mpr hε_pos.le)
  have hprod : ε * (NonstandardRealExt.toReal (K := K) g * ε⁻¹) =
      NonstandardRealExt.toReal (K := K) g := by
    calc
      ε * (NonstandardRealExt.toReal (K := K) g * ε⁻¹)
        = (ε * ε⁻¹) * NonstandardRealExt.toReal (K := K) g := by ring
      _ = 1 * NonstandardRealExt.toReal (K := K) g := by rw [mul_inv_cancel₀ hε_pos.ne']
      _ = NonstandardRealExt.toReal (K := K) g := one_mul _
  have hρ_fin : 0 ≤ ArchimedeanClass.mk (ε * (NonstandardRealExt.toReal (K := K) g * ε⁻¹)) := by
    rw [hprod]
    exact NonstandardRealExt.archimedeanClassMk_toReal_nonneg g
  have hres := heightOfClass_archClassOf_starExp_neg K hε_inf hρ hρ_fin
  dsimp only at hres
  rw [hprod, NonstandardRealExt.stdPart_toReal] at hres
  exact hres

/-- Truncation $f|_{[\lambda_g, \lambda_0]}$ of an element $f \in \mathcal{F}_M$ to classes of
height $\le g$ (`main.tex:750`). -/
noncomputable def truncateFunctionData {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    (g : ℝ) (hg0 : 0 ≤ g) : AsymptoticFunctionData K ε where
  lowerClass := heightClassAt K ε g
  bot_lt_lowerClass := (heightOfClass_heightClassAt K hε_pos hε_inf hg0).1
  lowerClass_le_one := (heightOfClass_heightClassAt K hε_pos hε_inf hg0).2.1
  finite_height := (heightOfClass_heightClassAt K hε_pos hε_inf hg0).2.2.1
  leadingAngle := f.leadingAngle
  coeff := fun l ↦ if heightClassAt K ε g ≤ l then f.coeff l else 0
  coeff_eq_zero_of_lt := fun l hl ↦ ite_eq_right (not_le.mpr hl)
  coeff_eq_zero_of_ge := fun l hl1 ↦ by
    split_ifs
    · exact f.coeff_eq_zero_of_ge l hl1
    · rfl
  support_wellFounded := by
    let emb : {l : ArchClassGroup K //
        (if heightClassAt K ε g ≤ l then f.coeff l else 0) ≠ 0} →
        {l : ArchClassGroup K // f.coeff l ≠ 0} :=
      fun x ↦ ⟨x.1, fun h0 ↦ x.2 (by rw [h0, ite_self])⟩
    exact Subrelation.wf (fun h ↦ h) (InvImage.wf emb f.support_wellFounded)
  card_support_lt := by
    let emb : {l : ArchClassGroup K //
        (if heightClassAt K ε g ≤ l then f.coeff l else 0) ≠ 0} →
        {l : ArchClassGroup K // f.coeff l ≠ 0} :=
      fun x ↦ ⟨x.1, fun h0 ↦ x.2 (by rw [h0, ite_self])⟩
    have hinj : Function.Injective emb := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun u : {l : ArchClassGroup K // f.coeff l ≠ 0} ↦ u.1) hxy)
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) f.card_support_lt

theorem heightOfClass_truncateFunctionData {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    (g : ℝ) (hg0 : 0 ≤ g) :
    heightOfClass K ε (truncateFunctionData K hε_pos hε_inf f g hg0).lowerClass = g :=
  (heightOfClass_heightClassAt K hε_pos hε_inf hg0).2.2.2

private lemma heightClassAt_le_of_heightOfClass_lt {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) {g : ℝ} (hg0 : 0 ≤ g)
    {l : ArchClassGroup K} (hl_bot : ⊥ < l)
    (hfin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|))
    (hlt : heightOfClass K ε l < g) :
    heightClassAt K ε g ≤ l := by
  by_contra hnot
  have hanti := heightOfClass_antitone K hε_pos hε_inf hl_bot (le_of_not_ge hnot)
    (heightOfClass_heightClassAt K hε_pos hε_inf hg0).2.1 hfin
  rw [(heightOfClass_heightClassAt K hε_pos hε_inf hg0).2.2.2] at hanti
  linarith

theorem treeBranchHeight_truncateFunctionData_self {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    {g : ℝ} (hg0 : 0 ≤ g) (hgle : g ≤ heightOfClass K ε f.lowerClass) :
    treeBranchHeight K ε (truncateFunctionData K hε_pos hε_inf f g hg0) f = g := by
  set ft := truncateFunctionData K hε_pos hε_inf f g hg0
  have hgt : heightOfClass K ε ft.lowerClass = g :=
    heightOfClass_truncateFunctionData K hε_pos hε_inf f g hg0
  have hle : treeBranchHeight K ε ft f ≤ g := by
    have h1 := treeBranchHeight_le_min K hε_pos hε_inf ft f
    rw [hgt, min_eq_left hgle] at h1
    exact h1
  refine le_antisymm hle ?_
  simp only [treeBranchHeight_def, ft, truncateFunctionData, ne_eq, not_true_eq_false, ↓reduceIte]
  refine le_csSup ⟨min (heightOfClass K ε (heightClassAt K ε g)) (heightOfClass K ε f.lowerClass),
    fun _ hh ↦ hh.2.1⟩ ?_
  refine ⟨hg0, ?_, ?_⟩
  · change min (heightOfClass K ε ft.lowerClass) (heightOfClass K ε f.lowerClass) ≥ g
    rw [hgt]
    exact le_min le_rfl hgle
  · intro l _ hfin hlt
    rcases eq_bot_or_bot_lt l with rfl | hl_bot
    · rw [ite_eq_right (not_le.mpr (heightOfClass_heightClassAt K hε_pos hε_inf hg0).1),
        f.coeff_eq_zero_of_lt ⊥ f.bot_lt_lowerClass]
    · exact ite_eq_left (heightClassAt_le_of_heightOfClass_lt K hε_pos hε_inf hg0 hl_bot hfin hlt)

theorem dist_mk_truncateFunctionData_self {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    {g : ℝ} (hg0 : 0 ≤ g) (hgle : g ≤ heightOfClass K ε f.lowerClass) :
    dist (AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f g hg0))
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f) =
      heightOfClass K ε f.lowerClass - g := by
  rw [AsymptoticTreeSpace.dist_mk, treePseudoDist_def,
    heightOfClass_truncateFunctionData,
    treeBranchHeight_truncateFunctionData_self K hε_pos hε_inf f hg0 hgle]
  ring

theorem mk_truncateFunctionData_height {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε) :
    AsymptoticTreeSpace.mk K hε_pos hε_inf
      (truncateFunctionData K hε_pos hε_inf f (heightOfClass K ε f.lowerClass)
        (heightOfClass_nonneg K hε_pos hε_inf f.bot_lt_lowerClass f.lowerClass_le_one)) =
      AsymptoticTreeSpace.mk K hε_pos hε_inf f := by
  rw [← dist_eq_zero, dist_mk_truncateFunctionData_self K hε_pos hε_inf f _ le_rfl, sub_self]

theorem treeBranchHeight_truncateFunctionData_left {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    {g₁ g₂ : ℝ} (hg₁0 : 0 ≤ g₁) (hg₁₂ : g₁ ≤ g₂) :
    treeBranchHeight K ε (truncateFunctionData K hε_pos hε_inf f g₁ hg₁0)
      (truncateFunctionData K hε_pos hε_inf f g₂ (hg₁0.trans hg₁₂)) = g₁ := by
  set ft₁ := truncateFunctionData K hε_pos hε_inf f g₁ hg₁0
  set ft₂ := truncateFunctionData K hε_pos hε_inf f g₂ (hg₁0.trans hg₁₂)
  have hgt₁ : heightOfClass K ε ft₁.lowerClass = g₁ :=
    heightOfClass_truncateFunctionData K hε_pos hε_inf f g₁ hg₁0
  have hgt₂ : heightOfClass K ε ft₂.lowerClass = g₂ :=
    heightOfClass_truncateFunctionData K hε_pos hε_inf f g₂ (hg₁0.trans hg₁₂)
  have hle : treeBranchHeight K ε ft₁ ft₂ ≤ g₁ := by
    have h1 := treeBranchHeight_le_min K hε_pos hε_inf ft₁ ft₂
    rw [hgt₁, hgt₂, min_eq_left hg₁₂] at h1
    exact h1
  refine le_antisymm hle ?_
  simp only [treeBranchHeight_def, ft₁, ft₂, truncateFunctionData, ne_eq, not_true_eq_false,
    ↓reduceIte]
  refine le_csSup ⟨min (heightOfClass K ε (heightClassAt K ε g₁))
    (heightOfClass K ε (heightClassAt K ε g₂)), fun _ hh ↦ hh.2.1⟩ ?_
  refine ⟨hg₁0, ?_, ?_⟩
  · change min (heightOfClass K ε ft₁.lowerClass) (heightOfClass K ε ft₂.lowerClass) ≥ g₁
    rw [hgt₁, hgt₂]
    exact le_min le_rfl hg₁₂
  · intro l _ hfin hlt
    rcases eq_bot_or_bot_lt l with rfl | hl_bot
    · rw [ite_eq_right (not_le.mpr (heightOfClass_heightClassAt K hε_pos hε_inf hg₁0).1),
        ite_eq_right (not_le.mpr
          (heightOfClass_heightClassAt K hε_pos hε_inf (hg₁0.trans hg₁₂)).1)]
    · have hc₁ := heightClassAt_le_of_heightOfClass_lt K hε_pos hε_inf hg₁0 hl_bot hfin hlt
      have hc₂ := heightClassAt_le_of_heightOfClass_lt K hε_pos hε_inf (hg₁0.trans hg₁₂) hl_bot
        hfin (lt_of_lt_of_le hlt hg₁₂)
      rw [ite_eq_left hc₁, ite_eq_left hc₂]

theorem dist_mk_truncateFunctionData_le {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    {g₁ g₂ : ℝ} (hg₁0 : 0 ≤ g₁) (hg₁₂ : g₁ ≤ g₂) :
    dist (AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f g₁ hg₁0))
      (AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f g₂ (hg₁0.trans hg₁₂))) = g₂ - g₁ := by
  rw [AsymptoticTreeSpace.dist_mk, treePseudoDist_def,
    heightOfClass_truncateFunctionData, heightOfClass_truncateFunctionData,
    treeBranchHeight_truncateFunctionData_left K hε_pos hε_inf f hg₁0 hg₁₂]
  ring

theorem mk_truncateFunctionData_eq_of_le_treeBranchHeight {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f₁ f₂ : AsymptoticFunctionData K ε)
    {g : ℝ} (hg0 : 0 ≤ g) (hgh : g ≤ treeBranchHeight K ε f₁ f₂) :
    AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₁ g hg0) =
      AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₂ g hg0) := by
  have hmin := treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂
  have hg₁ : g ≤ heightOfClass K ε f₁.lowerClass := hgh.trans (hmin.trans (min_le_left _ _))
  have hg₂ : g ≤ heightOfClass K ε f₂.lowerClass := hgh.trans (hmin.trans (min_le_right _ _))
  have hbr₁ := treeBranchHeight_truncateFunctionData_self K hε_pos hε_inf f₁ hg0 hg₁
  have hbr₂ := treeBranchHeight_truncateFunctionData_self K hε_pos hε_inf f₂ hg0 hg₂
  set ft₁ := truncateFunctionData K hε_pos hε_inf f₁ g hg0
  set ft₂ := truncateFunctionData K hε_pos hε_inf f₂ g hg0
  have h12 : min (treeBranchHeight K ε ft₁ f₁) (treeBranchHeight K ε f₁ f₂) ≤
      treeBranchHeight K ε ft₁ f₂ :=
    min_treeBranchHeight_le K hε_pos hε_inf ft₁ f₁ f₂
  rw [hbr₁] at h12
  have h23 : min (treeBranchHeight K ε ft₁ f₂) (treeBranchHeight K ε f₂ ft₂) ≤
      treeBranchHeight K ε ft₁ ft₂ :=
    min_treeBranchHeight_le K hε_pos hε_inf ft₁ f₂ ft₂
  rw [treeBranchHeight_comm K f₂ ft₂, hbr₂] at h23
  have hg_le_br : g ≤ treeBranchHeight K ε ft₁ ft₂ :=
    le_trans (le_min ((le_min le_rfl hgh).trans h12) le_rfl) h23
  have hbr_le_g : treeBranchHeight K ε ft₁ ft₂ ≤ g := by
    have h1 := treeBranchHeight_le_min K hε_pos hε_inf ft₁ ft₂
    rw [heightOfClass_truncateFunctionData, heightOfClass_truncateFunctionData, min_self] at h1
    exact h1
  rw [← dist_eq_zero, AsymptoticTreeSpace.dist_mk, treePseudoDist_def,
    heightOfClass_truncateFunctionData, heightOfClass_truncateFunctionData,
    le_antisymm hbr_le_g hg_le_br]
  ring

/-! ### 2. Explicit Geodesic Path `(6.1)`–`(6.2)` (`main.tex:739–756`) -/

/-- Representative-level geodesic curve joining `f₁` to `f₂` in $\mathcal{F}_M$ via equations
`(6.1)` and `(6.2)` (`main.tex:739–753`). -/
noncomputable def explicitTreeGeodesicAux {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f₁ f₂ : AsymptoticFunctionData K ε)
    (s : ℝ) : AsymptoticTreeSpace K hε_pos hε_inf :=
  let g₁ := heightOfClass K ε f₁.lowerClass
  let g₂ := heightOfClass K ε f₂.lowerClass
  let h := treeBranchHeight K ε f₁ f₂
  let len := (g₁ - h) + (g₂ - h)
  let t := s * len
  if t ≤ g₁ - h then
    AsymptoticTreeSpace.mk K hε_pos hε_inf
      (truncateFunctionData K hε_pos hε_inf f₁ (max 0 (g₁ - t)) (le_max_left 0 _))
  else
    AsymptoticTreeSpace.mk K hε_pos hε_inf
      (truncateFunctionData K hε_pos hε_inf f₂ (max 0 (g₂ - (len - t))) (le_max_left 0 _))

/-- Canonical representative in `AsymptoticFunctionData K ε` of an element of
`AsymptoticTreeSpace K hε_pos hε_inf`. -/
noncomputable def treeRep {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x : AsymptoticTreeSpace K hε_pos hε_inf) : AsymptoticFunctionData K ε :=
  let instTop :=
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
  Classical.choose (@SeparationQuotient.surjective_mk _ instTop x)

theorem mk_treeRep {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x : AsymptoticTreeSpace K hε_pos hε_inf) :
    AsymptoticTreeSpace.mk K hε_pos hε_inf (treeRep K hε_pos hε_inf x) = x := by
  let instTop :=
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
  exact Classical.choose_spec (@SeparationQuotient.surjective_mk _ instTop x)

/-- Explicit geodesic curve $\gamma_{x, y} : \mathbb{R} \to \mathcal{F}_M$ joining $x$ to $y$
(`main.tex:748–756`). -/
noncomputable def explicitTreeGeodesic {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x y : AsymptoticTreeSpace K hε_pos hε_inf) (s : ℝ) :
    AsymptoticTreeSpace K hε_pos hε_inf :=
  explicitTreeGeodesicAux K hε_pos hε_inf (treeRep K hε_pos hε_inf x) (treeRep K hε_pos hε_inf y) s

theorem isGeodesicSegment_explicitTreeGeodesicAux {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f₁ f₂ : AsymptoticFunctionData K ε) :
    TauCeti.IsGeodesicSegment (explicitTreeGeodesicAux K hε_pos hε_inf f₁ f₂)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂) := by
  set g₁ := heightOfClass K ε f₁.lowerClass
  set g₂ := heightOfClass K ε f₂.lowerClass
  set h := treeBranchHeight K ε f₁ f₂
  set len := (g₁ - h) + (g₂ - h)
  have hlen_def : len = (g₁ - h) + (g₂ - h) := rfl
  have hg₁0 : 0 ≤ g₁ :=
    heightOfClass_nonneg K hε_pos hε_inf f₁.bot_lt_lowerClass f₁.lowerClass_le_one
  have hg₂0 : 0 ≤ g₂ :=
    heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one
  have hh0 : 0 ≤ h := treeBranchHeight_nonneg K f₁ f₂
  have hh_min := treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂
  have hh_g₁ : h ≤ g₁ := hh_min.trans (min_le_left _ _)
  have hh_g₂ : h ≤ g₂ := hh_min.trans (min_le_right _ _)
  have hlen0 : 0 ≤ len := by linarith
  have hdist_xy : dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂) = len := by
    rw [AsymptoticTreeSpace.dist_mk, treePseudoDist_def]
  have hbranch_eq :
      AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₁ h hh0) =
      AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₂ h hh0) :=
    mk_truncateFunctionData_eq_of_le_treeBranchHeight K hε_pos hε_inf f₁ f₂ hh0 le_rfl
  refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ ?_
  · dsimp only [explicitTreeGeodesicAux]
    simp only [zero_mul]
    rw [ite_eq_left (sub_nonneg.mpr hh_g₁)]
    have hmax : max 0 (g₁ - 0) = g₁ := by rw [sub_zero]; exact max_eq_right hg₁0
    have hcongr : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b →
        truncateFunctionData K hε_pos hε_inf f₁ a ha =
        truncateFunctionData K hε_pos hε_inf f₁ b hb := by
      intro a b ha hb hab; subst hab; rfl
    rw [hcongr _ hg₁0 hmax]
    exact mk_truncateFunctionData_height K hε_pos hε_inf f₁
  · dsimp only [explicitTreeGeodesicAux]
    simp only [one_mul]
    by_cases hle : len ≤ g₁ - h
    · rw [ite_eq_left hle]
      have hlen_eq : len = g₁ - h := le_antisymm hle (by linarith)
      have hg₂_eq : g₂ = h := le_antisymm (by linarith) hh_g₂
      have hmax : max 0 (g₁ - len) = h := by
        rw [hlen_eq, sub_sub_cancel]
        exact max_eq_right hh0
      change AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₁ (max 0 (g₁ - len)) _) = _
      simp only [hmax]
      rw [hbranch_eq]
      have hmk₂ := mk_truncateFunctionData_height K hε_pos hε_inf f₂
      simpa only [g₂, hg₂_eq] using hmk₂
    · rw [ite_eq_right hle]
      have hmax : max 0 (g₂ - (len - len)) = g₂ := by
        rw [sub_self, sub_zero]
        exact max_eq_right hg₂0
      change AsymptoticTreeSpace.mk K hε_pos hε_inf
        (truncateFunctionData K hε_pos hε_inf f₂ (max 0 (g₂ - (len - len))) _) = _
      simp only [hmax]
      exact mk_truncateFunctionData_height K hε_pos hε_inf f₂
  · intro s hs t ht hst
    rw [hdist_xy]
    set t₁ := s * len
    set t₂ := t * len
    have ht₁0 : 0 ≤ t₁ := mul_nonneg hs.1 hlen0
    have ht₁₂ : t₁ ≤ t₂ := mul_le_mul_of_nonneg_right hst hlen0
    have ht₂_len : t₂ ≤ len := by
      have := mul_le_mul_of_nonneg_right ht.2 hlen0
      rwa [one_mul] at this
    dsimp only [explicitTreeGeodesicAux]
    by_cases h₂_le : t₂ ≤ g₁ - h
    · have h₁_le : t₁ ≤ g₁ - h := ht₁₂.trans h₂_le
      rw [ite_eq_left h₁_le, ite_eq_left h₂_le]
      change dist
        (AsymptoticTreeSpace.mk K hε_pos hε_inf
          (truncateFunctionData K hε_pos hε_inf f₁ (max 0 (g₁ - t₁)) _))
        (AsymptoticTreeSpace.mk K hε_pos hε_inf
          (truncateFunctionData K hε_pos hε_inf f₁ (max 0 (g₁ - t₂)) _)) ≤ _
      have hm₁ : max 0 (g₁ - t₁) = g₁ - t₁ := max_eq_right (by linarith)
      have hm₂ : max 0 (g₁ - t₂) = g₁ - t₂ := max_eq_right (by linarith)
      simp only [hm₁, hm₂]
      rw [dist_comm, dist_mk_truncateFunctionData_le K hε_pos hε_inf f₁
        (by linarith) (sub_le_sub_left ht₁₂ g₁)]
      have hdiff : t₂ - t₁ = (t - s) * len := by dsimp only [t₁, t₂]; ring
      linarith
    · by_cases h₁_le : t₁ ≤ g₁ - h
      · rw [ite_eq_left h₁_le, ite_eq_right h₂_le]
        change dist
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₁ (max 0 (g₁ - t₁)) _))
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₂ (max 0 (g₂ - (len - t₂))) _)) ≤ _
        have hm₁ : max 0 (g₁ - t₁) = g₁ - t₁ := max_eq_right (by linarith)
        have hm₂ : max 0 (g₂ - (len - t₂)) = g₂ - (len - t₂) :=
          max_eq_right (by linarith)
        simp only [hm₁, hm₂]
        set m := AsymptoticTreeSpace.mk K hε_pos hε_inf
          (truncateFunctionData K hε_pos hε_inf f₁ h hh0)
        have hd₁ : dist (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₁ (g₁ - t₁) (by linarith))) m =
            (g₁ - t₁) - h := by
          rw [dist_comm, dist_mk_truncateFunctionData_le K hε_pos hε_inf f₁
            hh0 (by linarith)]
        have hd₂ : dist m (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₂ (g₂ - (len - t₂)) (by linarith))) =
            (g₂ - (len - t₂)) - h := by
          rw [hbranch_eq, dist_mk_truncateFunctionData_le K hε_pos hε_inf f₂
            hh0 (by linarith)]
        have htri := dist_triangle
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₁ (g₁ - t₁) (by linarith)))
          m
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₂ (g₂ - (len - t₂)) (by linarith)))
        have hsum : ((g₁ - t₁) - h) + ((g₂ - (len - t₂)) - h) = (t - s) * len := by
          rw [hlen_def]; dsimp only [t₁, t₂]; ring
        linarith
      · rw [ite_eq_right h₁_le, ite_eq_right h₂_le]
        change dist
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₂ (max 0 (g₂ - (len - t₁))) _))
          (AsymptoticTreeSpace.mk K hε_pos hε_inf
            (truncateFunctionData K hε_pos hε_inf f₂ (max 0 (g₂ - (len - t₂))) _)) ≤ _
        have hm₁ : max 0 (g₂ - (len - t₁)) = g₂ - (len - t₁) :=
          max_eq_right (by linarith)
        have hm₂ : max 0 (g₂ - (len - t₂)) = g₂ - (len - t₂) :=
          max_eq_right (by linarith)
        simp only [hm₁, hm₂]
        rw [dist_mk_truncateFunctionData_le K hε_pos hε_inf f₂
          (by linarith) (sub_le_sub_left (sub_le_sub_left ht₁₂ len) g₂)]
        have hdiff : t₂ - t₁ = (t - s) * len := by dsimp only [t₁, t₂]; ring
        linarith

theorem isGeodesicSegment_explicitTreeGeodesic {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x y : AsymptoticTreeSpace K hε_pos hε_inf) :
    TauCeti.IsGeodesicSegment (explicitTreeGeodesic K hε_pos hε_inf x y) x y := by
  have hx := mk_treeRep K hε_pos hε_inf x
  have hy := mk_treeRep K hε_pos hε_inf y
  have hseg := isGeodesicSegment_explicitTreeGeodesicAux K hε_pos hε_inf
    (treeRep K hε_pos hε_inf x) (treeRep K hε_pos hε_inf y)
  change TauCeti.IsGeodesicSegment
    (fun s ↦ explicitTreeGeodesicAux K hε_pos hε_inf
      (treeRep K hε_pos hε_inf x) (treeRep K hε_pos hε_inf y) s) x y
  simpa only [hx, hy] using hseg

/-- Shnirelman's tree space $\mathcal{F}_M$ is a geodesic metric space (`main.tex:756`). -/
instance instIsGeodesicSpaceAsymptoticTreeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    TauCeti.IsGeodesicSpace (AsymptoticTreeSpace K hε_pos hε_inf) where
  exists_isGeodesicSegment x y :=
    ⟨explicitTreeGeodesic K hε_pos hε_inf x y,
      isGeodesicSegment_explicitTreeGeodesic K hε_pos hε_inf x y⟩

/-! ### 3. Gromov $0$-Hyperbolicity, Uniqueness of Geodesics & Theorem 6.2 (`main.tex:728, 758`) -/

/-- Four-point ultrametric inequality for `treeBranchHeight`:
$\min(h_{13} + h_{24}, h_{14} + h_{23}) \le h_{12} + h_{34}$. -/
theorem four_point_treeBranchHeight {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f₁ f₂ f₃ f₄ : AsymptoticFunctionData K ε) :
    min (treeBranchHeight K ε f₁ f₃ + treeBranchHeight K ε f₂ f₄)
        (treeBranchHeight K ε f₁ f₄ + treeBranchHeight K ε f₂ f₃) ≤
      treeBranchHeight K ε f₁ f₂ + treeBranchHeight K ε f₃ f₄ := by
  set h₁₂ := treeBranchHeight K ε f₁ f₂
  set h₃₄ := treeBranchHeight K ε f₃ f₄
  set h₁₃ := treeBranchHeight K ε f₁ f₃
  set h₂₄ := treeBranchHeight K ε f₂ f₄
  set h₁₄ := treeBranchHeight K ε f₁ f₄
  set h₂₃ := treeBranchHeight K ε f₂ f₃
  have u₁₃₂ : min h₁₃ h₂₃ ≤ h₁₂ := by
    simpa only [h₁₃, h₂₃, h₁₂, treeBranchHeight_comm K f₂ f₃] using
      min_treeBranchHeight_le K hε_pos hε_inf f₁ f₃ f₂
  have u₁₄₂ : min h₁₄ h₂₄ ≤ h₁₂ := by
    simpa only [h₁₄, h₂₄, h₁₂, treeBranchHeight_comm K f₂ f₄] using
      min_treeBranchHeight_le K hε_pos hε_inf f₁ f₄ f₂
  have u₃₁₄ : min h₁₃ h₁₄ ≤ h₃₄ := by
    simpa only [h₁₃, h₁₄, h₃₄, treeBranchHeight_comm K f₃ f₁] using
      min_treeBranchHeight_le K hε_pos hε_inf f₃ f₁ f₄
  have u₃₂₄ : min h₂₃ h₂₄ ≤ h₃₄ := by
    simpa only [h₂₃, h₂₄, h₃₄, treeBranchHeight_comm K f₃ f₂] using
      min_treeBranchHeight_le K hε_pos hε_inf f₃ f₂ f₄
  rcases le_total h₁₃ h₂₃ with h13_23 | h23_13
  · have h13_le_12 : h₁₃ ≤ h₁₂ := (min_eq_left h13_23) ▸ u₁₃₂
    rcases le_total h₁₄ h₂₄ with h14_24 | h24_14
    · have h14_le_12 : h₁₄ ≤ h₁₂ := (min_eq_left h14_24) ▸ u₁₄₂
      rcases le_total h₂₃ h₂₄ with h23_24 | h24_23
      · have h23_le_34 : h₂₃ ≤ h₃₄ := (min_eq_left h23_24) ▸ u₃₂₄
        exact min_le_of_right_le (by linarith)
      · have h24_le_34 : h₂₄ ≤ h₃₄ := (min_eq_right h24_23) ▸ u₃₂₄
        exact min_le_of_left_le (by linarith)
    · have h24_le_12 : h₂₄ ≤ h₁₂ := (min_eq_right h24_14) ▸ u₁₄₂
      rcases le_total h₁₃ h₁₄ with h13_14 | h14_13
      · have h13_le_34 : h₁₃ ≤ h₃₄ := (min_eq_left h13_14) ▸ u₃₁₄
        exact min_le_of_left_le (by linarith)
      · have h14_le_34 : h₁₄ ≤ h₃₄ := (min_eq_right h14_13) ▸ u₃₁₄
        exact min_le_of_left_le (by linarith)
  · have h23_le_12 : h₂₃ ≤ h₁₂ := (min_eq_right h23_13) ▸ u₁₃₂
    rcases le_total h₁₄ h₂₄ with h14_24 | h24_14
    · have h14_le_12 : h₁₄ ≤ h₁₂ := (min_eq_left h14_24) ▸ u₁₄₂
      rcases le_total h₁₃ h₁₄ with h13_14 | h14_13
      · have h13_le_34 : h₁₃ ≤ h₃₄ := (min_eq_left h13_14) ▸ u₃₁₄
        exact min_le_of_right_le (by linarith)
      · have h14_le_34 : h₁₄ ≤ h₃₄ := (min_eq_right h14_13) ▸ u₃₁₄
        exact min_le_of_right_le (by linarith)
    · have h24_le_12 : h₂₄ ≤ h₁₂ := (min_eq_right h24_14) ▸ u₁₄₂
      rcases le_total h₁₃ h₁₄ with h13_14 | h14_13
      · have h13_le_34 : h₁₃ ≤ h₃₄ := (min_eq_left h13_14) ▸ u₃₁₄
        exact min_le_of_left_le (by linarith)
      · have h14_le_34 : h₁₄ ≤ h₃₄ := (min_eq_right h14_13) ▸ u₃₁₄
        exact min_le_of_right_le (by linarith)

/-- Gromov $0$-hyperbolicity of Shnirelman's tree space $\mathcal{F}_M$. -/
theorem isGromovHyperbolicWith_zero_asymptoticTreeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Metric.IsGromovHyperbolicWith 0 (AsymptoticTreeSpace K hε_pos hε_inf) := by
  rw [Metric.isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun x y z w ↦ ?_⟩
  let instTop :=
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
  obtain ⟨f₁, rfl⟩ := @SeparationQuotient.surjective_mk _ instTop x
  obtain ⟨f₂, rfl⟩ := @SeparationQuotient.surjective_mk _ instTop y
  obtain ⟨f₃, rfl⟩ := @SeparationQuotient.surjective_mk _ instTop z
  obtain ⟨f₄, rfl⟩ := @SeparationQuotient.surjective_mk _ instTop w
  change dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂) +
    dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₃)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₄) ≤
    max (dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
        (AsymptoticTreeSpace.mk K hε_pos hε_inf f₃) +
      dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂)
        (AsymptoticTreeSpace.mk K hε_pos hε_inf f₄))
    (dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
        (AsymptoticTreeSpace.mk K hε_pos hε_inf f₄) +
      dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂)
        (AsymptoticTreeSpace.mk K hε_pos hε_inf f₃)) + 2 * 0
  simp only [AsymptoticTreeSpace.dist_mk, treePseudoDist_def, mul_zero, add_zero]
  have h4 := four_point_treeBranchHeight K hε_pos hε_inf f₁ f₂ f₃ f₄
  rcases min_le_iff.mp h4 with hleft | hright
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- **Theorem 6.2 (Tree Space, `main.tex:728`)**: for every nonstandard model $M$ and positive
infinitesimal $\varepsilon \in {}^*\mathbb{R}_M$, $\mathcal{F}_M$ is a metric $\mathbb{R}$-tree
(`Metric.IsRealTree`). -/
theorem theorem_6_2_isRealTree_treeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Metric.IsRealTree (AsymptoticTreeSpace K hε_pos hε_inf) where
  toIsGeodesicSpace := instIsGeodesicSpaceAsymptoticTreeSpace K hε_pos hε_inf
  isGromovHyperbolicWith_zero :=
    isGromovHyperbolicWith_zero_asymptoticTreeSpace K hε_pos hε_inf

/-- Canonical `Metric.IsRealTree` typeclass instance on `AsymptoticTreeSpace K hε_pos hε_inf`. -/
noncomputable instance instIsRealTreeAsymptoticTreeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Metric.IsRealTree (AsymptoticTreeSpace K hε_pos hε_inf) :=
  theorem_6_2_isRealTree_treeSpace K hε_pos hε_inf

/-- **Theorem 6.2 (Geodesic Uniqueness, `main.tex:731, 758–764`)**: every geodesic segment
$\gamma : [0, 1] \to \mathcal{F}_M$ joining $x$ to $y$ coincides pointwise with
`explicitTreeGeodesic K hε_pos hε_inf x y` and has image equal to the metric segment $[x, y]$. -/
theorem theorem_6_2_geodesic_unique {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε)
    {x y : AsymptoticTreeSpace K hε_pos hε_inf}
    {γ : ℝ → AsymptoticTreeSpace K hε_pos hε_inf}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = explicitTreeGeodesic K hε_pos hε_inf x y s) ∧
      γ '' Set.Icc (0 : ℝ) 1 = Metric.metricSegment (AsymptoticTreeSpace K hε_pos hε_inf) x y := by
  have hexp := isGeodesicSegment_explicitTreeGeodesic K hε_pos hε_inf x y
  refine ⟨fun s hs ↦ ?_, Metric.IsRealTree.image_Icc_eq_metricSegment hγ⟩
  exact Metric.IsRealTree.eq_of_mem_metricSegment_of_dist_eq
    (hγ.apply_mem_metricSegment hs)
    (hexp.apply_mem_metricSegment hs)
    ((hγ.dist_source_apply hs).trans (hexp.dist_source_apply hs).symm)

/-- **Theorem 6.2 (`main.tex:728`)**: if $M$ is a saturated nonstandard model, then the asymptotic
space $\mathcal{H}_{0, M}$ of the Lobachevsky plane is a metric $\mathbb{R}$-tree
(`Metric.IsRealTree`). -/
theorem theorem_6_2_isRealTree_hyperbolicAsympSpace
    (hsat : @FirstOrder.Language.IsSaturated nonstandardRealLanguage K (nonstandardRealStructure K))
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Metric.IsRealTree (HyperbolicAsympSpace K hε_pos hε_inf) :=
  (saturated_hyperbolicAsympEquivTreeSpace K hsat hε_pos hε_inf).isRealTree_iff.mpr
    (theorem_6_2_isRealTree_treeSpace K hε_pos hε_inf)

end RealTreeStructure

end Papers.arxiv_2604_13089
