module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismat Beg, Muhammad Aslam Javed, "Nadler
   Theorem on Generalized Metric Spaces with Weighted Graphs", arXiv:2610.32240,
   https://arxiv.org/abs/2610.32240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Topology.BMetricSpace.Hyperspace

/-!
# Generalized Metric Spaces with Weighted Graphs and One-Sided Excess

This module develops asymmetric generalized metric spaces equipped with edge-graded reflexive
digraphs, closed-bounded subsets $CB(K)$, and the one-sided excess $H(A, B)$: moduli and
Birkhoff–Kakutani metrization, the quantitative relaxed-triangle regime ($M \ge 1$) with symmetric
and asymmetric benchmarks, level cuts $G_\alpha$ and symmetrized level-cut diameter $N(\alpha)$, and
approximate selection for $CB(K)$.

## Main declarations

- `HasSymmetryModulus`, `HasTriangleModulus`, `entourage`,
  `exists_metricSpace_hasBasis_entourage`, `IsGeneralizedMetric`
- `IsRelaxedTriangleWith`, `one_le_of_relaxed_triangle`,
  `isBMetric_iff_symm_and_relaxedTriangle`, `asymSqDist`, `isGeneralizedMetric_asymSqDist`
- `WeightedDigraph`, `WeightedDigraph.levelCut`, `WeightedDigraph.symmLevelCut`,
  `WeightedDigraph.levelCutDiam`, `WeightedDigraph.levelCutDiam_eq_biSup_sInf_chain`,
  `WeightedDigraph.connectedThresholds`
- `IsClosedBoundedSub`, `ClosedBoundedSub`, `IsClosedBoundedMapOn`, `eexcess`, `excess`,
  `ClosedBoundedSub.exists_ofReal_dist_le_eexcess_add`, `exists_dist_le_excess_add`

## Source correspondence

- `Beg.tex`, Section 2 (`Beg.tex:61-177`):
  - Eq. (1) (`Beg.tex:64`), Assumptions 2.1–2.2 (`Beg.tex:69-75`): `HasSymmetryModulus`,
    `HasTriangleModulus`, `HasSymmetryModulus.exists_monotone_le`,
    `HasTriangleModulus.exists_monotone_le`, `entourage`, `exists_metricSpace_hasBasis_entourage`,
    `IsGeneralizedMetric`, `IsGeneralizedMetric.tendsto_nhds_iff`,
    `IsGeneralizedMetric.tendsto_nhds_iff_left`, `IsGeneralizedMetric.tendsto_nhds_iff_right`,
    `IsGeneralizedMetric.cauchySeq_iff`.
  - Eq. (2) (`Beg.tex:84`): `IsRelaxedTriangleWith`, `one_le_of_relaxed_triangle`,
    `IsRelaxedTriangleWith.hasTriangleModulus`, `isGeneralizedMetric_dist`,
    `isRelaxedTriangleWith_one_dist`, `isBMetric_iff_symm_and_relaxedTriangle`,
    `isGeneralizedMetric_sqDist`, `isRelaxedTriangleWith_two_sqDist`, `asymSqDist`,
    `isGeneralizedMetric_asymSqDist`, `isRelaxedTriangleWith_two_asymSqDist`,
    `exists_asymSqDist_ne_symm`.
  - Eq. (3) (`Beg.tex:90`): `WeightedDigraph`, `WeightedDigraph.ofGrade`,
    `WeightedDigraph.complete`, `WeightedDigraph.equivArcSetGrade`, `WeightedDigraph.levelCut`,
    `WeightedDigraph.levelCut_anti`, `WeightedDigraph.symmLevelCut`,
    `WeightedDigraph.IsSymmChainIn`, `WeightedDigraph.levelCutDiam`,
    `WeightedDigraph.levelCutDiam_mono`, `WeightedDigraph.levelCutDiam_eq_biSup_sInf_chain`,
    `WeightedDigraph.connectedThresholds`.
  - Eq. (4) (`Beg.tex:160`), Lemma 2.4 (`Beg.tex:165-176`): `IsClosedBoundedSub`,
    `ClosedBoundedSub`, `IsClosedBoundedMapOn`, `eexcess`, `ofReal_ptSetDist_le_eexcess`,
    `exists_ofReal_dist_le_eexcess_add_of_nonempty`,
    `ClosedBoundedSub.exists_ofReal_dist_le_eexcess_add`, `excess`, `bddAbove_image_ptSetDist`,
    `eexcess_eq_ofReal_excess`, `ptSetDist_le_excess`, `exists_dist_le_excess_add_of_bddAbove`,
    `exists_dist_le_excess_add_of_isBoundedSet`, `exists_dist_le_excess_add`,
    `ClosedBoundedSub.exists_dist_le_excess_add`,
    `exists_not_bddAbove_ptSetDist_of_isGeneralizedMetric`.

## Formalization Notes

- In `Beg.tex` (lines 165–176), Lemma 2.4 asserts approximate selection
  $d(a, b) \le H(A, B) + \gamma$ for $A, B \in CB(K)$ using only nonnegativity of $d$.
  Interpreting $H(A, B)$ in $[0, \infty]$ (`eexcess`),
  `ClosedBoundedSub.exists_ofReal_dist_le_eexcess_add` holds unconditionally from nonnegativity of
  $d$ alone. For real-valued `excess` (defined via `Real.sSup`, which returns $0$ on unbounded
  sets), `{d(a, B) | a ∈ A}` must be bounded above (`exists_dist_le_excess_add_of_bddAbove`), as
  guaranteed by `IsRelaxedTriangleWith M d` (`exists_dist_le_excess_add`, which holds throughout
  Sections 3–4 per `Beg.tex:180`); `exists_not_bddAbove_ptSetDist_of_isGeneralizedMetric` constructs
  a complete generalized metric space without `IsRelaxedTriangleWith` where $A, B \in CB(K)$
  have $\{d(a, B) \mid a \in A\}$ unbounded above ($H^{\mathrm{ext}}(A, B) = \infty$).
-/

public section

open Filter Function Relation Set
open scoped Topology Uniformity SetRel

namespace Papers.arxiv_2610_32240

/-! ### Symmetry and Triangle Moduli, Entourages, and Uniformity -/

section ModuliAndEntourages
variable {X : Type*}

/-- Symmetry modulus: $\forall \varepsilon > 0,\; \exists \delta > 0,\;
d(x, y) \le \delta \implies d(y, x) \le \varepsilon$. -/
@[expose] def HasSymmetryModulus (d : X → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, d x y ≤ δ → d y x ≤ ε
lemma hasSymmetryModulus_def (d : X → X → ℝ) :
    HasSymmetryModulus d = (∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, d x y ≤ δ → d y x ≤ ε) := rfl
@[grind =] lemma hasSymmetryModulus_iff {d : X → X → ℝ} :
    HasSymmetryModulus d ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, d x y ≤ δ → d y x ≤ ε := Iff.rfl
/-- Every symmetric distance function satisfies `HasSymmetryModulus` with $\delta = \varepsilon$. -/
theorem HasSymmetryModulus.of_symm {d : X → X → ℝ} (hsymm : ∀ x y, d x y = d y x) :
    HasSymmetryModulus d := fun ε hε ↦ ⟨ε, hε, fun {x y} hxy ↦ (hsymm y x).trans_le hxy⟩

/-- Triangle modulus: $\forall \varepsilon > 0,\; \exists \delta > 0,\;
d(x, y) \le \delta \land d(y, z) \le \delta \implies d(x, z) \le \varepsilon$. -/
@[expose] def HasTriangleModulus (d : X → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y z : X⦄, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε
lemma hasTriangleModulus_def (d : X → X → ℝ) : HasTriangleModulus d =
    (∀ ε > 0, ∃ δ > 0, ∀ ⦃x y z : X⦄, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε) := rfl
@[grind =] lemma hasTriangleModulus_iff {d : X → X → ℝ} : HasTriangleModulus d ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y z : X⦄, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε := Iff.rfl

private lemma exists_monotone_le_of_modulus {P : ℝ → ℝ → Prop}
    (hmono : ∀ ⦃r₁ r₂ ε₁ ε₂ : ℝ⦄, r₁ ≤ r₂ → ε₁ ≤ ε₂ → P r₂ ε₁ → P r₁ ε₂)
    (hex : ∀ ε > 0, ∃ δ > 0, P δ ε) :
    ∃ δ : ℝ → ℝ, Monotone δ ∧ ∀ ε > 0, 0 < δ ε ∧ δ ε ≤ ε ∧ P (δ ε) ε := by
  let S : ℝ → Set ℝ := fun ε ↦ {r | 0 ≤ r ∧ r ≤ ε ∧ P r ε}
  have hBdd : ∀ ε, BddAbove (S ε) := fun ε ↦ ⟨ε, fun _ hr ↦ hr.2.1⟩
  have hPos : ∀ {ε : ℝ}, 0 < ε → ∃ r ∈ S ε, 0 < r := fun {ε} hε ↦ by
    rcases hex ε hε with ⟨δ₀, hδ₀, hmod⟩
    exact ⟨min δ₀ ε, ⟨(lt_min hδ₀ hε).le, min_le_right _ _,
      hmono (min_le_left _ _) le_rfl hmod⟩, lt_min hδ₀ hε⟩
  let δ : ℝ → ℝ := fun ε ↦ if 0 < ε then sSup (S ε) / 2 else 0
  have hδ_props : ∀ {ε : ℝ}, 0 < ε → 0 < δ ε ∧ δ ε ≤ ε ∧ P (δ ε) ε := fun {ε} hε ↦ by
    rcases hPos hε with ⟨r₀, hr₀S, hr₀⟩
    have hsup_pos : 0 < sSup (S ε) := hr₀.trans_le (le_csSup (hBdd ε) hr₀S)
    have hsup_le : sSup (S ε) ≤ ε := csSup_le ⟨r₀, hr₀S⟩ fun _ hr ↦ hr.2.1
    have hδ_eq : δ ε = sSup (S ε) / 2 := by dsimp only [δ]; split_ifs; rfl
    refine ⟨by linarith, by linarith, ?_⟩
    rcases (lt_csSup_iff (hBdd ε) ⟨r₀, hr₀S⟩).mp (by linarith : δ ε < sSup (S ε)) with
      ⟨r, hrS, hδr⟩
    exact hmono hδr.le le_rfl hrS.2.2
  refine ⟨δ, fun a b hab ↦ ?_, fun ε hε ↦ hδ_props hε⟩
  dsimp only [δ]; split_ifs with ha hb hb'
  · rcases hPos ha with ⟨r₀, hr₀S, _⟩
    linarith [csSup_le_csSup (hBdd b) ⟨r₀, hr₀S⟩
      (fun r hr ↦ ⟨hr.1, hr.2.1.trans hab, hmono le_rfl hab hr.2.2⟩)]
  · exact (hb (ha.trans_le hab)).elim
  · rcases hPos hb' with ⟨r₀, hr₀S, hr₀⟩
    linarith [hr₀.trans_le (le_csSup (hBdd b) hr₀S)]
  · exact le_rfl

/-- Under `HasSymmetryModulus d`, the symmetry modulus can be chosen monotone with
$0 < \delta(\varepsilon) \le \varepsilon$ for all $\varepsilon > 0$. -/
theorem HasSymmetryModulus.exists_monotone_le {d : X → X → ℝ} (h : HasSymmetryModulus d) :
    ∃ δ : ℝ → ℝ, Monotone δ ∧
      ∀ ε > 0, 0 < δ ε ∧ δ ε ≤ ε ∧ ∀ ⦃x y : X⦄, d x y ≤ δ ε → d y x ≤ ε :=
  exists_monotone_le_of_modulus
    (fun {_ _ _ _} hr hε hp {_ _} hxy ↦ (hp (hxy.trans hr)).trans hε) h

/-- Under `HasTriangleModulus d`, the triangle modulus can be chosen monotone with
$0 < \delta(\varepsilon) \le \varepsilon$ for all $\varepsilon > 0$. -/
theorem HasTriangleModulus.exists_monotone_le {d : X → X → ℝ} (h : HasTriangleModulus d) :
    ∃ δ : ℝ → ℝ, Monotone δ ∧
      ∀ ε > 0, 0 < δ ε ∧ δ ε ≤ ε ∧ ∀ ⦃x y z : X⦄, d x y ≤ δ ε → d y z ≤ δ ε → d x z ≤ ε :=
  exists_monotone_le_of_modulus
    (fun {_ _ _ _} hr hε hp {_ _ _} hxy hyz ↦ (hp (hxy.trans hr) (hyz.trans hr)).trans hε) h

/-- Symmetric $\varepsilon$-entourage
$U(\varepsilon) = \{(x, y) \in X \times X \mid d(x, y) \le \varepsilon \land
d(y, x) \le \varepsilon\}$. -/
@[expose] def entourage (d : X → X → ℝ) (ε : ℝ) : Set (X × X) := {p | d p.1 p.2 ≤ ε ∧ d p.2 p.1 ≤ ε}
lemma entourage_def (d : X → X → ℝ) (ε : ℝ) :
    entourage d ε = {p | d p.1 p.2 ≤ ε ∧ d p.2 p.1 ≤ ε} := rfl
@[simp, grind =] lemma mem_entourage_iff {d : X → X → ℝ} {ε : ℝ} {p : X × X} :
    p ∈ entourage d ε ↔ d p.1 p.2 ≤ ε ∧ d p.2 p.1 ≤ ε := Iff.rfl
/-- Symmetry of `GeneralizedMetric.entourage` under swapping coordinates. -/
theorem entourage_symm {d : X → X → ℝ} {ε : ℝ} {x y : X} :
    (x, y) ∈ entourage d ε ↔ (y, x) ∈ entourage d ε := and_comm
@[simp] theorem preimage_swap_entourage (d : X → X → ℝ) (ε : ℝ) :
    Prod.swap ⁻¹' entourage d ε = entourage d ε := by ext ⟨x, y⟩; exact and_comm
/-- Monotonicity of `GeneralizedMetric.entourage` in the threshold $\varepsilon$. -/
theorem entourage_mono {d : X → X → ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    entourage d ε₁ ⊆ entourage d ε₂ := fun _ hp ↦ ⟨hp.1.trans h, hp.2.trans h⟩
/-- Every diagonal pair $(x, x)$ belongs to `entourage d ε` when $d(x, x) = 0 \le \varepsilon$. -/
theorem refl_mem_entourage {d : X → X → ℝ} (hself : ∀ x, d x x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (x : X) : (x, x) ∈ entourage d ε := by simp [hself x, hε]
/-- Under `HasTriangleModulus d`, every $U(\varepsilon)$ with $\varepsilon > 0$ contains
$U(\delta) \circ U(\delta)$ for some $\delta > 0$. -/
theorem HasTriangleModulus.exists_entourage_comp_subset {d : X → X → ℝ}
    (htri : HasTriangleModulus d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, entourage d δ ○ entourage d δ ⊆ entourage d ε := by
  rcases htri ε hε with ⟨δ, hδ, hmod⟩
  exact ⟨δ, hδ, fun ⟨_, _⟩ ⟨_, hxy, hyz⟩ ↦ ⟨hmod hxy.1 hyz.1, hmod hyz.2 hxy.2⟩⟩

private lemma t0Space_of_hasBasis_entourage [UniformSpace X] {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (hBasis : (uniformity X).HasBasis (0 < ·) (entourage d)) : T0Space X := by
  rw [t0Space_iff_uniformity]
  intro x y hxy
  refine (hzero x y).mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hnonneg x y))
  linarith [(hxy (entourage d ε) (hBasis.mem_of_mem hε)).1]

/-- Birkhoff–Kakutani metrizability: if $d \ge 0$ satisfies $d(x, y) = 0 \iff x = y$ and
`HasTriangleModulus d`, then $\{U(\varepsilon) \mid \varepsilon > 0\}$ is a basis for the
uniformity of a `MetricSpace X`. -/
theorem exists_metricSpace_hasBasis_entourage {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (htri : HasTriangleModulus d) :
    ∃ m : MetricSpace X,
      @Filter.HasBasis (X × X) ℝ (@uniformity X m.toUniformSpace) (0 < ·) (entourage d) := by
  have hself : ∀ x, d x x = 0 := fun x ↦ (hzero x x).mpr rfl
  let core : UniformSpace.Core X :=
    { uniformity := ⨅ ε > (0 : ℝ), 𝓟 (entourage d ε)
      refl := le_iInf₂ fun ε hε ↦ principal_mono.2 fun p (hp : p.1 = p.2) ↦ by
        rcases p with ⟨x, y⟩; dsimp at hp; subst hp; exact refl_mem_entourage hself hε.le x
      symm := tendsto_iInf_iInf fun ε ↦ tendsto_iInf_iInf fun _ ↦
        tendsto_principal_principal.2 fun _ hp ↦ entourage_symm.mp hp
      comp := le_iInf₂ fun ε hε ↦ by
        rcases htri.exists_entourage_comp_subset hε with ⟨δ, hδ, hsub⟩
        exact le_principal_iff.2 <| mem_of_superset
          (mem_lift' <| mem_iInf_of_mem δ <| mem_iInf_of_mem hδ <| mem_principal_self _) hsub }
  let u : UniformSpace X := UniformSpace.ofCore core
  have hBasis : (@uniformity X u).HasBasis (0 < ·) (entourage d) :=
    hasBasis_biInf_principal'
      (fun ε₁ h₁ ε₂ h₂ ↦ ⟨min ε₁ ε₂, lt_min h₁ h₂,
        entourage_mono (min_le_left _ _), entourage_mono (min_le_right _ _)⟩) ⟨1, zero_lt_one⟩
  have hNatBasis : (@uniformity X u).HasBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ entourage d (1 / ((n : ℝ) + 1))) := by
    refine hBasis.to_hasBasis (fun ε hε ↦ ?_)
      (fun n _ ↦ ⟨1 / ((n : ℝ) + 1), by positivity, Subset.rfl⟩)
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    exact ⟨n, trivial, entourage_mono hn.le⟩
  exact ⟨@UniformSpace.metricSpace X u hNatBasis.isCountablyGenerated
    (@t0Space_of_hasBasis_entourage X u d hnonneg hzero hBasis), hBasis⟩

/-- A nonnegative distance-like function $d : X \times X \to \mathbb{R}$ is a *generalized metric*
compatible with `UniformSpace X` if $d(x, y) = 0 \iff x = y$, $d$ admits symmetry and triangle
moduli, and $\{U(\varepsilon) \mid \varepsilon > 0\}$ is a basis of `uniformity X`. -/
@[expose] def IsGeneralizedMetric [UniformSpace X] (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ HasSymmetryModulus d ∧
    HasTriangleModulus d ∧ Filter.HasBasis (uniformity X) (0 < ·) (entourage d)
lemma isGeneralizedMetric_def [UniformSpace X] (d : X → X → ℝ) :
    IsGeneralizedMetric d =
      ((∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ HasSymmetryModulus d ∧
        HasTriangleModulus d ∧ Filter.HasBasis (uniformity X) (0 < ·) (entourage d)) := rfl
@[grind =] lemma isGeneralizedMetric_iff [UniformSpace X] {d : X → X → ℝ} :
    IsGeneralizedMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ HasSymmetryModulus d ∧
        HasTriangleModulus d ∧ Filter.HasBasis (uniformity X) (0 < ·) (entourage d) := Iff.rfl

section IsGeneralizedMetricAPI
variable [UniformSpace X] {d : X → X → ℝ}

lemma IsGeneralizedMetric.nonneg (hd : IsGeneralizedMetric d) (x y : X) : 0 ≤ d x y := hd.1 x y
lemma IsGeneralizedMetric.eq_zero_iff (hd : IsGeneralizedMetric d) {x y : X} : d x y = 0 ↔ x = y :=
  hd.2.1 x y
lemma IsGeneralizedMetric.self (hd : IsGeneralizedMetric d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl
lemma IsGeneralizedMetric.pos_of_ne (hd : IsGeneralizedMetric d) {x y : X} (hxy : x ≠ y) :
    0 < d x y := lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))
lemma IsGeneralizedMetric.hasSymmetryModulus (hd : IsGeneralizedMetric d) : HasSymmetryModulus d :=
  hd.2.2.1
lemma IsGeneralizedMetric.hasTriangleModulus (hd : IsGeneralizedMetric d) : HasTriangleModulus d :=
  hd.2.2.2.1
lemma IsGeneralizedMetric.hasBasis_uniformity (hd : IsGeneralizedMetric d) :
    Filter.HasBasis (uniformity X) (0 < ·) (entourage d) := hd.2.2.2.2
/-- Every uniform space carrying a compatible generalized metric is Hausdorff (`T2Space`). -/
theorem IsGeneralizedMetric.t2Space (hd : IsGeneralizedMetric d) : T2Space X :=
  have := t0Space_of_hasBasis_entourage hd.nonneg (fun _ _ ↦ hd.eq_zero_iff) hd.hasBasis_uniformity
  inferInstance

private lemma tendsto_zero_iff_forall_eventually_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Tendsto f atTop (nhds 0) ↔ ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)] at hn; exact hn.le
  · filter_upwards [h (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]; linarith

/-- Topological convergence $u_n \to x$ holds iff $d(u_n, x) \to 0$ and $d(x, u_n) \to 0$. -/
theorem IsGeneralizedMetric.tendsto_nhds_iff (hd : IsGeneralizedMetric d) {u : ℕ → X} {x : X} :
    Tendsto u atTop (nhds x) ↔
      Tendsto (fun n ↦ d (u n) x) atTop (nhds 0) ∧ Tendsto (fun n ↦ d x (u n)) atTop (nhds 0) := by
  rw [(nhds_basis_uniformity hd.hasBasis_uniformity).tendsto_right_iff,
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg (u n) x),
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg x (u n))]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨h₁, h₂⟩ ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with n hn using hn.1
  · filter_upwards [h ε hε] with n hn using hn.2
  · filter_upwards [h₁ ε hε, h₂ ε hε] with n hn₁ hn₂ using ⟨hn₁, hn₂⟩
/-- Left-distance characterization of convergence: $u_n \to x \iff d(u_n, x) \to 0$. -/
theorem IsGeneralizedMetric.tendsto_nhds_iff_left (hd : IsGeneralizedMetric d) {u : ℕ → X}
    {x : X} : Tendsto u atTop (nhds x) ↔ Tendsto (fun n ↦ d (u n) x) atTop (nhds 0) := by
  rw [hd.tendsto_nhds_iff, and_iff_left_iff_imp,
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg (u n) x),
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg x (u n))]
  intro h ε hε; rcases hd.hasSymmetryModulus ε hε with ⟨δ, hδ, hmod⟩
  filter_upwards [h δ hδ] with n hn using hmod hn
/-- Right-distance characterization of convergence: $u_n \to x \iff d(x, u_n) \to 0$. -/
theorem IsGeneralizedMetric.tendsto_nhds_iff_right (hd : IsGeneralizedMetric d) {u : ℕ → X}
    {x : X} : Tendsto u atTop (nhds x) ↔ Tendsto (fun n ↦ d x (u n)) atTop (nhds 0) := by
  rw [hd.tendsto_nhds_iff, and_iff_right_iff_imp,
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg x (u n)),
    tendsto_zero_iff_forall_eventually_le (fun n ↦ hd.nonneg (u n) x)]
  intro h ε hε; rcases hd.hasSymmetryModulus ε hε with ⟨δ, hδ, hmod⟩
  filter_upwards [h δ hδ] with n hn using hmod hn
/-- Forward-pair Cauchy sequence characterization: $(u_n)$ is Cauchy iff
$\forall \varepsilon > 0,\; \exists N,\; \forall m \ge n \ge N,\; d(u_n, u_m) \le \varepsilon$. -/
theorem IsGeneralizedMetric.cauchySeq_iff (hd : IsGeneralizedMetric d) {u : ℕ → X} :
    CauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, d (u n) (u m) ≤ ε := by
  rw [_root_.cauchySeq_iff]; refine ⟨fun h ε hε ↦ ?_, fun h V hV ↦ ?_⟩
  · rcases h (entourage d ε) (hd.hasBasis_uniformity.mem_of_mem hε) with ⟨N, hN⟩
    exact ⟨N, fun n hn m hnm ↦ (hN n hn m (hn.trans hnm)).1⟩
  · rcases hd.hasBasis_uniformity.mem_iff.mp hV with ⟨ε, hε, hsub⟩
    rcases hd.hasSymmetryModulus ε hε with ⟨δ₁, hδ₁, hmod⟩
    rcases h (min ε δ₁) (lt_min hε hδ₁) with ⟨N, hN⟩
    refine ⟨N, fun k hk l hl ↦ hsub ?_⟩
    rcases le_total k l with hkl | hlk
    · exact ⟨(hN k hk l hkl).trans (min_le_left _ _),
        hmod ((hN k hk l hkl).trans (min_le_right _ _))⟩
    · exact ⟨hmod ((hN l hl k hlk).trans (min_le_right _ _)),
        (hN l hl k hlk).trans (min_le_left _ _)⟩

end IsGeneralizedMetricAPI
end ModuliAndEntourages

/-! ### Quantitative Relaxed-Triangle Regime and Benchmarks -/

section RelaxedTriangle
variable {X : Type*}

/-- Quantitative relaxed triangle inequality with constant $M \ge 1$:
$d(x, z) \le M (d(x, y) + d(y, z))$ for all $x, y, z \in X$. -/
@[expose] def IsRelaxedTriangleWith (M : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ M ∧ ∀ x y z : X, d x z ≤ M * (d x y + d y z)
lemma isRelaxedTriangleWith_def (M : ℝ) (d : X → X → ℝ) :
    IsRelaxedTriangleWith M d = (1 ≤ M ∧ ∀ x y z : X, d x z ≤ M * (d x y + d y z)) := rfl
@[grind =] lemma isRelaxedTriangleWith_iff {M : ℝ} {d : X → X → ℝ} :
    IsRelaxedTriangleWith M d ↔ 1 ≤ M ∧ ∀ x y z : X, d x z ≤ M * (d x y + d y z) := Iff.rfl
lemma IsRelaxedTriangleWith.one_le {M : ℝ} {d : X → X → ℝ} (hM : IsRelaxedTriangleWith M d) :
    1 ≤ M := hM.1
lemma IsRelaxedTriangleWith.pos {M : ℝ} {d : X → X → ℝ} (hM : IsRelaxedTriangleWith M d) :
    0 < M := zero_lt_one.trans_le hM.one_le
lemma IsRelaxedTriangleWith.nonneg {M : ℝ} {d : X → X → ℝ} (hM : IsRelaxedTriangleWith M d) :
    0 ≤ M := hM.pos.le
lemma IsRelaxedTriangleWith.triangle {M : ℝ} {d : X → X → ℝ} (hM : IsRelaxedTriangleWith M d)
    (x y z : X) : d x z ≤ M * (d x y + d y z) := hM.2 x y z
/-- Monotonicity of `IsRelaxedTriangleWith` in the constant $M$ for nonnegative $d$. -/
theorem IsRelaxedTriangleWith.mono {M M' : ℝ} {d : X → X → ℝ} (hM : IsRelaxedTriangleWith M d)
    (hnonneg : ∀ x y, 0 ≤ d x y) (hMM' : M ≤ M') : IsRelaxedTriangleWith M' d :=
  ⟨hM.one_le.trans hMM', fun x y z ↦ (hM.triangle x y z).trans
    (mul_le_mul_of_nonneg_right hMM' (add_nonneg (hnonneg x y) (hnonneg y z)))⟩
/-- On any nontrivial space where $d \ge 0$ satisfies $d(x, y) = 0 \iff x = y$, the relaxed
triangle inequality $d(x, z) \le M (d(x, y) + d(y, z))$ forces $1 \le M$ by setting $y = x$. -/
theorem one_le_of_relaxed_triangle [Nontrivial X] {M : ℝ} {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (htri : ∀ x y z : X, d x z ≤ M * (d x y + d y z)) : 1 ≤ M := by
  rcases exists_pair_ne X with ⟨x, z, hxz⟩
  have hpos : 0 < d x z := lt_of_le_of_ne (hnonneg x z) (Ne.symm (mt (hzero x z).mp hxz))
  exact (le_mul_iff_one_le_left hpos).mp (by simpa [(hzero x x).mpr rfl] using htri x x z)
/-- Every distance satisfying `IsRelaxedTriangleWith M d` admits the linear triangle modulus
$\delta(\varepsilon) = \varepsilon / (2M)$. -/
theorem IsRelaxedTriangleWith.hasTriangleModulus {M : ℝ} {d : X → X → ℝ}
    (hM : IsRelaxedTriangleWith M d) : HasTriangleModulus d := by
  intro ε hε
  refine ⟨ε / (2 * M), div_pos hε (mul_pos two_pos hM.pos), fun {x y z} hxy hyz ↦ ?_⟩
  have hMne : M ≠ 0 := hM.pos.ne'
  calc
    d x z ≤ M * (d x y + d y z) := hM.triangle x y z
    _ ≤ M * (ε / (2 * M) + ε / (2 * M)) :=
      mul_le_mul_of_nonneg_left (add_le_add hxy hyz) hM.nonneg
    _ = ε := by field_simp [hMne]; ring

/-- Every ordinary metric space $(X, \mathrm{dist})$ satisfies `IsRelaxedTriangleWith 1 dist`. -/
theorem isRelaxedTriangleWith_one_dist [MetricSpace X] :
    IsRelaxedTriangleWith 1 (dist : X → X → ℝ) :=
  ⟨le_rfl, fun x y z ↦ by simpa using dist_triangle x y z⟩
/-- Every ordinary metric space $(X, \mathrm{dist})$ is a generalized metric space. -/
theorem isGeneralizedMetric_dist [MetricSpace X] : IsGeneralizedMetric (dist : X → X → ℝ) := by
  refine ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, HasSymmetryModulus.of_symm dist_comm,
    isRelaxedTriangleWith_one_dist.hasTriangleModulus, ?_⟩
  have hent : entourage (dist : X → X → ℝ) = fun ε : ℝ ↦ {p : X × X | dist p.1 p.2 ≤ ε} := by
    ext ε ⟨x, y⟩; simp [dist_comm]
  rw [hent]; exact Metric.uniformity_basis_dist_le
/-- Equivalence between `BMetric.IsBMetric M d` and symmetric nonnegative distances obeying
$d(x, y) = 0 \iff x = y$ together with `IsRelaxedTriangleWith M d`. -/
theorem isBMetric_iff_symm_and_relaxedTriangle {M : ℝ} {d : X → X → ℝ} :
    BMetric.IsBMetric M d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ IsRelaxedTriangleWith M d := by
  rw [BMetric.isBMetric_iff, isRelaxedTriangleWith_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h3, h4, h1, fun x y z ↦ h5 x z y⟩,
    fun ⟨h2, h3, h4, h1, h5⟩ ↦ ⟨h1, h2, h3, h4, fun x y z ↦ h5 x z y⟩⟩
/-- `BMetric.sqDist` on $\mathbb{R}$ satisfies `IsRelaxedTriangleWith 2 BMetric.sqDist`. -/
theorem isRelaxedTriangleWith_two_sqDist : IsRelaxedTriangleWith 2 BMetric.sqDist :=
  (isBMetric_iff_symm_and_relaxedTriangle.mp BMetric.isBMetric_two_sqDist).2.2.2
/-- `BMetric.sqDist` on $\mathbb{R}$ is a generalized metric for the Euclidean uniformity. -/
theorem isGeneralizedMetric_sqDist : IsGeneralizedMetric BMetric.sqDist := by
  have hb := BMetric.isBMetric_two_sqDist
  refine ⟨hb.nonneg, fun _ _ ↦ hb.eq_zero_iff, HasSymmetryModulus.of_symm hb.symm,
    isRelaxedTriangleWith_two_sqDist.hasTriangleModulus, ?_⟩
  refine Metric.uniformity_basis_dist_le.to_hasBasis
    (fun r hr ↦ ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩) (fun ε hε ↦ ⟨min 1 ε, lt_min zero_lt_one hε, ?_⟩)
  · rintro ⟨x, y⟩ ⟨hxy, _⟩; rw [BMetric.sqDist_apply] at hxy; rw [mem_ofPred_eq, Real.dist_eq]
    have habs_sq : |x - y| ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using hxy
    by_contra hlt; push Not at hlt; nlinarith [abs_nonneg (x - y), hr]
  · rintro ⟨x, y⟩ (hxy : dist x y ≤ min 1 ε); rw [Real.dist_eq] at hxy
    have hsq : (x - y) ^ 2 ≤ ε := by
      have habs2 : |x - y| ^ 2 ≤ (min 1 ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxy 2
      rw [sq_abs] at habs2
      nlinarith [(lt_min zero_lt_one hε).le, min_le_left 1 ε, min_le_right 1 ε]
    have hsym : (y - x) ^ 2 = (x - y) ^ 2 := by ring
    exact ⟨by simpa [BMetric.sqDist_apply] using hsq,
      by simpa [BMetric.sqDist_apply, hsym] using hsq⟩

/-- Asymmetric squared Funk–Minkowski distance $d(x, y) = (\max(x - y, 2(y - x)))^2$ on
$\mathbb{R}$. -/
@[expose] def asymSqDist (x y : ℝ) : ℝ := (max (x - y) (2 * (y - x))) ^ 2
lemma asymSqDist_def (x y : ℝ) : asymSqDist x y = (max (x - y) (2 * (y - x))) ^ 2 := rfl
@[simp, grind =] lemma asymSqDist_apply (x y : ℝ) :
    asymSqDist x y = (max (x - y) (2 * (y - x))) ^ 2 := rfl
private lemma sqDist_le_asymSqDist_and_le_four (x y : ℝ) :
    BMetric.sqDist x y ≤ asymSqDist x y ∧ asymSqDist x y ≤ 4 * BMetric.sqDist x y := by
  rw [BMetric.sqDist_apply, asymSqDist_apply]; rcases le_total y x with hyx | hxy
  · rw [max_eq_left (by linarith)]; exact ⟨le_rfl, by nlinarith [sq_nonneg (x - y)]⟩
  · rw [max_eq_right (by linarith)]; exact ⟨by nlinarith [sq_nonneg (x - y)], by linarith⟩
/-- `GeneralizedMetric.asymSqDist` satisfies `IsRelaxedTriangleWith 2`. -/
theorem isRelaxedTriangleWith_two_asymSqDist : IsRelaxedTriangleWith 2 asymSqDist := by
  refine ⟨by norm_num, fun x y z ↦ ?_⟩; simp only [asymSqDist_apply]
  have hf0 : ∀ a b : ℝ, 0 ≤ max (a - b) (2 * (b - a)) := fun a b ↦ by
    rcases le_total b a with h | h
    · exact le_trans (by linarith) (le_max_left (a - b) (2 * (b - a)))
    · exact le_trans (by linarith) (le_max_right (a - b) (2 * (b - a)))
  have htri : max (x - z) (2 * (z - x)) ≤
      max (x - y) (2 * (y - x)) + max (y - z) (2 * (z - y)) :=
    max_le (by linarith [le_max_left (x - y) (2 * (y - x)), le_max_left (y - z) (2 * (z - y))])
      (by linarith [le_max_right (x - y) (2 * (y - x)), le_max_right (y - z) (2 * (z - y))])
  nlinarith [hf0 x y, hf0 y z, hf0 x z,
    sq_nonneg (max (x - y) (2 * (y - x)) - max (y - z) (2 * (z - y)))]
/-- `GeneralizedMetric.asymSqDist` is a generalized metric on $\mathbb{R}$ for the Euclidean
uniformity. -/
theorem isGeneralizedMetric_asymSqDist : IsGeneralizedMetric asymSqDist := by
  have hsq := isGeneralizedMetric_sqDist
  refine ⟨fun _ _ ↦ sq_nonneg _, fun x y ↦ ?_, ?_,
    isRelaxedTriangleWith_two_asymSqDist.hasTriangleModulus, ?_⟩
  · refine ⟨fun h0 ↦ hsq.eq_zero_iff.mp (le_antisymm
      ((sqDist_le_asymSqDist_and_le_four x y).1.trans_eq h0) (hsq.nonneg x y)),
      fun hxy ↦ by simp [hxy]⟩
  · refine fun ε hε ↦ ⟨ε / 4, by positivity, fun {x y} hxy ↦ ?_⟩
    have hsym : BMetric.sqDist y x = BMetric.sqDist x y := by simp only [BMetric.sqDist_apply]; ring
    linarith [(sqDist_le_asymSqDist_and_le_four x y).1, (sqDist_le_asymSqDist_and_le_four y x).2]
  · refine hsq.hasBasis_uniformity.to_hasBasis
      (fun ε hε ↦ ⟨ε, hε, fun ⟨x, y⟩ ⟨h₁, h₂⟩ ↦
        ⟨(sqDist_le_asymSqDist_and_le_four x y).1.trans h₁,
          (sqDist_le_asymSqDist_and_le_four y x).1.trans h₂⟩⟩)
      (fun ε hε ↦ ⟨ε / 4, by positivity, fun ⟨x, y⟩ ⟨h₁, h₂⟩ ↦
        ⟨(sqDist_le_asymSqDist_and_le_four x y).2.trans (by linarith [h₁]),
          (sqDist_le_asymSqDist_and_le_four y x).2.trans (by linarith [h₂])⟩⟩)
/-- `GeneralizedMetric.asymSqDist` is genuinely asymmetric on $\mathbb{R}$. -/
theorem exists_asymSqDist_ne_symm : ∃ x y : ℝ, asymSqDist x y ≠ asymSqDist y x :=
  ⟨1, 0, by norm_num [asymSqDist_apply]⟩

end RelaxedTriangle

/-! ### Weighted Reflexive Digraphs, Level Cuts, Chains, and Diameter $N(\alpha)$ -/

/-- A *weighted directed graph* $(G, w)$ on $X$: a reflexive digraph `toDigraph` together with an
edge-grade function `grade : X → X → ℝ` taking values in $(0, 1]$ on arcs and $0$ off `Adj`. -/
@[ext]
structure WeightedDigraph (X : Type*) extends Digraph X where
  /-- Every vertex carries a self-loop $(x, x)$. -/
  isReflexive' : toDigraph.IsReflexive
  /-- Edge-grade assignment $w : X \times X \to \mathbb{R}$, normalized to $0$ on non-edges. -/
  grade : X → X → ℝ
  /-- Every directed edge $(x, y) \in E(G)$ has grade $w(x, y) \in (0, 1]$. -/
  grade_mem_Ioc' : ∀ ⦃x y : X⦄, toDigraph.Adj x y → grade x y ∈ Set.Ioc 0 1
  /-- Pairs $(x, y) \notin E(G)$ carry normalized grade $0$. -/
  grade_eq_zero_of_not_adj' : ∀ ⦃x y : X⦄, ¬ toDigraph.Adj x y → grade x y = 0

namespace WeightedDigraph
section Basic
variable {X : Type*}

/-- Construct a `WeightedDigraph X` from a reflexive digraph $G$ and $w : X \times X \to \mathbb{R}$
mapping edges of $G$ into $(0, 1]$, normalizing non-edges to $0$. -/
@[expose] noncomputable def ofGrade (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) : WeightedDigraph X where
  toDigraph := G
  isReflexive' := hG
  grade x y := by classical exact if G.Adj x y then w x y else 0
  grade_mem_Ioc' {_ _} h := by classical simp [h, hw h]
  grade_eq_zero_of_not_adj' {_ _} h := by classical simp [h]

lemma ofGrade_def (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) :
    (ofGrade G hG w hw).toDigraph = G ∧
      ∀ x y, (ofGrade G hG w hw).grade x y =
        by classical exact if G.Adj x y then w x y else 0 := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem ofGrade_toDigraph (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) :
    (ofGrade G hG w hw).toDigraph = G := rfl
@[simp, grind =] theorem ofGrade_adj (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) (x y : X) :
    (ofGrade G hG w hw).Adj x y ↔ G.Adj x y := Iff.rfl
@[simp] theorem ofGrade_grade_of_adj (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) {x y : X} (h : G.Adj x y) :
    (ofGrade G hG w hw).grade x y = w x y := by classical simp [ofGrade, h]
@[simp] theorem ofGrade_grade_of_not_adj (G : Digraph X) (hG : G.IsReflexive) (w : X → X → ℝ)
    (hw : ∀ ⦃x y : X⦄, G.Adj x y → w x y ∈ Set.Ioc 0 1) {x y : X} (h : ¬ G.Adj x y) :
    (ofGrade G hG w hw).grade x y = 0 := by classical simp [ofGrade, h]

/-- The complete weighted digraph on $X$, with `Adj := ⊤` and `grade := 1`. -/
@[expose] def complete (X : Type*) : WeightedDigraph X where
  toDigraph := ⊤
  isReflexive' := Digraph.isReflexive_top
  grade _ _ := 1
  grade_mem_Ioc' _ _ _ := ⟨zero_lt_one, le_rfl⟩
  grade_eq_zero_of_not_adj' _ _ h := (h trivial).elim

lemma complete_def (X : Type*) :
    (complete X).toDigraph = ⊤ ∧ ∀ x y : X, (complete X).grade x y = 1 := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem complete_toDigraph : (complete X).toDigraph = ⊤ := rfl
/-- Every ordered pair of vertices is adjacent in the complete weighted digraph. -/
theorem complete_adj (x y : X) : (complete X).Adj x y := trivial
@[simp, grind =] theorem complete_grade (x y : X) : (complete X).grade x y = 1 := rfl
theorem isReflexive (G : WeightedDigraph X) : G.toDigraph.IsReflexive := G.isReflexive'
@[simp, grind .] theorem adj_self (G : WeightedDigraph X) (x : X) : G.Adj x x := G.isReflexive x
theorem grade_mem_Ioc (G : WeightedDigraph X) {x y : X} (h : G.Adj x y) :
    G.grade x y ∈ Set.Ioc 0 1 := G.grade_mem_Ioc' h
theorem grade_eq_zero_of_not_adj (G : WeightedDigraph X) {x y : X} (h : ¬ G.Adj x y) :
    G.grade x y = 0 := G.grade_eq_zero_of_not_adj' h
theorem grade_pos_of_adj (G : WeightedDigraph X) {x y : X} (h : G.Adj x y) : 0 < G.grade x y :=
  (G.grade_mem_Ioc h).1
theorem grade_le_one (G : WeightedDigraph X) (x y : X) : G.grade x y ≤ 1 := by
  by_cases h : G.Adj x y; · exact (G.grade_mem_Ioc h).2
  · simp [G.grade_eq_zero_of_not_adj h]
theorem grade_nonneg (G : WeightedDigraph X) (x y : X) : 0 ≤ G.grade x y := by
  by_cases h : G.Adj x y; · exact (G.grade_pos_of_adj h).le
  · simp [G.grade_eq_zero_of_not_adj h]
theorem grade_pos_iff_adj (G : WeightedDigraph X) {x y : X} : 0 < G.grade x y ↔ G.Adj x y :=
  ⟨fun hpos ↦ by_contra fun hn ↦ by linarith [G.grade_eq_zero_of_not_adj hn], G.grade_pos_of_adj⟩
theorem adj_iff_grade_mem_Ioc (G : WeightedDigraph X) {x y : X} :
    G.Adj x y ↔ G.grade x y ∈ Set.Ioc 0 1 :=
  ⟨G.grade_mem_Ioc, fun h ↦ G.grade_pos_iff_adj.mp h.1⟩
/-- Canonical equivalence between `WeightedDigraph X` and pairs `(G, w)` with `G` reflexive and
`w : G.1.arcSet → (0, 1]`. -/
@[expose] noncomputable def equivArcSetGrade (X : Type*) :
    WeightedDigraph X ≃ Σ G : {D : Digraph X // D.IsReflexive}, G.1.arcSet → Set.Ioc (0 : ℝ) 1 where
  toFun G := ⟨⟨G.toDigraph, G.isReflexive⟩,
    fun e ↦ ⟨G.grade e.1.1 e.1.2, G.grade_mem_Ioc (Digraph.mem_arcSet_iff.mp e.2)⟩⟩
  invFun p :=
    { toDigraph := p.1.1
      isReflexive' := p.1.2
      grade := fun x y ↦ by
        classical
        exact if h : p.1.1.Adj x y then (p.2 ⟨(x, y), Digraph.mem_arcSet_iff.mpr h⟩).1 else 0
      grade_mem_Ioc' := fun {_ _} h ↦ by classical simp [h, (p.2 _).2]
      grade_eq_zero_of_not_adj' := fun {_ _} h ↦ by classical simp [h] }
  left_inv G := by
    ext x y; · rfl
    · classical by_cases h : G.Adj x y <;> simp [h, G.grade_eq_zero_of_not_adj]
  right_inv := by
    rintro ⟨⟨D, hD⟩, w⟩; refine Sigma.ext rfl (heq_of_eq (funext fun e ↦ Subtype.ext ?_))
    have hadj : D.Adj e.1.1 e.1.2 := Digraph.mem_arcSet_iff.mp e.2
    have heq : (⟨(e.1.1, e.1.2), Digraph.mem_arcSet_iff.mpr hadj⟩ : D.arcSet) = e :=
      Subtype.ext (Prod.eta e.1)
    classical simp [hadj, heq]
@[simp] theorem equivArcSetGrade_apply_fst (G : WeightedDigraph X) :
    ((equivArcSetGrade X G).1 : Digraph X) = G.toDigraph := rfl
@[simp] theorem equivArcSetGrade_apply_snd_coe (G : WeightedDigraph X) (e : G.toDigraph.arcSet) :
    ((equivArcSetGrade X G).2 e : ℝ) = G.grade e.1.1 e.1.2 := rfl
@[simp] theorem equivArcSetGrade_symm_toDigraph
    (p : Σ G : {D : Digraph X // D.IsReflexive}, G.1.arcSet → Set.Ioc (0 : ℝ) 1) :
    ((equivArcSetGrade X).symm p).toDigraph = p.1.1 := rfl
@[simp] theorem equivArcSetGrade_symm_grade_of_adj
    (p : Σ G : {D : Digraph X // D.IsReflexive}, G.1.arcSet → Set.Ioc (0 : ℝ) 1)
    {x y : X} (h : p.1.1.Adj x y) :
    ((equivArcSetGrade X).symm p).grade x y = (p.2 ⟨(x, y), Digraph.mem_arcSet_iff.mpr h⟩).1 := by
  classical simp [equivArcSetGrade, h]
@[simp] theorem equivArcSetGrade_symm_grade_of_not_adj
    (p : Σ G : {D : Digraph X // D.IsReflexive}, G.1.arcSet → Set.Ioc (0 : ℝ) 1)
    {x y : X} (h : ¬ p.1.1.Adj x y) :
    ((equivArcSetGrade X).symm p).grade x y = 0 := by classical simp [equivArcSetGrade, h]

/-! ### Level Cuts, Symmetrized Level Cuts, Chains, and Diameter $N(\alpha)$ -/

/-- The $\alpha$-*level cut* $G_\alpha$ of $(G, w)$, retaining edges $(x, y) \in E(G)$ with
$w(x, y) \ge \alpha$. -/
@[expose] def levelCut (G : WeightedDigraph X) (α : ℝ) : Digraph X where
  Adj x y := G.Adj x y ∧ α ≤ G.grade x y
lemma levelCut_def (G : WeightedDigraph X) (α : ℝ) :
    G.levelCut α = ⟨fun x y ↦ G.Adj x y ∧ α ≤ G.grade x y⟩ := rfl
@[simp, grind =] theorem levelCut_adj (G : WeightedDigraph X) (α : ℝ) (x y : X) :
    (G.levelCut α).Adj x y ↔ G.Adj x y ∧ α ≤ G.grade x y := Iff.rfl
theorem levelCut_le (G : WeightedDigraph X) (α : ℝ) : G.levelCut α ≤ G.toDigraph :=
  fun x y h ↦ ((G.levelCut_adj α x y).mp h).1
/-- For $\alpha > 0$, adjacency in $G_\alpha$ is equivalent to $\alpha \le w(x, y)$. -/
theorem levelCut_adj_iff_le_grade (G : WeightedDigraph X) {α : ℝ} (hα : 0 < α) {x y : X} :
    (G.levelCut α).Adj x y ↔ α ≤ G.grade x y :=
  ⟨fun h ↦ h.2, fun hle ↦ ⟨G.grade_pos_iff_adj.mp (hα.trans_le hle), hle⟩⟩
/-- Antitonicity of level cuts: $\beta \le \alpha$ implies $G_\alpha \le G_\beta$. -/
theorem levelCut_anti (G : WeightedDigraph X) {α β : ℝ} (hβα : β ≤ α) :
    G.levelCut α ≤ G.levelCut β := fun _ _ h ↦ ⟨h.1, hβα.trans h.2⟩
@[simp] theorem complete_levelCut_of_le_one {α : ℝ} (hα : α ≤ 1) :
    (complete X).levelCut α = ⊤ := by ext x y; simp [hα]
/-- Symmetrized $\alpha$-level cut
$\widetilde{G}_\alpha = G_\alpha \sqcup G_\alpha^{\mathrm{rev}}$. -/
@[expose] def symmLevelCut (G : WeightedDigraph X) (α : ℝ) : Digraph X :=
  G.levelCut α ⊔ (G.levelCut α).reverse
lemma symmLevelCut_def (G : WeightedDigraph X) (α : ℝ) :
    G.symmLevelCut α = G.levelCut α ⊔ (G.levelCut α).reverse := rfl
@[simp, grind =] theorem symmLevelCut_adj (G : WeightedDigraph X) (α : ℝ) (x y : X) :
    (G.symmLevelCut α).Adj x y ↔ (G.levelCut α).Adj x y ∨ (G.levelCut α).Adj y x := Iff.rfl
theorem symmLevelCut_symm (G : WeightedDigraph X) (α : ℝ) : (G.symmLevelCut α).IsSymmetric :=
  fun x y h ↦ (G.symmLevelCut_adj α y x).mpr ((G.symmLevelCut_adj α x y).mp h).symm
theorem symmLevelCut_anti (G : WeightedDigraph X) {α β : ℝ} (hβα : β ≤ α) :
    G.symmLevelCut α ≤ G.symmLevelCut β :=
  sup_le_sup (G.levelCut_anti hβα) (Digraph.reverse_mono (G.levelCut_anti hβα))
/-- Predicate asserting that $\xi_0, \dots, \xi_q$ is a $\widetilde{G}_\alpha$-chain in $K$ from
$x$ to $y$. -/
@[expose] def IsSymmChainIn (G : WeightedDigraph X) (K : Set X) (α : ℝ) (x y : X)
    (q : ℕ) (ξ : ℕ → X) : Prop :=
  ξ 0 = x ∧ ξ q = y ∧ (∀ i ≤ q, ξ i ∈ K) ∧ ∀ i < q, (G.symmLevelCut α).Adj (ξ i) (ξ (i + 1))
lemma isSymmChainIn_def (G : WeightedDigraph X) (K : Set X) (α : ℝ) (x y : X) (q : ℕ) (ξ : ℕ → X) :
    G.IsSymmChainIn K α x y q ξ = (ξ 0 = x ∧ ξ q = y ∧ (∀ i ≤ q, ξ i ∈ K) ∧
      ∀ i < q, (G.symmLevelCut α).Adj (ξ i) (ξ (i + 1))) := rfl
@[grind =] lemma isSymmChainIn_iff {G : WeightedDigraph X} {K : Set X} {α : ℝ} {x y : X}
    {q : ℕ} {ξ : ℕ → X} : G.IsSymmChainIn K α x y q ξ ↔
      ξ 0 = x ∧ ξ q = y ∧ (∀ i ≤ q, ξ i ∈ K) ∧
        ∀ i < q, (G.symmLevelCut α).Adj (ξ i) (ξ (i + 1)) := Iff.rfl
/-- Extended diameter $N(\alpha) \in \mathbb{N} \cup \{\infty\}$ of $\widetilde{G}_\alpha$ induced
on $K \subseteq X$. -/
@[expose] noncomputable def levelCutDiam (G : WeightedDigraph X) (K : Set X) (α : ℝ) : ℕ∞ :=
  ((G.symmLevelCut α).induce K).ediam
lemma levelCutDiam_def (G : WeightedDigraph X) (K : Set X) (α : ℝ) :
    G.levelCutDiam K α = ((G.symmLevelCut α).induce K).ediam := rfl
/-- Monotonicity of $N(\alpha)$: $\beta \le \alpha$ implies $N(\beta) \le N(\alpha)$. -/
theorem levelCutDiam_mono (G : WeightedDigraph X) (K : Set X) {α β : ℝ} (hβα : β ≤ α) :
    G.levelCutDiam K β ≤ G.levelCutDiam K α :=
  Digraph.ediam_anti fun _ _ huv ↦
    Digraph.induce_adj.mpr (G.symmLevelCut_anti hβα (Digraph.induce_adj.mp huv))
private lemma exists_arrowWalk_induce_iff_exists_isSymmChainIn (G : WeightedDigraph X)
    (K : Set X) (α : ℝ) (u v : K) (q : ℕ) :
    (∃ p : TauCeti.ArrowWalk (((G.symmLevelCut α).induce K).AdjHom) u v, p.length = q) ↔
      ∃ ξ : ℕ → X, G.IsSymmChainIn K α u.1 v.1 q ξ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩; induction p with
    | nil => exact ⟨fun _ ↦ u.1, rfl, rfl, fun _ _ ↦ u.2, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | @cons w z p' e ih =>
      rcases ih with ⟨ξ', hξ0, hξq, hξK, hξadj⟩; set q' : ℕ := TauCeti.ArrowWalk.length p'
      refine ⟨fun i ↦ if i ≤ q' then ξ' i else z.1, by simp [hξ0], ?_, ?_, ?_⟩
      · change (if q' + 1 ≤ q' then ξ' (q' + 1) else z.1) = z.1; simp [Nat.not_succ_le_self q']
      · intro i (hi : i ≤ q' + 1); by_cases hip : i ≤ q'; · simp [hip, hξK i hip]
        · simp [le_antisymm hi (Nat.succ_le_of_lt (not_le.mp hip)), Nat.not_succ_le_self q', z.2]
      · intro i (hi : i < q' + 1); by_cases hip : i < q'
        · simpa [hip.le, Nat.succ_le_of_lt hip] using hξadj i hip
        · have hi_eq : i = q' := le_antisymm (Nat.le_of_lt_succ hi) (not_lt.mp hip)
          subst hi_eq; simpa [Nat.not_succ_le_self q', hξq] using Digraph.induce_adj.mp e.down
  · induction q generalizing v with
    | zero =>
      rintro ⟨ξ, hξ0, hξv, _, _⟩; have huv : u = v := Subtype.ext (hξ0.symm.trans hξv); subst huv
      exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
    | succ q' ih =>
      rintro ⟨ξ, hξ0, hξv, hξK, hξadj⟩; let w : K := ⟨ξ q', hξK q' (Nat.le_succ q')⟩
      rcases ih w ⟨ξ, hξ0, rfl, fun i hi ↦ hξK i (hi.trans (Nat.le_succ q')),
        fun i hi ↦ hξadj i (Nat.lt_succ_of_lt hi)⟩ with ⟨p', hp'⟩
      exact ⟨p'.cons ⟨Digraph.induce_adj.mpr (hξv ▸ hξadj q' (Nat.lt_succ_self q'))⟩,
        congrArg Nat.succ hp'⟩
private lemma edist_induce_symmLevelCut_eq_sInf_chain (G : WeightedDigraph X) (K : Set X)
    (α : ℝ) (u v : K) : ((G.symmLevelCut α).induce K).edist u v =
      sInf {(q : ℕ∞) | ∃ q₀ : ℕ, (q₀ : ℕ∞) = q ∧ ∃ ξ, G.IsSymmChainIn K α u.1 v.1 q₀ ξ} := by
  rw [Digraph.edist_def]; refine le_antisymm (le_sInf ?_) (le_iInf fun p ↦ sInf_le ?_)
  · rintro _ ⟨q₀, rfl, ξ, hξ⟩
    rcases (G.exists_arrowWalk_induce_iff_exists_isSymmChainIn K α u v q₀).mpr ⟨ξ, hξ⟩ with ⟨p, hp⟩
    exact (iInf_le _ p).trans_eq (congrArg Nat.cast hp)
  · rcases (G.exists_arrowWalk_induce_iff_exists_isSymmChainIn K α u v p.length).mp ⟨p, rfl⟩ with
      ⟨ξ, hξ⟩
    exact ⟨p.length, rfl, ξ, hξ⟩
/-- Characterization of $N(\alpha)$ as the supremum over $x, y \in K$ of the shortest
$\widetilde{G}_\alpha$-chain length in $K$ joining $x$ to $y$. -/
theorem levelCutDiam_eq_biSup_sInf_chain (G : WeightedDigraph X) (K : Set X) (α : ℝ) :
    G.levelCutDiam K α = ⨆ x ∈ K, ⨆ y ∈ K,
      sInf {(q : ℕ∞) | ∃ q₀ : ℕ, (q₀ : ℕ∞) = q ∧ ∃ ξ, G.IsSymmChainIn K α x y q₀ ξ} := by
  rw [levelCutDiam_def, Digraph.ediam_def]; simp_rw [Digraph.eccent_def]
  refine le_antisymm (iSup_le fun u ↦ iSup_le fun v ↦ ?_)
    (iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_)
  · rw [G.edist_induce_symmLevelCut_eq_sInf_chain K α u v]
    exact le_iSup₂_of_le u.1 u.2 (le_iSup₂_of_le v.1 v.2 le_rfl)
  · rw [← G.edist_induce_symmLevelCut_eq_sInf_chain K α ⟨x, hx⟩ ⟨y, hy⟩]
    exact le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl)

/-- Set $A = \{\alpha \in (0, 1] \mid N(\alpha) < \infty\}$ of thresholds at which
$\widetilde{G}_\alpha$ has finite diameter on $K$. -/
@[expose] def connectedThresholds (G : WeightedDigraph X) (K : Set X) : Set ℝ :=
  {α ∈ Set.Ioc 0 1 | G.levelCutDiam K α < ⊤}
lemma connectedThresholds_def (G : WeightedDigraph X) (K : Set X) :
    G.connectedThresholds K = {α ∈ Set.Ioc 0 1 | G.levelCutDiam K α < ⊤} := rfl
@[simp, grind =] theorem mem_connectedThresholds_iff (G : WeightedDigraph X) (K : Set X) (α : ℝ) :
    α ∈ G.connectedThresholds K ↔ α ∈ Set.Ioc 0 1 ∧ G.levelCutDiam K α < ⊤ := Iff.rfl
theorem mem_connectedThresholds_of_le (G : WeightedDigraph X) (K : Set X) {α β : ℝ}
    (hα : α ∈ G.connectedThresholds K) (hβ : β ∈ Set.Ioc 0 1) (hβα : β ≤ α) :
    β ∈ G.connectedThresholds K := ⟨hβ, (G.levelCutDiam_mono K hβα).trans_lt hα.2⟩
theorem complete_levelCutDiam_le_one (K : Set X) {α : ℝ} (hα : α ≤ 1) :
    (complete X).levelCutDiam K α ≤ 1 := by
  rw [levelCutDiam_def, Digraph.ediam_le_iff]
  exact fun _ _ ↦ Digraph.edist_le_of_adj (Digraph.induce_adj.mpr (.inl ⟨trivial, hα⟩))
/-- On `WeightedDigraph.complete X`, all thresholds in $(0, 1]$ lie in `connectedThresholds`. -/
@[simp] theorem complete_connectedThresholds (K : Set X) :
    (complete X).connectedThresholds K = Set.Ioc 0 1 := by
  ext α; simp only [mem_connectedThresholds_iff, and_iff_left_iff_imp]
  exact fun hα ↦ (complete_levelCutDiam_le_one K hα.2).trans_lt (WithTop.coe_lt_top 1)

end Basic
end WeightedDigraph

/-! ### Closed-Bounded Subsets $CB(K)$, One-Sided Excess $H(A, B)$, and Approximate Selection -/

section ClosedBoundedAndExcess

section ClosedBoundedDefs
variable {X : Type*} [TopologicalSpace X]

/-- Membership in $CB(K)$: $A \subseteq K$ is nonempty, closed in $X$, and $d$-bounded. -/
@[expose] def IsClosedBoundedSub (d : X → X → ℝ) (K A : Set X) : Prop :=
  A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧ BMetric.IsBoundedSet d A
lemma isClosedBoundedSub_def (d : X → X → ℝ) (K A : Set X) :
    IsClosedBoundedSub d K A = (A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧ BMetric.IsBoundedSet d A) := rfl
@[grind =] lemma isClosedBoundedSub_iff {d : X → X → ℝ} {K A : Set X} :
    IsClosedBoundedSub d K A ↔ A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧ BMetric.IsBoundedSet d A := Iff.rfl
lemma IsClosedBoundedSub.subset {d : X → X → ℝ} {K A : Set X} (hA : IsClosedBoundedSub d K A) :
    A ⊆ K := hA.1
lemma IsClosedBoundedSub.nonempty {d : X → X → ℝ} {K A : Set X} (hA : IsClosedBoundedSub d K A) :
    A.Nonempty := hA.2.1
lemma IsClosedBoundedSub.isClosed {d : X → X → ℝ} {K A : Set X} (hA : IsClosedBoundedSub d K A) :
    IsClosed A := hA.2.2.1
lemma IsClosedBoundedSub.isBoundedSet {d : X → X → ℝ} {K A : Set X}
    (hA : IsClosedBoundedSub d K A) : BMetric.IsBoundedSet d A := hA.2.2.2
/-- Every singleton $\{x\} \subseteq K$ in a `T1Space` with $d(x, x) = 0$ belongs to $CB(K)$. -/
theorem isClosedBoundedSub_singleton [T1Space X] {d : X → X → ℝ} (hself : ∀ x, d x x = 0)
    {K : Set X} {x : X} (hx : x ∈ K) : IsClosedBoundedSub d K ({x} : Set X) := by
  refine ⟨singleton_subset_iff.mpr hx, singleton_nonempty x, isClosed_singleton, ?_⟩
  rw [BMetric.isBoundedSet_iff]
  exact ⟨0, le_rfl, fun a ha b hb ↦ by
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, hself x]⟩
/-- Every nonempty $d$-bounded compact subset $A \subseteq K$ of a `T2Space` belongs to $CB(K)$. -/
theorem isClosedBoundedSub_of_isCompact [T2Space X] {d : X → X → ℝ} {K A : Set X}
    (hA : IsCompact A) (hAK : A ⊆ K) (hAne : A.Nonempty) (hbdd : BMetric.IsBoundedSet d A) :
    IsClosedBoundedSub d K A := ⟨hAK, hAne, hA.isClosed, hbdd⟩

/-- Bundled hyperspace $CB(K)$ of nonempty closed $d$-bounded subsets of $K \subseteq X$. -/
@[ext] structure ClosedBoundedSub (d : X → X → ℝ) (K : Set X) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is a nonempty, closed, $d$-bounded subset of $K$. -/
  isClosedBoundedSub' : IsClosedBoundedSub d K carrier

namespace ClosedBoundedSub
/-- `ClosedBoundedSub d K` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (d : X → X → ℝ) (K : Set X) : SetLike (ClosedBoundedSub d K) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr
@[simp, norm_cast] lemma coe_mk {d : X → X → ℝ} {K : Set X} (A : Set X)
    (hA : IsClosedBoundedSub d K A) : ((mk A hA : ClosedBoundedSub d K) : Set X) = A := rfl
lemma isClosedBoundedSub {d : X → X → ℝ} {K : Set X} (A : ClosedBoundedSub d K) :
    IsClosedBoundedSub d K (A : Set X) := A.isClosedBoundedSub'
lemma subset {d : X → X → ℝ} {K : Set X} (A : ClosedBoundedSub d K) : (A : Set X) ⊆ K :=
  A.isClosedBoundedSub'.subset
lemma nonempty {d : X → X → ℝ} {K : Set X} (A : ClosedBoundedSub d K) : (A : Set X).Nonempty :=
  A.isClosedBoundedSub'.nonempty
lemma isClosed {d : X → X → ℝ} {K : Set X} (A : ClosedBoundedSub d K) : IsClosed (A : Set X) :=
  A.isClosedBoundedSub'.isClosed
lemma isBoundedSet {d : X → X → ℝ} {K : Set X} (A : ClosedBoundedSub d K) :
    BMetric.IsBoundedSet d (A : Set X) := A.isClosedBoundedSub'.isBoundedSet
end ClosedBoundedSub

/-- Predicate asserting that $F : X \to \mathcal{P}(X)$ maps every $x \in K$ into $CB(K)$. -/
@[expose] def IsClosedBoundedMapOn (d : X → X → ℝ) (K : Set X) (F : X → Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ K → IsClosedBoundedSub d K (F x)
lemma isClosedBoundedMapOn_def (d : X → X → ℝ) (K : Set X) (F : X → Set X) :
    IsClosedBoundedMapOn d K F = (∀ ⦃x : X⦄, x ∈ K → IsClosedBoundedSub d K (F x)) := rfl
@[grind =] lemma isClosedBoundedMapOn_iff {d : X → X → ℝ} {K : Set X} {F : X → Set X} :
    IsClosedBoundedMapOn d K F ↔ ∀ ⦃x : X⦄, x ∈ K → IsClosedBoundedSub d K (F x) := Iff.rfl
lemma IsClosedBoundedMapOn.isClosedBoundedSub {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) {x : X} (hx : x ∈ K) : IsClosedBoundedSub d K (F x) := hF hx
lemma IsClosedBoundedMapOn.subset {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) {x : X} (hx : x ∈ K) : F x ⊆ K := (hF hx).subset
lemma IsClosedBoundedMapOn.nonempty {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) {x : X} (hx : x ∈ K) : (F x).Nonempty := (hF hx).nonempty
lemma IsClosedBoundedMapOn.isClosed {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) {x : X} (hx : x ∈ K) : IsClosed (F x) := (hF hx).isClosed
lemma IsClosedBoundedMapOn.isBoundedSet {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) {x : X} (hx : x ∈ K) : BMetric.IsBoundedSet d (F x) :=
  (hF hx).isBoundedSet
end ClosedBoundedDefs

section CompactBoundedness
variable {X : Type*} [UniformSpace X]
/-- Every singleton $\{x\} \subseteq K$ in a generalized metric space belongs to $CB(K)$. -/
theorem IsGeneralizedMetric.isClosedBoundedSub_singleton {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) {K : Set X} {x : X} (hx : x ∈ K) :
    IsClosedBoundedSub d K ({x} : Set X) := by
  have : T2Space X := hd.t2Space
  exact Papers.arxiv_2610_32240.isClosedBoundedSub_singleton hd.self hx
/-- In a generalized metric space obeying `IsRelaxedTriangleWith M d`, compact sets are
$d$-bounded. -/
theorem IsGeneralizedMetric.isBoundedSet_of_isCompact {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d) {A : Set X}
    (hA : IsCompact A) : BMetric.IsBoundedSet d A := by
  rw [BMetric.isBoundedSet_iff]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, _⟩
  · exact ⟨0, le_rfl, fun _ hx _ _ ↦ hx.elim⟩
  · let V : X → Set X := fun z ↦ interior {y | (z, y) ∈ entourage d 1}
    have hcov : A ⊆ ⋃ z ∈ A, V z := fun x hx ↦ mem_biUnion hx
      (mem_interior_iff_mem_nhds.mpr
        (mem_nhds_left x (hd.hasBasis_uniformity.mem_of_mem zero_lt_one)))
    rcases hA.elim_finite_subcover_image (fun _ _ ↦ isOpen_interior) hcov with
      ⟨s, _, hsfin, hscov⟩
    have hTfin : (insert a₀ s).Finite := hsfin.insert a₀
    rcases ((hTfin.prod hTfin).image (fun p : X × X ↦ d p.1 p.2)).bddAbove with ⟨C, hC⟩
    have hC0 : 0 ≤ C := (hd.nonneg a₀ a₀).trans
      (hC ⟨(a₀, a₀), ⟨mem_insert a₀ s, mem_insert a₀ s⟩, rfl⟩)
    have hM0 : 0 ≤ M := hM.nonneg
    refine ⟨M * (1 + M * (C + 1)), by positivity, fun x hx y hy ↦ ?_⟩
    rcases mem_iUnion₂.mp (hscov hx) with ⟨z₁, hz₁s, hxz₁⟩
    rcases mem_iUnion₂.mp (hscov hy) with ⟨z₂, hz₂s, hyz₂⟩
    have hzz : d z₁ z₂ ≤ C :=
      hC ⟨(z₁, z₂), ⟨mem_insert_of_mem a₀ hz₁s, mem_insert_of_mem a₀ hz₂s⟩, rfl⟩
    calc
      d x y ≤ M * (d x z₁ + d z₁ y) := hM.triangle x z₁ y
      _ ≤ M * (1 + M * (d z₁ z₂ + d z₂ y)) :=
        mul_le_mul_of_nonneg_left (add_le_add (interior_subset hxz₁).2 (hM.triangle z₁ z₂ y)) hM0
      _ ≤ M * (1 + M * (C + 1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hzz (interior_subset hyz₂).1)
            hM0)) hM0

/-- In a generalized metric space obeying `IsRelaxedTriangleWith M d`, every nonempty compact
subset $A \subseteq K$ belongs to $CB(K)$. -/
theorem IsGeneralizedMetric.isClosedBoundedSub_of_isCompact {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d) {K A : Set X}
    (hA : IsCompact A) (hAK : A ⊆ K) (hAne : A.Nonempty) :
    IsClosedBoundedSub d K A := by
  have : T2Space X := hd.t2Space
  exact Papers.arxiv_2610_32240.isClosedBoundedSub_of_isCompact hA hAK hAne
    (hd.isBoundedSet_of_isCompact hM hA)

end CompactBoundedness

section ExcessAndSelection
variable {X : Type*}

/-- For nonnegative $d$, the image $\{d(x, a) \mid a \in A\}$ is bounded below by $0$. -/
theorem bddBelow_image_dist_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) (x : X)
    (A : Set X) : BddBelow ((fun a ↦ d x a) '' A) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hnonneg x a⟩
/-- Nonnegativity of $d(x, A) = \inf_{a \in A} d(x, a)$ for nonempty $A$ and nonnegative $d$. -/
theorem ptSetDist_nonneg_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) (x : X)
    {A : Set X} (hA : A.Nonempty) : 0 ≤ BMetric.ptSetDist d x A := by
  rw [BMetric.ptSetDist_def]; refine le_csInf (hA.image _) ?_
  rintro _ ⟨a, _, rfl⟩; exact hnonneg x a
/-- Upper bound $d(x, A) \le d(x, a)$ for $a \in A$ and nonnegative $d$. -/
theorem ptSetDist_le_of_mem_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) (x : X)
    {A : Set X} {a : X} (ha : a ∈ A) : BMetric.ptSetDist d x A ≤ d x a := by
  rw [BMetric.ptSetDist_def]
  exact csInf_le (bddBelow_image_dist_of_nonneg hnonneg x A) ⟨a, ha, rfl⟩
/-- Greatest-lower-bound characterization of $d(x, A)$ for nonempty $A$ and nonnegative $d$. -/
theorem le_ptSetDist_iff_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) {x : X}
    {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ BMetric.ptSetDist d x A ↔ ∀ a ∈ A, r ≤ d x a := by
  rw [BMetric.ptSetDist_def, le_csInf_iff (bddBelow_image_dist_of_nonneg hnonneg x A) (hA.image _)]
  simp

/-- Approximate realization of $d(a, B)$: for every $a \in X$, nonempty $B \subseteq X$, and
$\gamma > 0$, there exists $b \in B$ with $d(a, b) \le d(a, B) + \gamma$. -/
theorem exists_dist_le_ptSetDist_add_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    (a : X) {B : Set X} (hB : B.Nonempty) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b ∈ B, d a b ≤ BMetric.ptSetDist d a B + γ := by
  have hlt : sInf ((fun b ↦ d a b) '' B) < BMetric.ptSetDist d a B + γ := by
    rw [← BMetric.ptSetDist_def]; linarith
  rcases (csInf_lt_iff (bddBelow_image_dist_of_nonneg hnonneg a B) (hB.image _)).mp hlt with
    ⟨_, ⟨b, hb, rfl⟩, hlt'⟩
  exact ⟨b, hb, hlt'.le⟩

/-- Relaxed triangle inequality $d(x, A) \le M (d(x, y) + d(y, A))$ for nonempty $A$. -/
theorem ptSetDist_le_mul_add_of_relaxedTriangle {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) (x y : X) {A : Set X} (hA : A.Nonempty) :
    BMetric.ptSetDist d x A ≤ M * (d x y + BMetric.ptSetDist d y A) := by
  have hle : BMetric.ptSetDist d x A / M - d x y ≤ BMetric.ptSetDist d y A := by
    rw [le_ptSetDist_iff_of_nonneg hnonneg hA]; intro a ha
    have hxa : BMetric.ptSetDist d x A ≤ M * (d x y + d y a) :=
      (ptSetDist_le_of_mem_of_nonneg hnonneg x ha).trans (hM.triangle x y a)
    have hdiv : BMetric.ptSetDist d x A / M ≤ d x y + d y a :=
      (div_le_iff₀ hM.pos).mpr (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle hM.nonneg
  have hMne : M ≠ 0 := hM.pos.ne'
  have hrew : (BMetric.ptSetDist d x A / M - d x y) * M = BMetric.ptSetDist d x A - M * d x y := by
    field_simp [hMne]
  linarith
/-- In a generalized metric space, $x \in A \iff d(x, A) = 0$ for nonempty closed $A$. -/
theorem IsGeneralizedMetric.mem_iff_ptSetDist_eq_zero [UniformSpace X] {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) {A : Set X} (hA : A.Nonempty) (hAclosed : IsClosed A) {x : X} :
    x ∈ A ↔ BMetric.ptSetDist d x A = 0 := by
  refine ⟨fun hx ↦ le_antisymm ((ptSetDist_le_of_mem_of_nonneg hd.nonneg x hx).trans_eq (hd.self x))
    (ptSetDist_nonneg_of_nonneg hd.nonneg x hA), fun h0 ↦ ?_⟩
  have hex : ∀ n : ℕ, ∃ a ∈ A, d x a ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    simpa [h0] using exists_dist_le_ptSetDist_add_of_nonneg hd.nonneg x hA
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose u huA hux using hex
  have htend : Tendsto u atTop (nhds x) := by
    rw [hd.tendsto_nhds_iff_right, Metric.tendsto_atTop]; intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg x (u n))]
    exact (hux n).trans_lt ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  exact hAclosed.mem_of_tendsto htend (Eventually.of_forall huA)

/-- Extended one-sided *excess* $H^{\mathrm{ext}}(A, B) = \sup_{a \in A} d(a, B) \in [0, \infty]$
of $A$ over $B$, well-defined without any triangle-inequality assumption on $d$. -/
@[expose] noncomputable def eexcess (d : X → X → ℝ) (A B : Set X) : ENNReal :=
  ⨆ a ∈ A, ENNReal.ofReal (BMetric.ptSetDist d a B)
lemma eexcess_def (d : X → X → ℝ) (A B : Set X) :
    eexcess d A B = ⨆ a ∈ A, ENNReal.ofReal (BMetric.ptSetDist d a B) := rfl
/-- Point-to-set distance bound $\mathrm{ofReal}(d(a, B)) \le H^{\mathrm{ext}}(A, B)$ for
$a \in A$. -/
theorem ofReal_ptSetDist_le_eexcess {d : X → X → ℝ} {A : Set X} (B : Set X) {a : X}
    (ha : a ∈ A) : ENNReal.ofReal (BMetric.ptSetDist d a B) ≤ eexcess d A B :=
  le_iSup₂_of_le a ha le_rfl
/-- Unconditional approximate selection in $[0, \infty]$ using only nonnegativity of $d$: for
nonempty $B$, $a \in A$, and $\gamma > 0$, there exists $b \in B$ with
$d(a, b) \le H^{\mathrm{ext}}(A, B) + \gamma$. -/
theorem exists_ofReal_dist_le_eexcess_add_of_nonempty {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) {A B : Set X} (hB : B.Nonempty) {a : X} (ha : a ∈ A)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ b ∈ B, ENNReal.ofReal (d a b) ≤ eexcess d A B + ENNReal.ofReal γ := by
  rcases exists_dist_le_ptSetDist_add_of_nonneg hnonneg a hB hγ with ⟨b, hb, hdist⟩
  refine ⟨b, hb, (ENNReal.ofReal_le_ofReal hdist).trans ?_⟩
  rw [ENNReal.ofReal_add (ptSetDist_nonneg_of_nonneg hnonneg a hB) hγ.le]
  exact add_le_add (ofReal_ptSetDist_le_eexcess B ha) le_rfl
/-- **Unconditional approximate selection on $CB(K)$**: for `A B : ClosedBoundedSub d K`,
$a \in A$, and $\gamma > 0$, using only nonnegativity of $d$, there exists $b \in B$ with
$d(a, b) \le H^{\mathrm{ext}}(A, B) + \gamma$ in $[0, \infty]$. -/
theorem ClosedBoundedSub.exists_ofReal_dist_le_eexcess_add [TopologicalSpace X] {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) {K : Set X} (A B : ClosedBoundedSub d K) {a : X} (ha : a ∈ A)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ b ∈ B, ENNReal.ofReal (d a b) ≤ eexcess d (A : Set X) (B : Set X) + ENNReal.ofReal γ :=
  exists_ofReal_dist_le_eexcess_add_of_nonempty hnonneg B.nonempty ha hγ

/-- One-sided *excess* $H(A, B) = \sup_{a \in A} d(a, B) = \sup_{a \in A} \inf_{b \in B} d(a, b)$
of $A$ over $B$. -/
@[expose] noncomputable def excess (d : X → X → ℝ) (A B : Set X) : ℝ :=
  sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A)
lemma excess_def (d : X → X → ℝ) (A B : Set X) :
    excess d A B = sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A) := rfl
@[simp] theorem excess_singleton_left (d : X → X → ℝ) (a : X) (B : Set X) :
    excess d ({a} : Set X) B = BMetric.ptSetDist d a B := by simp [excess_def]
/-- Excess between singletons reduces to the pairwise distance $d(a, b)$. -/
theorem excess_singleton (d : X → X → ℝ) (a b : X) :
    excess d ({a} : Set X) ({b} : Set X) = d a b := by simp
/-- The one-sided excess $H(A, B)$ is bounded above by `BMetric.hausdorffPompeiuDist d A B`. -/
theorem excess_le_hausdorffPompeiuDist (d : X → X → ℝ) (A B : Set X) :
    excess d A B ≤ BMetric.hausdorffPompeiuDist d A B := by
  rw [excess_def, BMetric.hausdorffPompeiuDist_def]; exact le_max_left _ _
/-- Under nonnegativity and `IsRelaxedTriangleWith M d`, if $A$ is $d$-bounded and $B$ is nonempty,
then $\{d(a, B) \mid a \in A\}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_image_ptSetDist {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hA : BMetric.IsBoundedSet d A) (hB : B.Nonempty) :
    BddAbove ((fun a ↦ BMetric.ptSetDist d a B) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩; · simp
  · rcases hB with ⟨b₀, hb₀⟩; rcases BMetric.isBoundedSet_iff.mp hA with ⟨C, _, hC⟩
    refine ⟨M * (C + d a₀ b₀), ?_⟩; rintro _ ⟨a, ha, rfl⟩
    calc
      BMetric.ptSetDist d a B ≤ d a b₀ := ptSetDist_le_of_mem_of_nonneg hnonneg a hb₀
      _ ≤ M * (d a a₀ + d a₀ b₀) := hM.triangle a a₀ b₀
      _ ≤ M * (C + d a₀ b₀) := mul_le_mul_of_nonneg_left (by linarith [hC a ha a₀ ha₀]) hM.nonneg
/-- For $d$-bounded $A$, nonempty $B$, and $a \in A$, $d(a, B) \le H(A, B)$. -/
theorem ptSetDist_le_excess {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hA : BMetric.IsBoundedSet d A) (hB : B.Nonempty) {a : X} (ha : a ∈ A) :
    BMetric.ptSetDist d a B ≤ excess d A B :=
  le_csSup (bddAbove_image_ptSetDist hnonneg hM hA hB) ⟨a, ha, rfl⟩
/-- Nonnegativity of $H(A, B)$ for nonempty $d$-bounded $A$ and nonempty $B$. -/
theorem excess_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) (hBne : B.Nonempty) :
    0 ≤ excess d A B := by
  rcases hAne with ⟨a, ha⟩
  exact (ptSetDist_nonneg_of_nonneg hnonneg a hBne).trans
    (ptSetDist_le_excess hnonneg hM hAbdd hBne ha)
/-- Least-upper-bound characterization of $H(A, B) \le r$ for nonempty $d$-bounded $A$ and
nonempty $B$. -/
theorem excess_le_iff {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) (hBne : B.Nonempty) {r : ℝ} :
    excess d A B ≤ r ↔ ∀ a ∈ A, BMetric.ptSetDist d a B ≤ r := by
  rw [excess_def, csSup_le_iff (bddAbove_image_ptSetDist hnonneg hM hAbdd hBne) (hAne.image _)]
  simp
/-- Under `IsRelaxedTriangleWith M d`, the extended excess `eexcess d A B` coincides with
`ENNReal.ofReal (excess d A B)` for nonempty $d$-bounded $A$ and nonempty $B$. -/
theorem eexcess_eq_ofReal_excess {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) (hBne : B.Nonempty) :
    eexcess d A B = ENNReal.ofReal (excess d A B) := by
  refine le_antisymm
    (iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal (ptSetDist_le_excess hnonneg hM hAbdd hBne ha)) ?_
  by_cases htop : eexcess d A B = ⊤
  · simp [htop]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop, excess_le_iff hnonneg hM hAne hAbdd hBne]
    exact fun a ha ↦ (ENNReal.ofReal_le_iff_le_toReal htop).mp (ofReal_ptSetDist_le_eexcess B ha)
/-- Whenever $A \subseteq B$ with $A$ nonempty and $d$-bounded and self-distances vanishing,
$H(A, B) = 0$. -/
theorem excess_eq_zero_of_subset {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    (hself : ∀ x, d x x = 0) {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) (hAB : A ⊆ B) :
    excess d A B = 0 := by
  have hBne : B.Nonempty := hAne.mono hAB
  refine le_antisymm ?_ (excess_nonneg hnonneg hM hAne hAbdd hBne)
  rw [excess_le_iff hnonneg hM hAne hAbdd hBne]
  exact fun a ha ↦ (ptSetDist_le_of_mem_of_nonneg hnonneg a (hAB ha)).trans_eq (hself a)
/-- Self-excess vanishes for every nonempty $d$-bounded subset $A$: $H(A, A) = 0$. -/
theorem excess_self_eq_zero {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    (hself : ∀ x, d x x = 0) {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A : Set X}
    (hAne : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) : excess d A A = 0 :=
  excess_eq_zero_of_subset hnonneg hself hM hAne hAbdd Subset.rfl
/-- Approximate selection in $\mathbb{R}$ under only nonnegativity of $d$ and boundedness above of
$\{d(a, B) \mid a \in A\}$: for nonempty $B$, $a \in A$, and $\gamma > 0$, there exists $b \in B$
with $d(a, b) \le H(A, B) + \gamma$. -/
theorem exists_dist_le_excess_add_of_bddAbove {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {A B : Set X} (hBne : B.Nonempty)
    (hBdd : BddAbove ((fun a ↦ BMetric.ptSetDist d a B) '' A)) {a : X} (ha : a ∈ A)
    {γ : ℝ} (hγ : 0 < γ) : ∃ b ∈ B, d a b ≤ excess d A B + γ := by
  have hle : BMetric.ptSetDist d a B ≤ excess d A B := le_csSup hBdd ⟨a, ha, rfl⟩
  rcases exists_dist_le_ptSetDist_add_of_nonneg hnonneg a hBne hγ with ⟨b, hb, hdist⟩
  exact ⟨b, hb, by linarith⟩
/-- Approximate selection for $d$-bounded $A$ and nonempty $B$: for every $a \in A$ and
$\gamma > 0$, there exists $b \in B$ with $d(a, b) \le H(A, B) + \gamma$. -/
theorem exists_dist_le_excess_add_of_isBoundedSet {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) {M : ℝ} (hM : IsRelaxedTriangleWith M d) {A B : Set X}
    (hAbdd : BMetric.IsBoundedSet d A) (hBne : B.Nonempty) {a : X} (ha : a ∈ A)
    {γ : ℝ} (hγ : 0 < γ) : ∃ b ∈ B, d a b ≤ excess d A B + γ :=
  exists_dist_le_excess_add_of_bddAbove hnonneg hBne
    (bddAbove_image_ptSetDist hnonneg hM hAbdd hBne) ha hγ
/-- **Approximate selection**: under `IsRelaxedTriangleWith M d`, for $A, B \in CB(K)$, $a \in A$,
and $\gamma > 0$, there exists $b \in B$ satisfying $d(a, b) \le H(A, B) + \gamma$. -/
theorem exists_dist_le_excess_add [TopologicalSpace X] {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) {M : ℝ} (hM : IsRelaxedTriangleWith M d) {K A B : Set X}
    (hA : IsClosedBoundedSub d K A) (hB : IsClosedBoundedSub d K B) {a : X} (ha : a ∈ A)
    {γ : ℝ} (hγ : 0 < γ) : ∃ b ∈ B, d a b ≤ excess d A B + γ :=
  exists_dist_le_excess_add_of_isBoundedSet hnonneg hM hA.isBoundedSet hB.nonempty ha hγ
/-- Bundled approximate selection for `A B : ClosedBoundedSub d K`: under
`IsRelaxedTriangleWith M d`, given $a \in A$ and $\gamma > 0$, there exists $b \in B$ such that
$d(a, b) \le H(A, B) + \gamma$. -/
theorem ClosedBoundedSub.exists_dist_le_excess_add [TopologicalSpace X] {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) {M : ℝ} (hM : IsRelaxedTriangleWith M d) {K : Set X}
    (A B : ClosedBoundedSub d K) {a : X} (ha : a ∈ A) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b ∈ B, d a b ≤ excess d (A : Set X) (B : Set X) + γ :=
  Papers.arxiv_2610_32240.exists_dist_le_excess_add hnonneg hM A.isClosedBoundedSub
    B.isClosedBoundedSub ha hγ

private noncomputable def unboundedExcessDist (x y : ℝ) : ℝ := by
  classical exact if x = 0 ∨ y = 0 then |x - y| else min 1 |x - y|

private lemma unboundedExcessDist_nonneg (x y : ℝ) : 0 ≤ unboundedExcessDist x y := by
  dsimp only [unboundedExcessDist]; split_ifs <;> positivity

private lemma unboundedExcessDist_symm (x y : ℝ) :
    unboundedExcessDist x y = unboundedExcessDist y x := by
  dsimp only [unboundedExcessDist]
  by_cases h : x = 0 ∨ y = 0
  · have h' : y = 0 ∨ x = 0 := h.symm
    simp only [h, h', ↓reduceIte, abs_sub_comm]
  · have h' : ¬ (y = 0 ∨ x = 0) := fun h0 ↦ h h0.symm
    simp only [h, h', ↓reduceIte, abs_sub_comm]

private lemma min_abs_sub_le_unboundedExcessDist (x y : ℝ) :
    min 1 |x - y| ≤ unboundedExcessDist x y := by
  dsimp only [unboundedExcessDist]; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

private lemma unboundedExcessDist_le_abs_sub (x y : ℝ) :
    unboundedExcessDist x y ≤ |x - y| := by
  dsimp only [unboundedExcessDist]; split_ifs
  · exact le_rfl
  · exact min_le_right _ _

private lemma unboundedExcessDist_eq_zero_iff (x y : ℝ) :
    unboundedExcessDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [unboundedExcessDist]⟩
  have hle : min 1 |x - y| ≤ 0 := (min_abs_sub_le_unboundedExcessDist x y).trans_eq h
  rcases min_le_iff.mp hle with h1 | h0
  · linarith
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Necessity of boundedness / relaxed triangle inequality for real-valued Lemma 2.4**:
there exist a complete generalized metric space $(X, d)$ (obeying Assumptions 2.1–2.2, without
the relaxed triangle inequality) and $A, B \in CB(X)$ such that $\{d(a, B) \mid a \in A\}$ is
unbounded above in $\mathbb{R}$, $H^{\mathrm{ext}}(A, B) = \infty$, and the real-valued
`Real.sSup`-based approximate-selection inequality fails for every $\gamma > 0$. -/
theorem exists_not_bddAbove_ptSetDist_of_isGeneralizedMetric :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (d : X → X → ℝ) (K : Set X)
      (A B : ClosedBoundedSub d K),
      IsGeneralizedMetric d ∧
        ¬ BddAbove ((fun a ↦ BMetric.ptSetDist d a (B : Set X)) '' (A : Set X)) ∧
        eexcess d (A : Set X) (B : Set X) = ⊤ ∧
        ∀ γ : ℝ, 0 < γ → ∃ a ∈ A, ∀ b ∈ B, ¬ d a b ≤ excess d (A : Set X) (B : Set X) + γ := by
  have hd : IsGeneralizedMetric unboundedExcessDist := by
    refine ⟨unboundedExcessDist_nonneg, unboundedExcessDist_eq_zero_iff,
      HasSymmetryModulus.of_symm unboundedExcessDist_symm, ?_, ?_⟩
    · refine fun ε hε ↦ ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
        fun x y z hxy hyz ↦ ?_⟩
      have hxy' : |x - y| ≤ min (ε / 2) (1 / 2) := by
        have hm := (min_abs_sub_le_unboundedExcessDist x y).trans hxy
        rcases min_le_iff.mp hm with h1 | h2
        · linarith [min_le_right (ε / 2) (1 / 2)]
        · exact h2
      have hyz' : |y - z| ≤ min (ε / 2) (1 / 2) := by
        have hm := (min_abs_sub_le_unboundedExcessDist y z).trans hyz
        rcases min_le_iff.mp hm with h1 | h2
        · linarith [min_le_right (ε / 2) (1 / 2)]
        · exact h2
      have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
      exact (unboundedExcessDist_le_abs_sub x z).trans
        (by linarith [min_le_left (ε / 2) (1 / 2)])
    · refine Filter.HasBasis.mk fun s ↦ ?_
      rw [Metric.mem_uniformity_dist]
      refine ⟨fun ⟨ε, hε, hs⟩ ↦
          ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), fun ⟨x, y⟩ hxy ↦ ?_⟩,
        fun ⟨ε, hε, hs⟩ ↦ ⟨ε, hε, fun {x y} hxy ↦ hs ?_⟩⟩
      · have hm := (min_abs_sub_le_unboundedExcessDist x y).trans hxy.1
        have hlt : dist x y < ε := by
          rw [Real.dist_eq]
          rcases min_le_iff.mp hm with h1 | h2
          · linarith [min_le_right (ε / 2) (1 / 2)]
          · linarith [min_le_left (ε / 2) (1 / 2)]
        exact hs hlt
      · rw [Real.dist_eq] at hxy
        rw [mem_entourage_iff]
        exact ⟨(unboundedExcessDist_le_abs_sub x y).trans hxy.le,
          (unboundedExcessDist_le_abs_sub y x).trans (by rw [abs_sub_comm]; exact hxy.le)⟩
  let Aset : Set ℝ := Set.range (fun n : ℕ ↦ (n : ℝ) + 1)
  let Bset : Set ℝ := {0}
  have hAclosed : IsClosed Aset := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hx1 : x < 1
    · refine Metric.mem_nhds_iff.mpr ⟨1 - x, by linarith, fun y hy ↦ ?_⟩
      rintro ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [abs_lt.mp hy]
    · push Not at hx1
      let k : ℕ := Nat.floor x
      have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hlt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hkx : (k : ℝ) < x := by
        refine lt_of_le_of_ne hk_le ?_
        intro hxk
        rw [← hxk] at hx hx1
        rcases k with _ | k
        · norm_num at hx1
        · exact hx ⟨k, by push_cast; ring⟩
      let δ : ℝ := min (x - k) ((k : ℝ) + 1 - x)
      refine Metric.mem_nhds_iff.mpr ⟨δ, lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
      rintro ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_lo : (k : ℝ) < (n : ℝ) + 1 := by
        linarith [(abs_lt.mp hy).1, min_le_left (x - k) ((k : ℝ) + 1 - x)]
      have hy_hi : (n : ℝ) + 1 < (k : ℝ) + 1 := by
        linarith [(abs_lt.mp hy).2, min_le_right (x - k) ((k : ℝ) + 1 - x)]
      have hn1 : k < n + 1 := by exact_mod_cast hy_lo
      have hn2 : n + 1 < k + 1 := by exact_mod_cast hy_hi
      omega
  have hBclosed : IsClosed Bset := isClosed_singleton
  have hAbdd : BMetric.IsBoundedSet unboundedExcessDist Aset := by
    refine BMetric.isBoundedSet_iff.mpr ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [unboundedExcessDist]
    simp only [hm0, hn0, or_self, ↓reduceIte]
    exact min_le_left _ _
  have hBbdd : BMetric.IsBoundedSet unboundedExcessDist Bset :=
    (hd.isClosedBoundedSub_singleton (mem_univ 0)).isBoundedSet
  let A : ClosedBoundedSub unboundedExcessDist Set.univ :=
    ⟨Aset, subset_univ _, ⟨1, ⟨0, by simp⟩⟩, hAclosed, hAbdd⟩
  let B : ClosedBoundedSub unboundedExcessDist Set.univ :=
    ⟨Bset, subset_univ _, ⟨0, rfl⟩, hBclosed, hBbdd⟩
  have hpt : ∀ n : ℕ, BMetric.ptSetDist unboundedExcessDist ((n : ℝ) + 1) Bset = (n : ℝ) + 1 := by
    intro n
    change sInf ((fun b ↦ unboundedExcessDist ((n : ℝ) + 1) b) '' {0}) = (n : ℝ) + 1
    simp [unboundedExcessDist, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hnotBdd : ¬ BddAbove ((fun a ↦ BMetric.ptSetDist unboundedExcessDist a Bset) '' Aset) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : (n : ℝ) + 1 ≤ M := by
      rw [← hpt n]
      exact hM ⟨(n : ℝ) + 1, ⟨n, rfl⟩, rfl⟩
    linarith
  have heex : eexcess unboundedExcessDist Aset Bset = ⊤ := by
    rw [eexcess_def, iSup₂_eq_top]
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
    refine ⟨(n : ℝ) + 1, ⟨n, rfl⟩, ?_⟩
    rw [hpt n, ← ENNReal.ofReal_toReal hr.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hex0 : excess unboundedExcessDist Aset Bset = 0 := by
    rw [excess_def, Real.sSup_of_not_bddAbove hnotBdd]
  refine ⟨ℝ, inferInstance, inferInstance, unboundedExcessDist, Set.univ, A, B, hd, hnotBdd, heex,
    fun γ hγ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt γ
  refine ⟨(n : ℝ) + 1, ⟨n, rfl⟩, fun b hb ↦ ?_⟩
  change ¬ unboundedExcessDist ((n : ℝ) + 1) b ≤ excess unboundedExcessDist Aset Bset + γ
  rw [show b = 0 from hb, hex0, zero_add]
  have hd0 : unboundedExcessDist ((n : ℝ) + 1) 0 = (n : ℝ) + 1 := by
    simp [unboundedExcessDist, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rw [hd0]
  linarith

end ExcessAndSelection
end ClosedBoundedAndExcess

end Papers.arxiv_2610_32240
