module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.EMetricSpace.ExtendedPseudometricCat
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2603_03375.SimplicialGeometry
public import Papers.arxiv_2603_03375.SimplicialValuedSets

/-!
# Extended Pseudometric Spaces and Metric Realization (Sections 4.1–4.2)

Formalizes Sections 4.1–4.2 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `EPMetCat`, `EMetCat`, `MetCat`, `epmetHasColimits`: category bridges, coproducts, `~`-path
  quotients, coequalizers, and cocompleteness of `EPMetCat`.
* `MetricSimplex`, `MetricSimplexLp`, `topDegeneracyMap_not_nonExpansive_lp`,
  `lipschitzWith_metricFaceMap`, `lipschitzWith_metricDegeneracyMap`,
  `not_isometry_metricDegeneracyMap`: scaled `ℓ₁` metric simplices, `ℓ_p` degeneracy failure for
  `1 < p < ∞`, and non-expansiveness of face and degeneracy maps.
* `metricSimplexFunctor`, `metricRealization`, `singularNerve`, `metricRealizationAdj`,
  `metReQuotientObj`, `metricRealizationNatIsoQuotient`: left Kan extension metric realization,
  singular nerve adjunction, and explicit quotient isomorphism.

## Source correspondence

* `Lem:EPMetQuot`, `Rem:QuotientMetric`, `Cor:QuotientInducedMap`, `Lem:EPMetCoeq`
  (`sections/EPMetAndMetRe.tex:24–299`)
* `Def:PseudoMetricSimplicies`, `Rem:L1`, `Lem:FaceDegNonExpansive`, `Def:T`, `Lemma:TProperties`,
  `Def:MetRe`, `Prop:MetRe` (`sections/EPMetAndMetRe.tex:300–437`)

## Formalization Notes

* `Rem:L1` proof (`sections/EPMetAndMetRe.tex:333–340`): `2^(1/p - 1) < 1` for `p > 1`
  (`rpow_two_one_sub_lt_one`); statement proved via two-point `ℓ_p` pair.
* `Lem:FaceDegNonExpansive` proof (`sections/EPMetAndMetRe.tex:358–364`): degeneracy maps are
  non-expansive rather than distance-preserving (`not_isometry_metricDegeneracyMap`).
* `Lemma:TProperties` proof (`sections/EPMetAndMetRe.tex:397–398`): proved via `le_iInf` without
  assuming infimum attainment on infinite covers (`ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Convexity Metric Opposite
open scoped CategoryTheory.Prod NNReal ENNReal Simplicial Topology

universe u v w

noncomputable section

/-! ## Section 4.1: Extended Pseudometric Spaces (`Subsection:EPMetSpaces`) -/

section EPMetBridge

/-- Category of extended pseudometric spaces and non-expansive maps (`EPMet`). -/
abbrev EPMetCat : Type (u + 1) := CategoryTheory.PseudoEMetricCat.{u}

/-- Category of extended metric spaces and non-expansive maps (`EMet`). -/
abbrev EMetCat : Type (u + 1) := CategoryTheory.EMetricCat.{u}

/-- Category of ordinary metric spaces and non-expansive maps (`Met`). -/
abbrev MetCat : Type (u + 1) := CategoryTheory.MetricCat.{u}

/-- Category of finite extended pseudometric spaces (`FinEPMet`). -/
abbrev FinEPMetCat : Type (u + 1) := CategoryTheory.FinPseudoEMetricCat.{u}

/-- `MetCat` embeds fully and faithfully into `EPMetCat` (`Subsection:EPMetSpaces`). -/
theorem metricCat_embedding_full_faithful :
    (metricCatToPseudoEMetricCat.{u}).Full ∧ (metricCatToPseudoEMetricCat.{u}).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Binary coproducts of nonempty metric spaces fail to exist in `MetCat`
(`Subsection:EPMetSpaces`). -/
theorem metricCat_not_hasColimit_pair (M₁ M₂ : MetCat.{u}) [Nonempty M₁] [Nonempty M₂] :
    ¬ HasColimit (Limits.pair M₁ M₂) :=
  CategoryTheory.MetricCat.not_hasColimit_pair M₁ M₂

/-- Any coproduct in `MetCat` with two distinct nonempty components fails to exist
(`Subsection:EPMetSpaces`). -/
theorem metricCat_not_hasColimit_discrete {J : Type w} (f : J → MetCat.{u})
    {j₁ j₂ : J} (hj : j₁ ≠ j₂) [Nonempty (f j₁)] [Nonempty (f j₂)] :
    ¬ HasColimit (Discrete.functor f) := by
  classical
  rintro ⟨⟨c, hc⟩⟩
  obtain ⟨x₁⟩ := ‹Nonempty (f j₁)›; obtain ⟨x₂⟩ := ‹Nonempty (f j₂)›
  let y₁ : c.pt := c.ι.app ⟨j₁⟩ x₁; let y₂ : c.pt := c.ι.app ⟨j₂⟩ x₂
  let R : ℝ := dist y₁ y₂ + 1
  let B : MetCat.{u} := MetricCat.of (ULift.{u} ℝ)
  let g : ∀ j : Discrete J, (Discrete.functor f).obj j ⟶ B := fun j ↦
    MetricCat.ofHom (NonExpansiveMap.const (f j.as) (ULift.up (if j.as = j₁ then 0 else R)))
  let s : Cofan f := Cofan.mk B (fun j ↦ g ⟨j⟩)
  let h : c.pt ⟶ B := hc.desc s
  have hy₁ : h y₁ = ULift.up (0 : ℝ) := by
    have hf := ConcreteCategory.congr_hom (hc.fac s ⟨j₁⟩) x₁
    change h y₁ = ULift.up (if j₁ = j₁ then (0 : ℝ) else R) at hf
    simpa using hf
  have hy₂ : h y₂ = ULift.up R := by
    have hf := ConcreteCategory.congr_hom (hc.fac s ⟨j₂⟩) x₂
    change h y₂ = ULift.up (if j₂ = j₁ then (0 : ℝ) else R) at hf
    simpa [hj.symm] using hf
  have hed := h.hom.edist_le y₁ y₂
  rw [hy₁, hy₂, ULift.edist_up_up, edist_dist, edist_dist, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (add_nonneg dist_nonneg zero_le_one)] at hed
  linarith [(ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed, show R = dist y₁ y₂ + 1 from rfl]

/-- Canonical coproduct cofan in `EPMetCat` (`Subsection:EPMetSpaces`). -/
def epmetCoproductCofan {J : Type w} (f : J → EPMetCat.{max w u}) : Cofan f :=
  PseudoEMetricCat.coproductCofan f

/-- `epmetCoproductCofan` is a colimit cofan (`Subsection:EPMetSpaces`). -/
def isColimitEPMetCoproductCofan {J : Type w} (f : J → EPMetCat.{max w u}) :
    IsColimit (epmetCoproductCofan f) :=
  PseudoEMetricCat.isColimitCoproductCofan f

/-- `EPMetCat` has arbitrary small coproducts (`Subsection:EPMetSpaces`). -/
theorem epmet_hasCoproducts : HasCoproducts.{u} EPMetCat.{u} :=
  PseudoEMetricCat.instHasCoproducts

/-- Quotient `edist` formula via `IsSimPath` (`Lem:EPMetQuot`). -/
theorem epmetQuotient_edist_mk {M : Type u} [PseudoEMetricSpace M] (s : Setoid M) (x y : M) :
    edist (QuotPseudoEMetric.mk s x) (QuotPseudoEMetric.mk s y) = quotientEdist s.r x y :=
  QuotPseudoEMetric.edist_mk s x y

/-- `Rem:QuotientMetric` (1): quotient distances are bounded by the original distances. -/
theorem epmetQuotient_edist_le {M : Type u} [PseudoEMetricSpace M] (s : Setoid M) (x y : M) :
    edist (QuotPseudoEMetric.mk s x) (QuotPseudoEMetric.mk s y) ≤ edist x y :=
  QuotPseudoEMetric.edist_mk_le s x y

/-- `Rem:QuotientMetric` (2): quotient projection maps open balls into open balls. -/
theorem epmetQuotient_image_eball_subset {M : Type u} [PseudoEMetricSpace M]
    (s : Setoid M) (x : M) (ε : ℝ≥0∞) :
    QuotPseudoEMetric.mk s '' eball x ε ⊆ eball (QuotPseudoEMetric.mk s x) ε :=
  QuotPseudoEMetric.image_eball_subset_eball s x ε

/-- `Cor:QuotientInducedMap`: non-expansive maps induce non-expansive maps into quotients. -/
def epmetQuotientCompMk {M : Type u} {N : Type v} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (s : Setoid N) (f : NonExpansiveMap M N) : NonExpansiveMap M (QuotPseudoEMetric s) :=
  QuotPseudoEMetric.compMk s f

/-- Universal property of `QuotPseudoEMetric` (`Lem:EPMetQuot`). -/
def epmetQuotientLiftMap {M : Type u} {N : Type v} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    {s : Setoid M} (f : NonExpansiveMap M N) (hf : ∀ a b, s.r a b → f a = f b) :
    NonExpansiveMap (QuotPseudoEMetric s) N :=
  QuotPseudoEMetric.liftMap f hf

theorem epmetQuotientLiftMap_unique {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {s : Setoid M}
    (f : NonExpansiveMap M N) (hf : ∀ a b, s.r a b → f a = f b)
    (g : NonExpansiveMap (QuotPseudoEMetric s) N)
    (hg : g.comp (QuotPseudoEMetric.mkMap s) = f) :
    g = epmetQuotientLiftMap f hf :=
  QuotPseudoEMetric.liftMap_unique f hf g hg

/-- Canonical coequalizer cofork in `EPMetCat` (`Lem:EPMetCoeq`). -/
def epmetCoequalizerCofork {X Y : EPMetCat.{u}} (f g : X ⟶ Y) : Cofork f g :=
  PseudoEMetricCat.coequalizerCofork f g

/-- `epmetCoequalizerCofork` is a colimit cofork (`Lem:EPMetCoeq`). -/
def isColimitEPMetCoequalizerCofork {X Y : EPMetCat.{u}} (f g : X ⟶ Y) :
    IsColimit (epmetCoequalizerCofork f g) :=
  PseudoEMetricCat.isColimitCoequalizerCofork f g

/-- `EPMetCat` is cocomplete (`Subsection:EPMetSpaces`). -/
theorem epmet_hasColimits : HasColimits EPMetCat.{u} :=
  PseudoEMetricCat.instHasColimits

end EPMetBridge

/-! ## Section 4.2: Metric Simplices and $\ell_1$ vs. $\ell_p$ (`Subsection:MetricRealization`) -/

section MetricSimplices

/-- View a point of `StdSimplex ℝ (Fin (n + 1))` inside `PiLp p (fun _ : Fin (n + 1) ↦ ℝ)`. -/
def toPiLp (p : ℝ≥0∞) {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) :
    PiLp p (fun _ : Fin (n + 1) ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ x.weights i)

/-- View a point of `StdSimplex ℝ (Fin (n + 1))` inside `PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)`. -/
abbrev toPiLpOne {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) :
    PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) :=
  toPiLp 1 x

@[simp]
theorem toPiLp_apply (p : ℝ≥0∞) {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    toPiLp p x i = x.weights i := rfl

/-- The metric `n`-simplex `Δ^{n, a}` of size `a : ℝ≥0` (`Def:PseudoMetricSimplicies`),
wrapping `StdSimplex ℝ (Fin (n + 1))` with the `a`-scaled `ℓ₁` extended pseudometric. -/
@[ext]
structure MetricSimplex (n : ℕ) (a : ℝ≥0) : Type where
  /-- The underlying point in `StdSimplex ℝ (Fin (n + 1))`. -/
  toSimplex : StdSimplex ℝ (Fin (n + 1))

/-- Canonical bijection `MetricSimplex n a ≃ StdSimplex ℝ (Fin (n + 1))`
(`Def:PseudoMetricSimplicies`). -/
def metricSimplexEquivStdSimplex (n : ℕ) (a : ℝ≥0) :
    MetricSimplex n a ≃ StdSimplex ℝ (Fin (n + 1)) where
  toFun := MetricSimplex.toSimplex
  invFun := MetricSimplex.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem metricSimplexEquivStdSimplex_apply {n : ℕ} {a : ℝ≥0} (x : MetricSimplex n a) :
    metricSimplexEquivStdSimplex n a x = x.toSimplex := rfl

@[simp]
theorem metricSimplexEquivStdSimplex_symm_apply {n : ℕ} {a : ℝ≥0}
    (x : StdSimplex ℝ (Fin (n + 1))) :
    (metricSimplexEquivStdSimplex n a).symm x = ⟨x⟩ := rfl

instance instInhabitedMetricSimplex (n : ℕ) (a : ℝ≥0) : Inhabited (MetricSimplex n a) :=
  ⟨⟨default⟩⟩

instance instPseudoEMetricSpaceMetricSimplex (n : ℕ) (a : ℝ≥0) :
    PseudoEMetricSpace (MetricSimplex n a) where
  edist x y := (a : ℝ≥0∞) * edist (toPiLpOne x.toSimplex) (toPiLpOne y.toSimplex)
  edist_self x := by simp
  edist_comm x y := by rw [edist_comm]
  edist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul' le_rfl
      (edist_triangle (toPiLpOne x.toSimplex) (toPiLpOne y.toSimplex) (toPiLpOne z.toSimplex))

theorem metricSimplex_edist_eq {n : ℕ} {a : ℝ≥0} (x y : MetricSimplex n a) :
    edist x y = (a : ℝ≥0∞) * edist (toPiLpOne x.toSimplex) (toPiLpOne y.toSimplex) := rfl

theorem metricSimplex_edist_eq_sum {n : ℕ} {a : ℝ≥0} (x y : MetricSimplex n a) :
    edist x y = (a : ℝ≥0∞) * ∑ i, edist (x.toSimplex.weights i) (y.toSimplex.weights i) := by
  rw [metricSimplex_edist_eq, PiLp.edist_eq_of_L1]; rfl

theorem metricSimplex_edist_eq_ofReal {n : ℕ} {a : ℝ≥0} (x y : MetricSimplex n a) :
    edist x y =
      ENNReal.ofReal ((a : ℝ) * ∑ i, |x.toSimplex.weights i - y.toSimplex.weights i|) := by
  rw [metricSimplex_edist_eq, edist_dist, PiLp.dist_eq_of_L1, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg a)]
  simp only [toPiLp_apply, Real.dist_eq]

theorem ulift_metricSimplex_edist_eq {n : ℕ} {a : ℝ≥0}
    (x y : ULift.{u} (MetricSimplex n a)) :
    edist x y =
      (a : ℝ≥0∞) * edist (toPiLpOne x.down.toSimplex) (toPiLpOne y.down.toSimplex) := rfl

theorem ulift_metricSimplex_edist_eq_sum {n : ℕ} {a : ℝ≥0}
    (x y : ULift.{u} (MetricSimplex n a)) :
    edist x y = (a : ℝ≥0∞) * ∑ i, edist (x.down.1.weights i) (y.down.1.weights i) :=
  metricSimplex_edist_eq_sum x.down y.down

theorem metricSimplex_edist_ne_top {n : ℕ} {a : ℝ≥0} (x y : MetricSimplex n a) :
    edist x y ≠ ⊤ := by
  rw [metricSimplex_edist_eq_ofReal]; exact ENNReal.ofReal_ne_top

/-- The `n`-simplex endowed with the `ℓ_p` extended distance via `PiLp p` (`Rem:L1`). -/
@[ext]
structure MetricSimplexLp (p : ℝ≥0∞) (n : ℕ) : Type where
  /-- The underlying point in `StdSimplex ℝ (Fin (n + 1))`. -/
  toSimplex : StdSimplex ℝ (Fin (n + 1))

instance instEDistMetricSimplexLp (p : ℝ≥0∞) (n : ℕ) : EDist (MetricSimplexLp p n) where
  edist x y := edist (toPiLp p x.toSimplex) (toPiLp p y.toSimplex)

instance instPseudoEMetricSpaceMetricSimplexLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    PseudoEMetricSpace (MetricSimplexLp p n) where
  edist_self x := PiLp.edist_self p (toPiLp p x.toSimplex)
  edist_comm x y := PiLp.edist_comm p (toPiLp p x.toSimplex) (toPiLp p y.toSimplex)
  edist_triangle x y z :=
    edist_triangle (toPiLp p x.toSimplex) (toPiLp p y.toSimplex) (toPiLp p z.toSimplex)

theorem metricSimplexLp_edist_eq {p : ℝ≥0∞} (n : ℕ) (x y : MetricSimplexLp p n) :
    edist x y = edist (toPiLp p x.toSimplex) (toPiLp p y.toSimplex) := rfl

/-- Degeneracy map `s^n_i : Δ^{n+1} → Δ^n` viewed on `MetricSimplexLp p` (`Rem:L1`). -/
def topDegeneracyMapLp (p : ℝ≥0∞) {n : ℕ} (i : Fin (n + 1)) :
    MetricSimplexLp p (n + 1) → MetricSimplexLp p n :=
  fun x ↦ ⟨topDegeneracyMap i x.toSimplex⟩

/-- For `1 < p < ∞`, `2^{(1/p) - 1} < 1` (refuting the inequality `2^{(1/p) - 1} > 1` claimed
in the proof of `Rem:L1`). -/
theorem rpow_two_one_sub_lt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    (2 : ℝ) ^ (1 / p.toReal - 1) < 1 := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (sub_neg.mpr ((div_lt_one (zero_lt_one.trans hp_real)).mpr hp_real))

private lemma edist_real_pow_eq_ofReal {r s q : ℝ} (hq : 0 < q) :
    edist r s ^ q = ENNReal.ofReal (|r - s| ^ q) := by
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

/-- `Rem:L1`: for every `n ≥ 1`, `i : Fin (n + 1)`, and `1 < p < ∞`, the degeneracy map `s^n_i`
strictly increases the `ℓ_p` distance on the testing pair
`((1/2)e_{i.castSucc} + (1/2)e_{i.succ}, e_{k'})`. -/
theorem topDegeneracyMap_exists_edist_lt_lp {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1))
    {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ∃ x y : MetricSimplexLp p (n + 1),
      edist x y < edist (topDegeneracyMapLp p i x) (topDegeneracyMapLp p i y) := by
  let x₀ : StdSimplex ℝ (Fin (n + 2)) := StdSimplex.duple i.castSucc i.succ
    (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  let k : Fin (n + 1) := if i = 0 then ⟨1, by omega⟩ else 0
  have hki : k ≠ i := by
    dsimp [k]; split_ifs with hi
    · subst hi; exact Fin.ne_of_val_ne (by simp)
    · exact Ne.symm hi
  let k' : Fin (n + 2) := if (k : ℕ) < (i : ℕ) then k.castSucc else k.succ
  have hk'_map : (SimplexCategory.σ i).toOrderHom k' = k := by
    dsimp [k']; split_ifs with hlt
    · rw [degeneracyMap_apply_le (Fin.le_def.mpr hlt.le)]; ext; rfl
    · have hgt : (i : ℕ) < (k : ℕ) :=
        lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hki).symm
      rw [degeneracyMap_apply_gt (Fin.lt_def.mpr (by dsimp; omega))]; ext; simp
  have hk'_cast : k' ≠ i.castSucc := by
    dsimp [k']; split_ifs with hlt
    · exact Fin.ne_of_val_ne hlt.ne
    · have := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hki).symm
      exact Fin.ne_of_val_ne (by dsimp; omega)
  have hk'_succ : k' ≠ i.succ := by
    dsimp [k']; split_ifs with hlt
    · exact Fin.ne_of_val_ne (by dsimp; omega)
    · exact Fin.ne_of_val_ne (by dsimp; intro h; apply hki; exact Fin.ext (by omega))
  let y₀ : StdSimplex ℝ (Fin (n + 2)) := StdSimplex.single k'
  refine ⟨⟨x₀⟩, ⟨y₀⟩, ?_⟩
  have hq1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq1
  have hinvq : 0 < 1 / p.toReal := one_div_pos.mpr hq0
  have hmap_x : topDegeneracyMap i x₀ = StdSimplex.single i := by
    ext t
    change (StdSimplex.map (SimplexCategory.σ i).toOrderHom x₀).weights t = _
    rw [StdSimplex.map_duple,
      show (SimplexCategory.σ i).toOrderHom i.castSucc = i from
        by rw [degeneracyMap_apply_le le_rfl]; ext; rfl,
      show (SimplexCategory.σ i).toOrderHom i.succ = i from
        by rw [degeneracyMap_apply_gt Fin.castSucc_lt_succ]; ext; simp]
    simp only [StdSimplex.weights_duple, StdSimplex.weights_single, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply]
    split_ifs <;> norm_num
  have hmap_y : topDegeneracyMap i y₀ = StdSimplex.single k := by
    change StdSimplex.map (SimplexCategory.σ i).toOrderHom (StdSimplex.single k') = _
    rw [StdSimplex.map_single, hk'_map]
  let f : Fin (n + 2) → ℝ := fun a ↦
    (if a = i.castSucc then (1 / 2 : ℝ) ^ p.toReal else 0) +
      ((if a = i.succ then (1 / 2 : ℝ) ^ p.toReal else 0) + (if a = k' then 1 else 0))
  have hx_term : ∀ a : Fin (n + 2),
      edist (x₀.weights a) (y₀.weights a) ^ p.toReal = ENNReal.ofReal (f a) := fun a ↦ by
    rw [edist_real_pow_eq_ofReal hq0]
    congr 1
    dsimp [x₀, y₀, f]
    simp only [StdSimplex.weights_duple, StdSimplex.weights_single, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply]
    by_cases h1 : a = i.castSucc
    · subst h1
      simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne.symm, hk'_cast, hk'_cast.symm]
    · by_cases h2 : a = i.succ
      · subst h2
        simp [h1, Ne.symm h1, hk'_succ, hk'_succ.symm]
      · by_cases h3 : a = k'
        · subst h3
          simp [h1, Ne.symm h1, h2, Ne.symm h2]
        · simp [h1, Ne.symm h1, h2, Ne.symm h2, h3, Ne.symm h3, hq0.ne']
  have hx_sum : (∑ a : Fin (n + 2), edist (x₀.weights a) (y₀.weights a) ^ p.toReal) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ p.toReal + (1 / 2 : ℝ) ^ p.toReal + 1) := by
    simp_rw [hx_term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity)]
    congr 1
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hmap_term : ∀ t : Fin (n + 1),
      edist ((topDegeneracyMap i x₀).weights t) ((topDegeneracyMap i y₀).weights t) ^ p.toReal =
        ENNReal.ofReal ((if t = i then (1 : ℝ) else 0) + (if t = k then 1 else 0)) := fun t ↦ by
    rw [hmap_x, hmap_y, edist_real_pow_eq_ofReal hq0]
    congr 1
    simp only [StdSimplex.weights_single, Finsupp.single_apply]
    by_cases hi' : t = i
    · subst hi'; simp [hki, hki.symm]
    · by_cases hk'' : t = k
      · subst hk''; simp [hi', Ne.symm hi']
      · simp [hi', Ne.symm hi', hk'', Ne.symm hk'', hq0.ne']
  have hmap_sum :
      (∑ t : Fin (n + 1), edist ((topDegeneracyMap i x₀).weights t)
          ((topDegeneracyMap i y₀).weights t) ^ p.toReal) = ENNReal.ofReal 2 := by
    simp_rw [hmap_term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    congr 1; simp [Finset.sum_add_distrib]; norm_num
  have hpow_half : (1 / 2 : ℝ) ^ p.toReal < 1 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq1
  have hrpow_lt :
      ((1 / 2 : ℝ) ^ p.toReal + (1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) <
        (2 : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) hinvq
  rw [metricSimplexLp_edist_eq, metricSimplexLp_edist_eq, PiLp.edist_eq_sum hq0,
    PiLp.edist_eq_sum hq0]
  change (∑ a : Fin (n + 2), edist (x₀.weights a) (y₀.weights a) ^ p.toReal) ^ (1 / p.toReal) <
    (∑ t : Fin (n + 1), edist ((topDegeneracyMap i x₀).weights t)
      ((topDegeneracyMap i y₀).weights t) ^ p.toReal) ^ (1 / p.toReal)
  rw [hx_sum, hmap_sum, ENNReal.ofReal_rpow_of_nonneg (by positivity) hinvq.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hinvq.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos two_pos _)).mpr hrpow_lt

/-- `Rem:L1`: `topDegeneracyMap i` is not non-expansive for any `1 < p < ∞` and `n ≥ 1`. -/
theorem topDegeneracyMap_not_nonExpansive_lp {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ¬ LipschitzWith (1 : ℝ≥0) (topDegeneracyMapLp p i) := by
  intro hLip
  obtain ⟨x, y, hlt⟩ := topDegeneracyMap_exists_edist_lt_lp hn i hp1 hpt
  exact not_lt_of_ge (by simpa only [ENNReal.coe_one, one_mul] using hLip x y) hlt

end MetricSimplices

section FaceDegNonExpansive

/-- Injectivity of `g : ι → κ` implies `StdSimplex.map g` is an `ℓ₁`-isometry. -/
theorem edist_toPiLpOne_stdSimplexMap_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {g : ι → κ} (hg : Function.Injective g) (x y : StdSimplex ℝ ι) :
    edist (WithLp.toLp 1 (fun k ↦ (StdSimplex.map g x).weights k))
        (WithLp.toLp 1 (fun k ↦ (StdSimplex.map g y).weights k)) =
      edist (WithLp.toLp 1 (fun i ↦ x.weights i))
        (WithLp.toLp 1 (fun i ↦ y.weights i)) := by
  classical
  rw [PiLp.edist_eq_of_L1, PiLp.edist_eq_of_L1]
  change (∑ k : κ, edist ((StdSimplex.map g x).weights k) ((StdSimplex.map g y).weights k)) =
    ∑ i : ι, edist (x.weights i) (y.weights i)
  let s : Finset κ := Finset.univ.image g
  rw [← Finset.sum_add_sum_compl s]
  have hcompl :
      ∑ k ∈ sᶜ, edist ((StdSimplex.map g x).weights k) ((StdSimplex.map g y).weights k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : k ∉ Set.range g := fun ⟨i, hi⟩ ↦
      (Finset.mem_compl.mp hk) (hi ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
    simp [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hnot]
  rw [hcompl, add_zero, Finset.sum_image (fun a _ b _ hab ↦ hg hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hg]

/-- Any map `g : ι → κ` between finite types induces an `ℓ₁`-non-expansive map
`StdSimplex.map g`. -/
theorem edist_toPiLpOne_stdSimplexMap_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → κ) (x y : StdSimplex ℝ ι) :
    edist (WithLp.toLp 1 (fun k ↦ (StdSimplex.map g x).weights k))
        (WithLp.toLp 1 (fun k ↦ (StdSimplex.map g y).weights k)) ≤
      edist (WithLp.toLp 1 (fun i ↦ x.weights i))
        (WithLp.toLp 1 (fun i ↦ y.weights i)) := by
  classical
  rw [edist_dist, edist_dist, PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
  refine ENNReal.ofReal_le_ofReal ?_
  change (∑ k : κ, |(StdSimplex.map g x).weights k - (StdSimplex.map g y).weights k|) ≤
    ∑ i : ι, |x.weights i - y.weights i|
  calc
    (∑ k : κ, |(StdSimplex.map g x).weights k - (StdSimplex.map g y).weights k|)
        = ∑ k : κ, |∑ i : ι, (if g i = k then x.weights i - y.weights i else 0)| := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg abs ?_
          simp only [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
            Finset.sum_apply, Finsupp.single_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ ≤ ∑ k : κ, ∑ i : ι, |if g i = k then x.weights i - y.weights i else 0| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, ∑ k : κ, (if g i = k then |x.weights i - y.weights i| else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
            by split_ifs <;> simp
    _ = ∑ i : ι, |x.weights i - y.weights i| := Finset.sum_congr rfl fun i _ ↦ by simp

/-- Face map `f^{n+1}_i : Δ^{n, a} → Δ^{n+1, a}` (`Lem:FaceDegNonExpansive`). -/
def metricFaceMap {n : ℕ} {a : ℝ≥0} (i : Fin (n + 2)) :
    MetricSimplex n a → MetricSimplex (n + 1) a :=
  fun x ↦ ⟨topFaceMap i x.toSimplex⟩

/-- Degeneracy map `s^n_j : Δ^{n+1, a} → Δ^{n, a}` (`Lem:FaceDegNonExpansive`). -/
def metricDegeneracyMap {n : ℕ} {a : ℝ≥0} (j : Fin (n + 1)) :
    MetricSimplex (n + 1) a → MetricSimplex n a :=
  fun x ↦ ⟨topDegeneracyMap j x.toSimplex⟩

/-- `Lem:FaceDegNonExpansive` (1): every face map is an `ℓ₁`-isometry. -/
theorem isometry_metricFaceMap {n : ℕ} {a : ℝ≥0} (i : Fin (n + 2)) :
    Isometry (metricFaceMap (a := a) i) := fun x y ↦ by
  rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
  exact congrArg ((a : ℝ≥0∞) * ·)
    (edist_toPiLpOne_stdSimplexMap_of_injective (Fin.succAbove_right_injective (p := i))
      x.toSimplex y.toSimplex)

/-- `Lem:FaceDegNonExpansive` (1): every face map is non-expansive. -/
theorem lipschitzWith_metricFaceMap {n : ℕ} {a : ℝ≥0} (i : Fin (n + 2)) :
    LipschitzWith 1 (metricFaceMap (a := a) i) :=
  (isometry_metricFaceMap i).lipschitzWith

/-- `Lem:FaceDegNonExpansive` (2): every degeneracy map is non-expansive. -/
theorem lipschitzWith_metricDegeneracyMap {n : ℕ} {a : ℝ≥0} (j : Fin (n + 1)) :
    LipschitzWith 1 (metricDegeneracyMap (a := a) j) :=
  LipschitzWith.of_edist_le fun x y ↦ by
    rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
    exact mul_le_mul' le_rfl
      (edist_toPiLpOne_stdSimplexMap_le (SimplexCategory.σ j).toOrderHom x.toSimplex y.toSimplex)

/-- `‖topFaceMap i x‖_1 = ‖x‖_1 = 1` (`Lem:FaceDegNonExpansive`). -/
theorem norm_toPiLpOne_topFaceMap {n : ℕ} (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 1))) :
    ‖toPiLpOne (topFaceMap i x)‖ = ‖toPiLpOne x‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  simp only [toPiLp_apply, Real.norm_eq_abs,
    fun k ↦ abs_of_nonneg ((topFaceMap i x).weights_nonneg k),
    fun k ↦ abs_of_nonneg (x.weights_nonneg k), StdSimplex.total_of_fintype]

/-- `‖topDegeneracyMap j x‖_1 = ‖x‖_1 = 1` (`Lem:FaceDegNonExpansive`). -/
theorem norm_toPiLpOne_topDegeneracyMap {n : ℕ} (j : Fin (n + 1))
    (x : StdSimplex ℝ (Fin (n + 2))) :
    ‖toPiLpOne (topDegeneracyMap j x)‖ = ‖toPiLpOne x‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  simp only [toPiLp_apply, Real.norm_eq_abs,
    fun k ↦ abs_of_nonneg ((topDegeneracyMap j x).weights_nonneg k),
    fun k ↦ abs_of_nonneg (x.weights_nonneg k), StdSimplex.total_of_fintype]

/-- For arbitrary nonnegative vectors `v : Fin (n + 2) → ℝ`, the degeneracy sum preserves the
`ℓ₁` norm (`Lem:FaceDegNonExpansive`). -/
theorem l1_norm_degeneracy_nonneg {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 2) → ℝ)
    (hv : ∀ a, 0 ≤ v a) :
    (∑ k : Fin (n + 1), |∑ a : Fin (n + 2),
      if (SimplexCategory.σ j).toOrderHom a = k then v a else 0|) =
      ∑ a : Fin (n + 2), |v a| := by
  have hterm : ∀ k : Fin (n + 1),
      |∑ a : Fin (n + 2), if (SimplexCategory.σ j).toOrderHom a = k then v a else 0| =
        ∑ a : Fin (n + 2), if (SimplexCategory.σ j).toOrderHom a = k then |v a| else 0 :=
    fun k ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hv a; exact le_rfl])]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [abs_of_nonneg (hv a)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp

/-- Unlike face maps, degeneracy maps are not distance-preserving for `a > 0`
(testing `(e_{j.castSucc}, e_{j.succ})`). -/
theorem not_isometry_metricDegeneracyMap {n : ℕ} {a : ℝ≥0} (ha : a ≠ 0) (j : Fin (n + 1)) :
    ¬ Isometry (metricDegeneracyMap (a := a) j) := by
  intro hIso
  let x : MetricSimplex (n + 1) a := ⟨StdSimplex.single j.castSucc⟩
  let y : MetricSimplex (n + 1) a := ⟨StdSimplex.single j.succ⟩
  have hsame : metricDegeneracyMap j x = metricDegeneracyMap j y := by
    ext k
    change (StdSimplex.map (SimplexCategory.σ j).toOrderHom
        (StdSimplex.single j.castSucc)).weights k =
      (StdSimplex.map (SimplexCategory.σ j).toOrderHom (StdSimplex.single j.succ)).weights k
    rw [StdSimplex.map_single, StdSimplex.map_single,
      show (SimplexCategory.σ j).toOrderHom j.castSucc = j from
        by rw [degeneracyMap_apply_le le_rfl]; ext; rfl,
      show (SimplexCategory.σ j).toOrderHom j.succ = j from
        by rw [degeneracyMap_apply_gt Fin.castSucc_lt_succ]; ext; simp]
  have hzero : edist x y = 0 := by rw [← hIso.edist_eq x y, hsame, edist_self]
  have hpos : (0 : ℝ≥0∞) < edist x y := by
    rw [metricSimplex_edist_eq_sum]
    refine ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr ha) (lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j.castSucc))).ne'
    simp [x, y, Fin.castSucc_lt_succ.ne]
  exact hpos.ne' hzero

end FaceDegNonExpansive

/-! ## Functor `T`, Properties, Metric Realization, and Quotient Formula -/

section FunctorTAndAdjunction

/-- Simplicial scaling transition `MetricSimplex m a → MetricSimplex n b` for `f : ⦋m⦌ ⟶ ⦋n⦌`
and `b ≤ a` (`Def:T`). -/
def metricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (_hab : b ≤ a) :
    MetricSimplex m a → MetricSimplex n b :=
  fun x ↦ ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩

theorem edist_metricSimplex_le_of_le {n : ℕ} {a b : ℝ≥0} (hab : b ≤ a)
    (x y : StdSimplex ℝ (Fin (n + 1))) :
    edist (MetricSimplex.mk (a := b) x) (MetricSimplex.mk (a := b) y) ≤
      edist (MetricSimplex.mk (a := a) x) (MetricSimplex.mk (a := a) y) := by
  rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr hab) le_rfl

theorem lipschitzWith_metricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : b ≤ a) :
    LipschitzWith 1 (metricSimplexMap f hab) :=
  LipschitzWith.of_edist_le fun x y ↦ by
    rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
    exact mul_le_mul' (ENNReal.coe_le_coe.mpr hab)
      (edist_toPiLpOne_stdSimplexMap_le f.toOrderHom x.toSimplex y.toSimplex)

/-- Non-expansive simplicial scaling map on universe-lifted metric simplices (`Def:T`). -/
def uliftMetricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : b ≤ a) :
    NonExpansiveMap (ULift.{u} (MetricSimplex m a)) (ULift.{u} (MetricSimplex n b)) where
  toFun x := ULift.up (metricSimplexMap f hab x.down)
  lipschitzWith_one' x y := by
    rw [ENNReal.coe_one, one_mul, ULift.edist_up_up, ULift.edist_eq x y]
    simpa only [ENNReal.coe_one, one_mul] using
      (lipschitzWith_metricSimplexMap f hab).edist_le_mul x.down y.down

/-- Non-expansive scale-rescaling map on universe-lifted metric simplices along `b ≤ a`. -/
def uliftMetricSimplexScale {n : ℕ} {a b : ℝ≥0} (hab : b ≤ a) :
    NonExpansiveMap (ULift.{u} (MetricSimplex n a)) (ULift.{u} (MetricSimplex n b)) where
  toFun x := ULift.up ⟨x.down.toSimplex⟩
  lipschitzWith_one' x y := by
    rw [ENNReal.coe_one, one_mul, ULift.edist_up_up, ULift.edist_eq x y]
    exact edist_metricSimplex_le_of_le hab x.down.toSimplex y.down.toSimplex

/-- Functor `T : Δ × NonBot ENNRealᵒᵈ ⥤ EPMetCat` (`Def:T`). -/
def metricSimplexFunctor : SimplexCategory × NonBot ENNRealᵒᵈ ⥤ EPMetCat.{u} where
  obj p := PseudoEMetricCat.of
    (ULift.{u} (MetricSimplex p.1.len (nonBotENNRealDualEquivNNReal p.2)))
  map {p q} φ := PseudoEMetricCat.ofHom
    (uliftMetricSimplexMap φ.1 (nonBotENNRealDualEquivNNReal_le_iff.mp (leOfHom φ.2)))
  map_id p := by
    apply PseudoEMetricCat.hom_ext; intro x; apply ULift.down_injective; apply MetricSimplex.ext
    change StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 p.1)) x.down.toSimplex =
      x.down.toSimplex
    rw [SimplexCategory.id_toOrderHom]; exact x.down.toSimplex.map_id
  map_comp {p q r} φ ψ := by
    apply PseudoEMetricCat.hom_ext; intro x; apply ULift.down_injective; apply MetricSimplex.ext
    change StdSimplex.map (SimplexCategory.Hom.toOrderHom (φ.1 ≫ ψ.1)) x.down.toSimplex =
      StdSimplex.map ψ.1.toOrderHom (StdSimplex.map φ.1.toOrderHom x.down.toSimplex)
    rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]
    exact x.down.toSimplex.map_comp φ.1.toOrderHom ψ.1.toOrderHom

@[simp]
theorem metricSimplexFunctor_map_apply {p q : SimplexCategory × NonBot ENNRealᵒᵈ}
    (φ : p ⟶ q) (x : ULift.{u} (MetricSimplex p.1.len (nonBotENNRealDualEquivNNReal p.2))) :
    metricSimplexFunctor.{u}.map φ x =
      ULift.up (MetricSimplex.mk (StdSimplex.map φ.1.toOrderHom x.down.toSimplex)) := rfl

/-- Condition (1) of `Lemma:TProperties`: `T(id, a ≥ b)` is an epimorphism for all `a ≥ b`. -/
theorem metricSimplexFunctor_isLevelwiseEpi : IsLevelwiseEpi metricSimplexFunctor.{u} := by
  intro n a b h
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  ext y
  let y' : ULift.{u} (MetricSimplex n.len (nonBotENNRealDualEquivNNReal b)) := y
  have hy : metricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)
      (ULift.up (MetricSimplex.mk y'.down.toSimplex)) = y' := by
    apply ULift.down_injective; apply MetricSimplex.ext
    change StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 n)) y'.down.toSimplex =
      y'.down.toSimplex
    rw [SimplexCategory.id_toOrderHom]; exact y'.down.toSimplex.map_id
  have heq := ConcreteCategory.congr_hom hg (ULift.up (MetricSimplex.mk y'.down.toSimplex))
  change g₁ (metricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)
      (ULift.up (MetricSimplex.mk y'.down.toSimplex))) =
    g₂ (metricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)
      (ULift.up (MetricSimplex.mk y'.down.toSimplex))) at heq
  rw [hy] at heq
  exact heq

/-- Condition (2) of `Lemma:TProperties`: compatible families over a cover `a = ⨆ i, c i` glue
uniquely to `T([n], a)`, proved via `IsGLB` / `⨅` without assuming infimum attainment. -/
theorem metricSimplexFunctor_hasUniqueCoverGluing :
    HasUniqueCoverGluing isTotallyConnected_ennreal_dual metricSimplexFunctor.{u} := by
  intro n ι a c hc E f hcomp
  have hne : Nonempty ι := by
    by_contra hEmpty
    exact a.2 (hc.trans (iSup_eq_bot.mpr fun i ↦ False.elim (hEmpty ⟨i⟩)))
  obtain ⟨i₀⟩ := hne
  let mkPt : ∀ b : NonBot ENNRealᵒᵈ, StdSimplex ℝ (Fin (n.len + 1)) →
      metricSimplexFunctor.{u}.obj (n, b) := fun _ x ↦ ULift.up (MetricSimplex.mk x)
  let getSimp : ∀ {b : NonBot ENNRealᵒᵈ}, metricSimplexFunctor.{u}.obj (n, b) →
      StdSimplex ℝ (Fin (n.len + 1)) := fun x ↦ (ULift.down x).toSimplex
  let gFun : metricSimplexFunctor.{u}.obj (n, a) → E :=
    fun x ↦ f i₀ (mkPt (c i₀) (getSimp x))
  have hcompat_pt : ∀ i (x : StdSimplex ℝ (Fin (n.len + 1))),
      f i (mkPt (c i) x) = f i₀ (mkPt (c i₀) x) := fun i x ↦ by
    have h := ConcreteCategory.congr_hom (hcomp i i₀) (mkPt _ x)
    rw [PseudoEMetricCat.comp_apply, PseudoEMetricCat.comp_apply] at h
    change f i (ULift.up (MetricSimplex.mk (StdSimplex.map
        (SimplexCategory.Hom.toOrderHom (𝟙 n)) x))) =
      f i₀ (ULift.up (MetricSimplex.mk (StdSimplex.map
        (SimplexCategory.Hom.toOrderHom (𝟙 n)) x))) at h
    simpa only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, StdSimplex.map_id] using h
  have hinf : (nonBotENNRealDualEquivNNReal a : ℝ≥0∞) =
      ⨅ i, (nonBotENNRealDualEquivNNReal (c i) : ℝ≥0∞) := by
    rw [coe_nonBotENNRealDualEquivNNReal, show OrderDual.ofDual a.1 =
      OrderDual.ofDual (⨆ i, (c i).1) from congrArg OrderDual.ofDual hc, ofDual_iSup]
    exact iInf_congr fun i ↦ (coe_nonBotENNRealDualEquivNNReal (c i)).symm
  have hLip : LipschitzWith 1 gFun := LipschitzWith.of_edist_le fun x y ↦ by
    let d₁ : ℝ≥0∞ := edist (toPiLpOne (getSimp x)) (toPiLpOne (getSimp y))
    have he : edist x y = (nonBotENNRealDualEquivNNReal a : ℝ≥0∞) * d₁ :=
      ulift_metricSimplex_edist_eq (a := nonBotENNRealDualEquivNNReal a) x y
    have hbound : ∀ i : ι, edist (gFun x) (gFun y) ≤
        (nonBotENNRealDualEquivNNReal (c i) : ℝ≥0∞) * d₁ := fun i ↦ by
      change edist (f i₀ (mkPt (c i₀) (getSimp x))) (f i₀ (mkPt (c i₀) (getSimp y))) ≤ _
      rw [← hcompat_pt i (getSimp x), ← hcompat_pt i (getSimp y)]
      exact (f i).hom.edist_le (mkPt (c i) (getSimp x)) (mkPt (c i) (getSimp y))
    rcases eq_or_ne d₁ 0 with hd0 | hd0
    · have h0 := hbound i₀; rw [hd0, mul_zero] at h0
      rw [he]; exact h0.trans zero_le
    · have hd_top : d₁ ≠ ⊤ := by simp [d₁]
      have hdiv : edist (gFun x) (gFun y) / d₁ ≤ (nonBotENNRealDualEquivNNReal a : ℝ≥0∞) := by
        rw [hinf]
        exact le_iInf fun i ↦ ENNReal.div_le_of_le_mul' (by rw [mul_comm]; exact hbound i)
      rw [he]
      calc edist (gFun x) (gFun y)
          = (edist (gFun x) (gFun y) / d₁) * d₁ := (ENNReal.div_mul_cancel hd0 hd_top).symm
        _ ≤ (nonBotENNRealDualEquivNNReal a : ℝ≥0∞) * d₁ := mul_le_mul' hdiv le_rfl
  refine ⟨PseudoEMetricCat.ofHom ⟨gFun, hLip⟩, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
  · apply PseudoEMetricCat.hom_ext; intro x
    change f i₀ (mkPt (c i₀) (StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 n))
      x.down.toSimplex)) = f i x
    rw [SimplexCategory.id_toOrderHom, OrderHom.id_coe, StdSimplex.map_id]
    exact (hcompat_pt i (getSimp x)).symm
  · apply PseudoEMetricCat.hom_ext; intro x
    have h := ConcreteCategory.congr_hom (hg' i₀) (mkPt (c i₀) (getSimp x))
    rw [PseudoEMetricCat.comp_apply] at h
    change g' (ULift.up (MetricSimplex.mk (StdSimplex.map
        (SimplexCategory.Hom.toOrderHom (𝟙 n)) (getSimp x)))) = gFun x at h
    rw [SimplexCategory.id_toOrderHom, OrderHom.id_coe, StdSimplex.map_id] at h
    exact h

/-- Pointwise left Kan extension existence for `metricSimplexFunctor` along
`usvalYonedaNoBot`. -/
theorem hasPointwiseLeftKanExtension_metricSimplex :
    (usvalYonedaNoBot.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).HasPointwiseLeftKanExtension metricSimplexFunctor.{u} :=
  hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasCoproducts.{0, 0, u + 1, u}
    isTotallyConnected_ennreal_dual metricSimplexFunctor.{u}

/-- Bottomless metric realization `MetRe_* : SNSetNoBotCat ⥤ EPMetCat` (`Def:MetRe`). -/
def metricRealizationNoBot : SNSetNoBotCat.{u} ⥤ EPMetCat.{u} :=
  @simplicialLanNoBot ENNRealᵒᵈ _ isTotallyConnected_ennreal_dual EPMetCat.{u} _
    metricSimplexFunctor.{u} hasPointwiseLeftKanExtension_metricSimplex.{u}

/-- Bottomless singular nerve `Sing_* : EPMetCat ⥤ SNSetNoBotCat` (`Def:MetRe`). -/
def singularNerveNoBot : EPMetCat.{u} ⥤ SNSetNoBotCat.{u} :=
  simplicialNerveNoBot.{0, 0, u + 1, u} isTotallyConnected_ennreal_dual metricSimplexFunctor.{u}
    metricSimplexFunctor_isLevelwiseEpi metricSimplexFunctor_hasUniqueCoverGluing

/-- Bottomless adjunction `MetRe_* ⊣ Sing_*` (`Def:MetRe`). -/
def metricRealizationNoBotAdj : metricRealizationNoBot.{u} ⊣ singularNerveNoBot.{u} :=
  @simplicialKanAdjunctionNoBot ENNRealᵒᵈ _ isTotallyConnected_ennreal_dual EPMetCat.{u} _
    metricSimplexFunctor.{u} metricSimplexFunctor_isLevelwiseEpi
    metricSimplexFunctor_hasUniqueCoverGluing hasPointwiseLeftKanExtension_metricSimplex.{u}

/-- Metric realization `MetRe : SNSetCat ⥤ EPMetCat` (`Def:MetRe`). -/
def metricRealization : SNSetCat.{u} ⥤ EPMetCat.{u} :=
  @simplicialLan ENNRealᵒᵈ _ isTotallyConnected_ennreal_dual EPMetCat.{u} _
    metricSimplexFunctor.{u} hasPointwiseLeftKanExtension_metricSimplex.{u}

/-- Singular nerve `Sing : EPMetCat ⥤ SNSetCat` (`Def:MetRe`). -/
def singularNerve : EPMetCat.{u} ⥤ SNSetCat.{u} :=
  simplicialNerve.{0, 0, u + 1, u} isTotallyConnected_ennreal_dual metricSimplexFunctor.{u}
    metricSimplexFunctor_isLevelwiseEpi metricSimplexFunctor_hasUniqueCoverGluing

/-- Adjunction `MetRe ⊣ Sing` (`Def:MetRe`). -/
def metricRealizationAdj : metricRealization.{u} ⊣ singularNerve.{u} :=
  let _ := hasPointwiseLeftKanExtension_metricSimplex.{u}
  simplicialKanAdjunction.{0, 0, u + 1, u} isTotallyConnected_ennreal_dual
    metricSimplexFunctor.{u} metricSimplexFunctor_isLevelwiseEpi
    metricSimplexFunctor_hasUniqueCoverGluing

/-- `metricRealization` is a left Kan extension of `metricSimplexFunctor` along
`usvalYoneda` (`Def:MetRe`). -/
theorem metricRealization_isLeftKanExtension :
    metricRealization.{u}.IsLeftKanExtension
      (@simplicialLanUnit ENNRealᵒᵈ _ isTotallyConnected_ennreal_dual EPMetCat.{u} _
        metricSimplexFunctor.{u} hasPointwiseLeftKanExtension_metricSimplex.{u}) :=
  @isLeftKanExtension_simplicialLan ENNRealᵒᵈ _ isTotallyConnected_ennreal_dual EPMetCat.{u} _
    metricSimplexFunctor.{u} hasPointwiseLeftKanExtension_metricSimplex.{u}

end FunctorTAndAdjunction

/-! ## Explicit Quotient and Coequalizer Model (`Prop:MetRe`) -/

section MetricRealizationQuotient

/-- Index `(n, a, s)` for the coproduct model of `MetRe(S)` (`Prop:MetRe`). -/
abbrev MetReIndex (S : SNSetCat.{u}) : Type u :=
  Σ (n : ℕ) (a : ℝ≥0), S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1))

/-- Fiber summand `ULift (MetricSimplex q.1 q.2.1)` for `MetRe(S)` (`Prop:MetRe`). -/
abbrev MetReSummand (S : SNSetCat.{u}) (q : MetReIndex S) : Type u :=
  ULift.{u} (MetricSimplex q.1 q.2.1)

/-- Disjoint union `∐_{n, a, s} Δ^{n, a}` before quotienting (`Prop:MetRe`). -/
abbrev MetRePre (S : SNSetCat.{u}) : Type u :=
  SigmaPseudoEMetric (MetReSummand S)

/-- Order morphism in `ENNRealᵒᵈ` induced by `a ≤ b` in `ℝ≥0`. -/
abbrev dualHomOfLE {a b : ℝ≥0} (h : a ≤ b) :
    (nonBotENNRealDualEquivNNReal.symm b).1 ⟶ (nonBotENNRealDualEquivNNReal.symm a).1 :=
  homOfLE (ENNReal.coe_le_coe.mpr h)

/-- Generating relation `ι_{m, b, S(f, b ≥ a)(s)}(x) ~ ι_{n, a, s}(T(f, b ≥ a)(x))`
(`Prop:MetRe`). -/
inductive MetReRel (S : SNSetCat.{u}) : MetRePre S → MetRePre S → Prop where
  | rel {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : a ≤ b)
      (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
      (x : MetricSimplex m b) :
      MetReRel S
        (SigmaPseudoEMetric.mk
          ⟨m, b, S.obj.map (f ×ₘ dualHomOfLE hab).op s⟩ (ULift.up x))
        (SigmaPseudoEMetric.mk ⟨n, a, s⟩
          (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩))

/-- Equivalence relation generated by `MetReRel S` (`Prop:MetRe`). -/
def metReSetoid (S : SNSetCat.{u}) : Setoid (MetRePre S) :=
  Relation.EqvGen.setoid (MetReRel S)

/-- Explicit quotient extended pseudometric space `(∐ Δ^{n, a}) / ~` (`Prop:MetRe`). -/
abbrev MetReQuotient (S : SNSetCat.{u}) : Type u :=
  QuotPseudoEMetric (metReSetoid S)

/-- `MetReQuotient S` as an object of `EPMetCat.{u}` (`Prop:MetRe`). -/
def metReQuotientObj (S : SNSetCat.{u}) : EPMetCat.{u} :=
  PseudoEMetricCat.of (MetReQuotient S)

/-- Canonical class `[ι_{n, a, s}(x)]` in `MetReQuotient S` (`Prop:MetRe`). -/
def metReMk (S : SNSetCat.{u}) (n : ℕ) (a : ℝ≥0)
    (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
    (x : MetricSimplex n a) : MetReQuotient S :=
  QuotPseudoEMetric.mk (metReSetoid S) (SigmaPseudoEMetric.mk ⟨n, a, s⟩ (ULift.up x))

theorem metReMk_rel (S : SNSetCat.{u}) {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : a ≤ b)
    (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
    (x : MetricSimplex m b) :
    metReMk S m b (S.obj.map (f ×ₘ dualHomOfLE hab).op s) x =
      metReMk S n a s ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩ :=
  QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _ (MetReRel.rel f hab s x))

theorem metReLift_sound {S : SNSetCat.{u}} {β : Sort*} (g : MetRePre S → β)
    (hg : ∀ {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : a ≤ b)
      (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
      (x : MetricSimplex m b),
      g (SigmaPseudoEMetric.mk ⟨m, b, S.obj.map (f ×ₘ dualHomOfLE hab).op s⟩ (ULift.up x)) =
        g (SigmaPseudoEMetric.mk ⟨n, a, s⟩
          (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩)))
    {p q : MetRePre S} (hpq : (metReSetoid S).r p q) : g p = g q := by
  induction hpq with
  | rel _ _ h => cases h with | rel f hab s x => exact hg f hab s x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Non-expansive map `MetReQuotient S ⟶ MetReQuotient S'` induced by `α : S ⟶ S'`
(`Prop:MetRe`). -/
def metReQuotientMap {S S' : SNSetCat.{u}} (α : S ⟶ S') :
    metReQuotientObj S ⟶ metReQuotientObj S' :=
  let pre : NonExpansiveMap (MetRePre S) (MetReQuotient S') :=
    QuotPseudoEMetric.compMk (metReSetoid S')
      (SigmaPseudoEMetric.descMap fun q ↦
        SigmaPseudoEMetric.mkMap (MetReSummand S') ⟨q.1, q.2.1,
          α.hom.app (op (⦋q.1⦌, (nonBotENNRealDualEquivNNReal.symm q.2.1).1)) q.2.2⟩)
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    metReLift_sound pre (fun {m n a b} f hab s x ↦ by
      have hnat : α.hom.app _ (S.obj.map (f ×ₘ dualHomOfLE hab).op s) =
          S'.obj.map (f ×ₘ dualHomOfLE hab).op (α.hom.app _ s) :=
        ConcreteCategory.congr_hom (α.hom.naturality (f ×ₘ dualHomOfLE hab).op) s
      change metReMk S' m b (α.hom.app _ (S.obj.map (f ×ₘ dualHomOfLE hab).op s)) x =
        metReMk S' n a (α.hom.app _ s) ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩
      rw [hnat]; exact metReMk_rel S' f hab (α.hom.app _ s) x) hpq

@[simp]
theorem metReQuotientMap_metReMk {S S' : SNSetCat.{u}} (α : S ⟶ S') (n : ℕ) (a : ℝ≥0)
    (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
    (x : MetricSimplex n a) :
    metReQuotientMap α (metReMk S n a s x) =
      metReMk S' n a (α.hom.app (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)) s) x :=
  rfl

/-- Explicit quotient functor `SNSetCat.{u} ⥤ EPMetCat.{u}` (`Prop:MetRe`). -/
def metReQuotientFunctor : SNSetCat.{u} ⥤ EPMetCat.{u} where
  obj := metReQuotientObj
  map := metReQuotientMap
  map_id S := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, s⟩; cases x with | up x => rfl
  map_comp α β := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, s⟩; cases x with | up x => rfl

/-- Index for the coequalizer domain in `Prop:MetRe`. -/
structure MetReCoeqIndex (S : SNSetCat.{u}) : Type u where
  /-- Source simplex dimension. -/
  m : ℕ
  /-- Target simplex dimension. -/
  n : ℕ
  /-- Target scale. -/
  a : ℝ≥0
  /-- Source scale. -/
  b : ℝ≥0
  /-- Simplicial morphism. -/
  f : ⦋m⦌ ⟶ ⦋n⦌
  /-- Scale inequality `a ≤ b` (`b ≥ a`). -/
  hab : a ≤ b
  /-- Section in `S([n], a)`. -/
  s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1))

/-- Coequalizer domain space `∐_{(f, b ≥ a), s} Δ^{m, b}` (`Prop:MetRe`). -/
abbrev MetReCoeqDom (S : SNSetCat.{u}) : Type u :=
  SigmaPseudoEMetric (fun p : MetReCoeqIndex S ↦ ULift.{u} (MetricSimplex p.m p.b))

/-- Left parallel morphism `ι_{n, a, s} ∘ T(f, b ≥ a)` (`Prop:MetRe`). -/
def metReCoeqLeft (S : SNSetCat.{u}) :
    PseudoEMetricCat.of (MetReCoeqDom S) ⟶ PseudoEMetricCat.of (MetRePre S) :=
  PseudoEMetricCat.ofHom <| SigmaPseudoEMetric.descMap fun p ↦
    (SigmaPseudoEMetric.mkMap (MetReSummand S) ⟨p.n, p.a, p.s⟩).comp
      (uliftMetricSimplexMap p.f p.hab)

/-- Right parallel morphism `ι_{m, b, S(f, b ≥ a)(s)}` (`Prop:MetRe`). -/
def metReCoeqRight (S : SNSetCat.{u}) :
    PseudoEMetricCat.of (MetReCoeqDom S) ⟶ PseudoEMetricCat.of (MetRePre S) :=
  PseudoEMetricCat.ofHom <| SigmaPseudoEMetric.descMap fun p ↦
    SigmaPseudoEMetric.mkMap (MetReSummand S)
      ⟨p.m, p.b, S.obj.map (p.f ×ₘ dualHomOfLE p.hab).op p.s⟩

/-- Coequalizer cofork exhibiting `metReQuotientObj S` (`Prop:MetRe`). -/
def metReCoeqFork (S : SNSetCat.{u}) : Cofork (metReCoeqLeft S) (metReCoeqRight S) :=
  Cofork.ofπ (PseudoEMetricCat.ofHom (QuotPseudoEMetric.mkMap (metReSetoid S))) (by
    ext p; induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨m, n, a, b, f, hab, s⟩; cases x with | up x =>
    change metReMk S n a s ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩ =
      metReMk S m b (S.obj.map (f ×ₘ dualHomOfLE hab).op s) x
    exact (metReMk_rel S f hab s x).symm)

/-- `metReCoeqFork S` is a colimit cofork in `EPMetCat.{u}` (`Prop:MetRe`). -/
def isColimitMetReCoeqFork (S : SNSetCat.{u}) : IsColimit (metReCoeqFork S) :=
  Cofork.IsColimit.mk (metReCoeqFork S)
    (fun c ↦ PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap c.π.hom fun _ _ hpq ↦
      metReLift_sound c.π.hom (fun {m n a b} f hab s x ↦ by
        have hc := congrArg (fun k : PseudoEMetricCat.of (MetReCoeqDom S) ⟶ c.pt ↦
          k (SigmaPseudoEMetric.mk ⟨m, n, a, b, f, hab, s⟩ (ULift.up x))) c.condition
        rw [PseudoEMetricCat.comp_apply, PseudoEMetricCat.comp_apply] at hc
        dsimp [metReCoeqLeft, metReCoeqRight, uliftMetricSimplexMap, metricSimplexMap] at hc
        exact hc.symm) hpq)
    (fun c ↦ by
      ext p; induction p using SigmaPseudoEMetric.induction with | h i x =>
      rcases i with ⟨n, a, s⟩; cases x with | up x => rfl)
    (fun c m hm ↦ by
      ext q; induction q using QuotPseudoEMetric.ind with | h p =>
      induction p using SigmaPseudoEMetric.induction with | h i x =>
      rcases i with ⟨n, a, s⟩; cases x with | up x =>
      exact congrArg (fun k : PseudoEMetricCat.of (MetRePre S) ⟶ c.pt ↦
        k (SigmaPseudoEMetric.mk ⟨n, a, s⟩ (ULift.up x))) hm)

/-- Transport a section of `S` at `(N, A.1)` to
`(⦋N.len⦌, toDual (nonBotENNRealDualEquivNNReal A))`. -/
def liftSToIndex (S : SNSetCat.{u}) (N : SimplexCategory) (A : NonBot ENNRealᵒᵈ)
    (s : S.obj.obj (op (N, A.1))) :
    S.obj.obj (op (⦋N.len⦌, (nonBotENNRealDualEquivNNReal.symm
      (nonBotENNRealDualEquivNNReal A)).1)) :=
  S.obj.map (𝟙 N ×ₘ eqToHom
    (congrArg Subtype.val (nonBotENNRealDualEquivNNReal.symm_apply_apply A))).op s

private lemma liftSToIndex_natural (S : SNSetCat.{u}) {N₁ N₂ : SimplexCategory}
    {A₁ A₂ : NonBot ENNRealᵒᵈ} (f : N₂ ⟶ N₁) (hA : A₂ ≤ A₁)
    (s : S.obj.obj (op (N₁, A₁.1))) :
    liftSToIndex S N₂ A₂ (S.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hA)).op s) =
      S.obj.map (f ×ₘ dualHomOfLE (nonBotENNRealDualEquivNNReal_le_iff.mp hA)).op
        (liftSToIndex S N₁ A₁ s) := by
  dsimp [liftSToIndex]
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  congr 2

/-- Hom-set equivalence against `singularNerveNoBot.obj E` (`Prop:MetRe`). -/
def metReQuotientHomEquivNoBot (S : SNSetCat.{u}) (E : EPMetCat.{u}) :
    (metReQuotientObj S ⟶ E) ≃
      (snsetEquivSNSetNoBot.{u}.functor.obj S ⟶ singularNerveNoBot.{u}.obj E) where
  toFun g := ObjectProperty.homMk
    { app := fun p ↦ ↾fun (s : S.obj.obj (op (p.unop.1, p.unop.2.1))) ↦
        ULift.up <| PseudoEMetricCat.ofHom
          { toFun := fun (x : ULift.{u} (MetricSimplex p.unop.1.len
                (nonBotENNRealDualEquivNNReal p.unop.2))) ↦
              g (metReMk S p.unop.1.len (nonBotENNRealDualEquivNNReal p.unop.2)
                (liftSToIndex S p.unop.1 p.unop.2 s) x.down)
            lipschitzWith_one' := fun x y ↦ by
              rw [ENNReal.coe_one, one_mul]
              refine (g.hom.edist_le _ _).trans
                ((QuotPseudoEMetric.edist_mk_le (metReSetoid S) _ _).trans_eq ?_)
              rw [sigmaPseudoEMetric_edist_same, ULift.edist_up_up] }
      naturality := fun {p q} φ ↦ by
        ext (s : S.obj.obj (op (p.unop.1, p.unop.2.1)))
        apply ULift.down_injective; apply PseudoEMetricCat.hom_ext
        intro (x : ULift.{u} (MetricSimplex q.unop.1.len (nonBotENNRealDualEquivNNReal q.unop.2)))
        let N₁ := p.unop.1; let A₁ := p.unop.2; let N₂ := q.unop.1; let A₂ := q.unop.2
        have hab := nonBotENNRealDualEquivNNReal_le_iff.mp (leOfHom φ.unop.2)
        have hφ : φ = (φ.unop.1 ×ₘ homOfLE (leOfHom φ.unop.2)).op :=
          Quiver.Hom.unop_inj (Prod.hom_ext rfl (Subsingleton.elim _ _))
        change g (metReMk S N₂.len (nonBotENNRealDualEquivNNReal A₂)
            (liftSToIndex S N₂ A₂
              (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map φ) s)) x.down) =
          g (metReMk S N₁.len (nonBotENNRealDualEquivNNReal A₁) (liftSToIndex S N₁ A₁ s)
            (metricSimplexFunctor.{u}.map φ.unop x).down)
        have hs : ((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map φ) s =
            S.obj.map (φ.unop.1 ×ₘ homOfLE (Subtype.coe_le_coe.mpr (leOfHom φ.unop.2))).op s := by
          rw [hφ]
          exact ConcreteCategory.congr_hom
            (usvalEquivUSValNoBot_functor_obj_map ENNRealᵒᵈ S φ.unop.1 (leOfHom φ.unop.2)) s
        rw [hs, metricSimplexFunctor_map_apply,
          liftSToIndex_natural S φ.unop.1 (leOfHom φ.unop.2) s,
          metReMk_rel S φ.unop.1 hab _ x.down] }
  invFun φ :=
    let getMor : ∀ (n : ℕ) (a : ℝ≥0),
        S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)) →
        (metricSimplexFunctor.{u}.obj (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a) ⟶ E) :=
      fun n a s ↦ ULift.down (φ.hom.app (op (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a)) s)
    let f₀Map : NonExpansiveMap (MetRePre S) E := SigmaPseudoEMetric.descMap fun q ↦
      (getMor q.1 q.2.1 q.2.2).hom.comp
        (uliftMetricSimplexScale (n := q.1) (a := q.2.1)
          (b := nonBotENNRealDualEquivNNReal (nonBotENNRealDualEquivNNReal.symm q.2.1))
          (nonBotENNRealDualEquivNNReal.apply_symm_apply q.2.1).le)
    PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap f₀Map fun _ _ hpq ↦
      metReLift_sound (fun p ↦ f₀Map p) (fun {m n a b} f hab s x ↦ by
        let A : NonBot ENNRealᵒᵈ := nonBotENNRealDualEquivNNReal.symm a
        let B : NonBot ENNRealᵒᵈ := nonBotENNRealDualEquivNNReal.symm b
        have hBA : B ≤ A := nonBotENNRealDualEquivNNReal_le_iff.mpr (by
          dsimp [A, B]; rwa [nonBotENNRealDualEquivNNReal.apply_symm_apply a,
            nonBotENNRealDualEquivNNReal.apply_symm_apply b])
        have hnat := ConcreteCategory.congr_hom (φ.hom.naturality (f ×ₘ homOfLE hBA).op) s
        let x₀ : ULift.{u} (MetricSimplex m (nonBotENNRealDualEquivNNReal B)) :=
          ULift.up ⟨x.toSimplex⟩
        have hdown := congrArg (fun (k : (singularNerveNoBot.{u}.obj E).obj.obj (op (⦋m⦌, B))) ↦
          (ULift.down k : metricSimplexFunctor.{u}.obj (⦋m⦌, B) ⟶ E) x₀) hnat
        change (ULift.down (φ.hom.app (op (⦋m⦌, B))
            (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map (f ×ₘ homOfLE hBA).op) s)) :
            metricSimplexFunctor.{u}.obj (⦋m⦌, B) ⟶ E) x₀ =
          (ULift.down (φ.hom.app (op (⦋n⦌, A)) s) :
            metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ E)
            (metricSimplexFunctor.{u}.map (f ×ₘ homOfLE hBA) x₀) at hdown
        have harg : (φ.hom.app (op (⦋m⦌, B)))
            (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map (f ×ₘ homOfLE hBA).op) s) =
          (φ.hom.app (op (⦋m⦌, B)))
            (S.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hBA)).op s) :=
          congrArg (φ.hom.app (op (⦋m⦌, B)))
            (ConcreteCategory.congr_hom
              (usvalEquivUSValNoBot_functor_obj_map ENNRealᵒᵈ S f hBA) s)
        have hleft :
            (ULift.down (φ.hom.app (op (⦋m⦌, B))
              (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map (f ×ₘ homOfLE hBA).op) s)) :
              metricSimplexFunctor.{u}.obj (⦋m⦌, B) ⟶ E) x₀ =
            (ULift.down (φ.hom.app (op (⦋m⦌, B))
              (S.obj.map (f ×ₘ dualHomOfLE hab).op s)) :
              metricSimplexFunctor.{u}.obj (⦋m⦌, B) ⟶ E) x₀ :=
          congrArg (fun k ↦ (ULift.down k :
            metricSimplexFunctor.{u}.obj (⦋m⦌, B) ⟶ E) x₀) harg
        rw [hleft, metricSimplexFunctor_map_apply] at hdown
        change f₀Map (SigmaPseudoEMetric.mk ⟨m, b, S.obj.map (f ×ₘ dualHomOfLE hab).op s⟩
            (ULift.up x)) =
          f₀Map (SigmaPseudoEMetric.mk ⟨n, a, s⟩
            (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩))
        dsimp [f₀Map, getMor, uliftMetricSimplexScale]
        exact hdown) hpq
  left_inv g := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, s⟩; cases x with | up x =>
    let A : NonBot ENNRealᵒᵈ := nonBotENNRealDualEquivNNReal.symm a
    have ha : nonBotENNRealDualEquivNNReal A = a :=
      nonBotENNRealDualEquivNNReal.apply_symm_apply a
    have hrel :
        metReMk S n (nonBotENNRealDualEquivNNReal A) (liftSToIndex S ⦋n⦌ A s) ⟨x.toSimplex⟩ =
          metReMk S n a s x := by
      have hs : liftSToIndex S ⦋n⦌ A s =
          S.obj.map (𝟙 ⦋n⦌ ×ₘ dualHomOfLE ha.symm.le).op s := by
        dsimp [liftSToIndex]; congr 2
      have hmap : (⟨StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 ⦋n⦌)) x.toSimplex⟩ :
          MetricSimplex n a) = x :=
        MetricSimplex.ext (by rw [SimplexCategory.id_toOrderHom]; exact x.toSimplex.map_id)
      have hrel0 := metReMk_rel S (𝟙 ⦋n⦌) ha.symm.le s
        (⟨x.toSimplex⟩ : MetricSimplex n (nonBotENNRealDualEquivNNReal A))
      rw [← hs] at hrel0
      exact hrel0.trans (congrArg (metReMk S n a s) hmap)
    change g (metReMk S n (nonBotENNRealDualEquivNNReal A) (liftSToIndex S ⦋n⦌ A s)
      ⟨x.toSimplex⟩) = g (metReMk S n a s x)
    rw [hrel]
  right_inv φ := by
    apply ObjectProperty.hom_ext; ext p (s : S.obj.obj (op (p.unop.1, p.unop.2.1)))
    rcases p with ⟨⟨N, A⟩⟩
    apply ULift.down_injective; apply PseudoEMetricCat.hom_ext
    intro (x : ULift.{u} (MetricSimplex N.len (nonBotENNRealDualEquivNNReal A)))
    let B : NonBot ENNRealᵒᵈ := nonBotENNRealDualEquivNNReal.symm (nonBotENNRealDualEquivNNReal A)
    have hBA : B = A := nonBotENNRealDualEquivNNReal.symm_apply_apply A
    have hnat := ConcreteCategory.congr_hom (φ.hom.naturality (𝟙 N ×ₘ homOfLE hBA.le).op) s
    let x₀ : ULift.{u} (MetricSimplex N.len (nonBotENNRealDualEquivNNReal B)) :=
      ULift.up ⟨x.down.toSimplex⟩
    have hdown := congrArg (fun (k : (singularNerveNoBot.{u}.obj E).obj.obj (op (⦋N.len⦌, B))) ↦
      (ULift.down k : metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀) hnat
    have hL_eq : ((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map (𝟙 N ×ₘ homOfLE hBA.le).op ≫
        φ.hom.app (op (N, B))) s =
        φ.hom.app (op (⦋N.len⦌, B)) (liftSToIndex S N A s) := by
      change φ.hom.app (op (⦋N.len⦌, B))
          (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map
            (𝟙 N ×ₘ homOfLE hBA.le).op) s) = _
      exact congrArg (φ.hom.app (op (⦋N.len⦌, B)))
        (ConcreteCategory.congr_hom
          (usvalEquivUSValNoBot_functor_obj_map ENNRealᵒᵈ S (𝟙 N) hBA.le) s)
    have hx : metricSimplexFunctor.{u}.map (𝟙 N ×ₘ homOfLE hBA.le) x₀ = x := by
      rw [metricSimplexFunctor_map_apply]
      apply ULift.down_injective; apply MetricSimplex.ext
      rw [SimplexCategory.id_toOrderHom]; exact x.down.toSimplex.map_id
    have hR_eq : (ULift.down (((φ.hom.app (op (N, A)) ≫
        (singularNerveNoBot.{u}.obj E).obj.map (𝟙 N ×ₘ homOfLE hBA.le).op)) s) :
        metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀ =
        (ULift.down (φ.hom.app (op (N, A)) s) :
        metricSimplexFunctor.{u}.obj (N, A) ⟶ E) x := by
      change (ULift.down (φ.hom.app (op (N, A)) s) :
          metricSimplexFunctor.{u}.obj (N, A) ⟶ E)
          (metricSimplexFunctor.{u}.map (𝟙 N ×ₘ homOfLE hBA.le) x₀) = _
      exact congrArg (ULift.down (φ.hom.app (op (N, A)) s) :
        metricSimplexFunctor.{u}.obj (N, A) ⟶ E) hx
    have hL_down : (ULift.down (φ.hom.app (op (⦋N.len⦌, B)) (liftSToIndex S N A s)) :
        metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀ =
        (ULift.down (((snsetEquivSNSetNoBot.{u}.functor.obj S).obj.map
          (𝟙 N ×ₘ homOfLE hBA.le).op ≫ φ.hom.app (op (N, B))) s) :
          metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀ :=
      (congrArg (fun k ↦ (ULift.down k :
        metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀) hL_eq).symm
    change (ULift.down (φ.hom.app (op (⦋N.len⦌, B)) (liftSToIndex S N A s)) :
        metricSimplexFunctor.{u}.obj (⦋N.len⦌, B) ⟶ E) x₀ =
      (ULift.down (φ.hom.app (op (N, A)) s) :
        metricSimplexFunctor.{u}.obj (N, A) ⟶ E) x
    exact hL_down.trans (hdown.trans hR_eq)

/-- Hom-set equivalence `(metReQuotientObj S ⟶ E) ≃ (S ⟶ singularNerve.obj E)` (`Prop:MetRe`). -/
def metReQuotientHomEquiv (S : SNSetCat.{u}) (E : EPMetCat.{u}) :
    (metReQuotientObj S ⟶ E) ≃ (S ⟶ singularNerve.{u}.obj E) :=
  (metReQuotientHomEquivNoBot S E).trans
    (snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S (singularNerveNoBot.{u}.obj E))

private lemma metReQuotientHomEquivNoBot_naturality_right (S : SNSetCat.{u})
    {E₁ E₂ : EPMetCat.{u}} (g : metReQuotientObj S ⟶ E₁) (e : E₁ ⟶ E₂) :
    metReQuotientHomEquivNoBot S E₂ (g ≫ e) =
      metReQuotientHomEquivNoBot S E₁ g ≫ singularNerveNoBot.{u}.map e := by
  apply ObjectProperty.hom_ext; ext p s
  apply ULift.down_injective; apply PseudoEMetricCat.hom_ext
  intro (x : ULift.{u} (MetricSimplex p.unop.1.len (nonBotENNRealDualEquivNNReal p.unop.2)))
  rfl

/-- Adjunction `metReQuotientFunctor ⊣ singularNerve` (`Prop:MetRe`). -/
def metReQuotientAdj : metReQuotientFunctor.{u} ⊣ singularNerve.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := metReQuotientHomEquiv
      homEquiv_naturality_left_symm := fun {S₁ S₂ E} α φ ↦ by
        let e₁ := snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S₁ (singularNerveNoBot.{u}.obj E)
        let e₂ := snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S₂ (singularNerveNoBot.{u}.obj E)
        change (metReQuotientHomEquivNoBot S₁ E).symm (e₁.symm (α ≫ φ)) =
          metReQuotientFunctor.map α ≫ (metReQuotientHomEquivNoBot S₂ E).symm (e₂.symm φ)
        rw [show e₁.symm (α ≫ φ) = snsetEquivSNSetNoBot.{u}.functor.map α ≫ e₂.symm φ from
          Adjunction.homEquiv_naturality_left_symm snsetEquivSNSetNoBot.{u}.toAdjunction α φ]
        ext q; induction q using QuotPseudoEMetric.ind with | h p =>
        induction p using SigmaPseudoEMetric.induction with | h i x =>
        rcases i with ⟨n, a, s⟩
        change (ULift.down ((snsetEquivSNSetNoBot.{u}.functor.map α ≫ e₂.symm φ).hom.app
            (op (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a)) s) :
            metricSimplexFunctor.{u}.obj (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a) ⟶ E)
            (ULift.up ⟨x.down.toSimplex⟩) =
          (ULift.down ((e₂.symm φ).hom.app
            (op (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a))
            (α.hom.app (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)) s)) :
            metricSimplexFunctor.{u}.obj (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a) ⟶ E)
            (ULift.up ⟨x.down.toSimplex⟩)
        have hcomp : ((snsetEquivSNSetNoBot.{u}.functor.map α ≫ e₂.symm φ).hom.app
            (op (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a))) s =
            (e₂.symm φ).hom.app (op (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a))
              (α.hom.app (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)) s) := rfl
        exact congrArg (fun k ↦ (ULift.down k :
          metricSimplexFunctor.{u}.obj (⦋n⦌, nonBotENNRealDualEquivNNReal.symm a) ⟶ E)
          (ULift.up ⟨x.down.toSimplex⟩)) hcomp
      homEquiv_naturality_right := fun {S E₁ E₂} g e ↦ by
        change (snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S (singularNerveNoBot.{u}.obj E₂))
            (metReQuotientHomEquivNoBot S E₂ (g ≫ e)) =
          (snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S (singularNerveNoBot.{u}.obj E₁))
              (metReQuotientHomEquivNoBot S E₁ g) ≫
            snsetEquivSNSetNoBot.{u}.inverse.map (singularNerveNoBot.{u}.map e)
        rw [metReQuotientHomEquivNoBot_naturality_right S g e]
        exact Adjunction.homEquiv_naturality_right
          snsetEquivSNSetNoBot.{u}.toAdjunction _ (singularNerveNoBot.{u}.map e) }

/-- Natural isomorphism `metricRealization ≅ metReQuotientFunctor` (`Prop:MetRe`). -/
def metricRealizationNatIsoQuotient : metricRealization.{u} ≅ metReQuotientFunctor.{u} :=
  Adjunction.leftAdjointUniq metricRealizationAdj.{u} metReQuotientAdj.{u}

/-- Explicit quotient isomorphism `metricRealization.obj S ≅ metReQuotientObj S`
(`Prop:MetRe`). -/
def metricRealizationIsoMetReQuotient (S : SNSetCat.{u}) :
    metricRealization.{u}.obj S ≅ metReQuotientObj S :=
  metricRealizationNatIsoQuotient.app S

/-- Naturality of `metricRealizationIsoMetReQuotient` on morphisms (`Prop:MetRe`). -/
theorem metricRealization_map_naturality_quotient {S S' : SNSetCat.{u}} (α : S ⟶ S') :
    metricRealization.{u}.map α ≫ (metricRealizationIsoMetReQuotient S').hom =
      (metricRealizationIsoMetReQuotient S).hom ≫ metReQuotientMap α :=
  metricRealizationNatIsoQuotient.hom.naturality α

private lemma trans_trans_congrRight_counit_app_eqToHom {C D ℐ E₁ E₂ : Type*}
    [Category C] [Category D] [Category ℐ] [Category E₁] [Category E₂]
    (e₁ : C ≌ D) (e₂ : D ≌ (ℐ ⥤ E₁)) (e₃ : E₁ ≌ E₂)
    {h₁ : e₁.inverse ⋙ e₁.functor = 𝟭 D} (he₁ : e₁.counit = eqToHom h₁)
    {h₂ : e₂.inverse ⋙ e₂.functor = 𝟭 (ℐ ⥤ E₁)} (he₂ : e₂.counitIso = eqToIso h₂)
    {h₃ : e₃.inverse ⋙ e₃.functor = 𝟭 E₂} (he₃ : e₃.counit = eqToHom h₃)
    (F : ℐ ⥤ E₂) (i : ℐ) :
    ∃ h : (((e₁.trans (e₂.trans e₃.congrRight)).functor.obj
        ((e₁.trans (e₂.trans e₃.congrRight)).inverse.obj F)).obj i) = F.obj i,
      (((e₁.trans (e₂.trans e₃.congrRight)).counit.app F).app i) = eqToHom h := by
  have he1_app : ∀ X, e₁.counitIso.hom.app X =
      eqToHom (congrArg (fun K : D ⥤ D ↦ K.obj X) h₁) := fun X ↦ by
    change e₁.counit.app X = _
    rw [he₁, eqToHom_app]
  have he2_app : ∀ X, e₂.counitIso.hom.app X =
      eqToHom (congrArg (fun K : (ℐ ⥤ E₁) ⥤ (ℐ ⥤ E₁) ↦ K.obj X) h₂) := fun X ↦ by
    rw [he₂, eqToIso.hom, eqToHom_app]
  have he3_app : ∀ X, e₃.counitIso.hom.app X =
      eqToHom (congrArg (fun K : E₂ ⥤ E₂ ↦ K.obj X) h₃) := fun X ↦ by
    change e₃.counit.app X = _
    rw [he₃, eqToHom_app]
  have hcongr_app : ∀ G : ℐ ⥤ E₂,
      ∃ h : ((e₃.congrRight.functor.obj (e₃.congrRight.inverse.obj G)).obj i) = G.obj i,
        (e₃.congrRight.counitIso.hom.app G).app i = eqToHom h := fun G ↦ by
    dsimp only [Equivalence.congrRight, Iso.trans_hom, NatIso.ofComponents_hom_app,
      Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
    rw [he3_app]
    exact ⟨congrArg (fun K : E₂ ⥤ E₂ ↦ K.obj (G.obj i)) h₃, by simp⟩
  obtain ⟨hcongr, hcongr_eq⟩ := hcongr_app F
  have hcounit : ((e₁.trans (e₂.trans e₃.congrRight)).counit.app F).app i =
      (e₃.functor.map ((e₂.functor.map (e₁.counitIso.hom.app _)).app i)) ≫
        (e₃.functor.map ((e₂.counitIso.hom.app (e₃.congrRight.inverse.obj F)).app i)) ≫
          (e₃.congrRight.counitIso.hom.app F).app i := by
    dsimp only [Equivalence.counit, Equivalence.trans_counitIso,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_hom_app]
    simp
  rw [he1_app, he2_app, hcongr_eq] at hcounit
  have hmap2 : ∀ {X Y : D} (p : X = Y), (e₂.functor.map (eqToHom p)).app i =
      eqToHom (congrArg (fun Z ↦ (e₂.functor.obj Z).obj i) p) := fun p ↦ by
    subst p; simp
  have hmap3 : ∀ {X Y : E₁} (p : X = Y),
      e₃.functor.map (eqToHom p) = eqToHom (congrArg e₃.functor.obj p) := fun p ↦ by
    subst p; simp
  rw [hmap2, eqToHom_app, hmap3, hmap3, eqToHom_trans, eqToHom_trans] at hcounit
  exact ⟨_, hcounit⟩

private lemma trans_trans_congrRight_unitInv_eqToHom {C D ℐ E₁ E₂ : Type*}
    [Category C] [Category D] [Category ℐ] [Category E₁] [Category E₂]
    (e₁ : C ≌ D) (e₂ : D ≌ (ℐ ⥤ E₁)) (e₃ : E₁ ≌ E₂)
    {h₁ : e₁.functor ⋙ e₁.inverse = 𝟭 C} (he₁ : e₁.unitInv = eqToHom h₁)
    {h₂ : e₂.functor ⋙ e₂.inverse = 𝟭 D} (he₂ : e₂.unitIso = eqToIso h₂.symm)
    {h₃ : e₃.functor ⋙ e₃.inverse = 𝟭 E₁} (he₃ : e₃.unitInv = eqToHom h₃) (T : C) :
    ∃ h : ((e₁.trans (e₂.trans e₃.congrRight)).inverse.obj
        ((e₁.trans (e₂.trans e₃.congrRight)).functor.obj T)) = T,
      ((e₁.trans (e₂.trans e₃.congrRight)).unitInv.app T) = eqToHom h := by
  have he1_app : ∀ X, e₁.unitIso.inv.app X =
      eqToHom (congrArg (fun K : C ⥤ C ↦ K.obj X) h₁) := fun X ↦ by
    change e₁.unitInv.app X = _
    rw [he₁, eqToHom_app]
  have he2_app : ∀ X, e₂.unitIso.inv.app X =
      eqToHom (congrArg (fun K : D ⥤ D ↦ K.obj X) h₂) := fun X ↦ by
    rw [he₂, eqToIso.inv, eqToHom_app]
  have he3_app : ∀ X, e₃.unitIso.inv.app X =
      eqToHom (congrArg (fun K : E₁ ⥤ E₁ ↦ K.obj X) h₃) := fun X ↦ by
    change e₃.unitInv.app X = _
    rw [he₃, eqToHom_app]
  have hcongr : ∀ G : ℐ ⥤ E₁,
      ∃ h : (e₃.congrRight.inverse.obj (e₃.congrRight.functor.obj G)) = G,
        e₃.congrRight.unitIso.inv.app G = eqToHom h := fun G ↦ by
    have hG : (e₃.congrRight.inverse.obj (e₃.congrRight.functor.obj G)) = G := by
      change (G ⋙ e₃.functor) ⋙ e₃.inverse = G
      rw [Functor.assoc, h₃, Functor.comp_id]
    refine ⟨hG, ?_⟩
    ext j
    dsimp only [Equivalence.congrRight, Iso.trans_inv, Iso.symm_inv,
      NatIso.ofComponents_inv_app, Functor.isoWhiskerLeft_inv, NatTrans.comp_app,
      Functor.rightUnitor_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app]
    rw [he3_app, eqToHom_app]
    simp
  obtain ⟨hcG, hcG_eq⟩ := hcongr (e₂.functor.obj (e₁.functor.obj T))
  have hunitInv : (e₁.trans (e₂.trans e₃.congrRight)).unitInv.app T =
      e₁.inverse.map (e₂.inverse.map
          (e₃.congrRight.unitIso.inv.app (e₂.functor.obj (e₁.functor.obj T)))) ≫
        e₁.inverse.map (e₂.unitIso.inv.app (e₁.functor.obj T)) ≫ e₁.unitIso.inv.app T := by
    dsimp only [Equivalence.unitInv, Equivalence.trans_unitIso,
      Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_hom_app,
      Functor.rightUnitor_inv_app]
    simp
  rw [hcG_eq, he2_app, he1_app] at hunitInv
  have hmap2 : ∀ {X Y : ℐ ⥤ E₁} (p : X = Y),
      e₂.inverse.map (eqToHom p) = eqToHom (congrArg e₂.inverse.obj p) := fun p ↦ by
    subst p; simp
  have hmap1 : ∀ {X Y : D} (p : X = Y),
      e₁.inverse.map (eqToHom p) = eqToHom (congrArg e₁.inverse.obj p) := fun p ↦ by
    subst p; simp
  rw [hmap2, hmap1, hmap1, eqToHom_trans, eqToHom_trans] at hunitInv
  exact ⟨_, hunitInv⟩

private lemma usvalEquivSimpVal_counit_app (L : Type u) [Order.Frame L]
    (F : SimplicialObject (ValCat.{u, v} L)) (n : SimplexCategory) (a : L)
    (x : (((usvalEquivSimpVal L).functor.obj
      ((usvalEquivSimpVal L).inverse.obj F)).obj (op n)).obj.obj.obj (op a)) :
    (((usvalEquivSimpVal L).counit.app F).app (op n)).hom.hom.app (op a) x = x := by
  obtain ⟨h, hh⟩ := trans_trans_congrRight_counit_app_eqToHom
    (usvalEquivCurried.{u, v} L)
    (restrictedCurrying SimplexCategoryᵒᵖ (isValuedPresheafProp.{u, v} L))
    (valCatEquivValuedPresheaf.{u, v} L).symm
    (h₁ := rfl) rfl (h₂ := restrictedUncurry_comp_restrictedCurry _ _) rfl
    (h₃ := rfl) rfl F (op n)
  change ((((usvalEquivCurried.{u, v} L).trans
      ((restrictedCurrying SimplexCategoryᵒᵖ (isValuedPresheafProp.{u, v} L)).trans
        (valCatEquivValuedPresheaf.{u, v} L).symm.congrRight)).counit.app F).app
      (op n)).hom.hom.app (op a) x = x
  rw [hh]
  simp [ObjectProperty.eqToHom_hom]

private lemma usvalNoBotEquivSimpValNoBot_unitInv_app (L : Type u) [Order.Frame L]
    (T : USValNoBotCat.{u, v} L) (n : SimplexCategory) (A : NonBot L)
    (x : ((usvalNoBotEquivSimpValNoBot L).inverse.obj
      ((usvalNoBotEquivSimpValNoBot L).functor.obj T)).obj.obj (op (n, A))) :
    ((usvalNoBotEquivSimpValNoBot L).unitInv.app T).hom.app (op (n, A)) x = x := by
  obtain ⟨h, hh⟩ := trans_trans_congrRight_unitInv_eqToHom
    (usvalNoBotEquivCurried.{u, v} L)
    (restrictedCurrying SimplexCategoryᵒᵖ (isNoBotValuedPresheafProp.{u, v} L))
    (valNoBotCatEquivNoBotValuedPresheaf.{u, v} L).symm
    (h₁ := rfl) rfl (h₂ := restrictedCurry_comp_restrictedUncurry _ _) rfl (h₃ := rfl) rfl T
  change (((usvalNoBotEquivCurried.{u, v} L).trans
      ((restrictedCurrying SimplexCategoryᵒᵖ (isNoBotValuedPresheafProp.{u, v} L)).trans
        (valNoBotCatEquivNoBotValuedPresheaf.{u, v} L).symm.congrRight)).unitInv.app
      T).hom.app (op (n, A)) x = x
  rw [hh]
  simp [ObjectProperty.eqToHom_hom]

private lemma usvalEquivUSValNoBot_counit_app_val (L : Type u) [Order.Frame L]
    (T : USValNoBotCat.{u, v} L) (n : SimplexCategory) (A : NonBot L)
    (x : T.obj.obj (op (n, A))) :
    ((usvalEquivUSValNoBot.{u, v} L).counit.app T).hom.app (op (n, A)) (.val A.2 x) = x := by
  let F : SimplicialObject (ValCat.{u, v} L) :=
    (valEquivValNoBot L).congrRight.inverse.obj ((usvalNoBotEquivSimpValNoBot L).functor.obj T)
  change ((usvalNoBotEquivSimpValNoBot L).unitInv.app T).hom.app (op (n, A))
      (((usvalNoBotEquivSimpValNoBot L).inverse.map
        (((valEquivValNoBot L).congrRight.counit.app
          ((usvalNoBotEquivSimpValNoBot L).functor.obj T)))).hom.app (op (n, A))
        (((usvalNoBotEquivSimpValNoBot L).inverse.map
          (((valEquivValNoBot L).congrRight.functor.map
            ((usvalEquivSimpVal L).counit.app F)))).hom.app (op (n, A))
          (LiftBotVal.val A.2 x))) = x
  rw [usvalNoBotEquivSimpValNoBot_unitInv_app]
  have hinner :
      ((usvalNoBotEquivSimpValNoBot L).inverse.map
        ((valEquivValNoBot L).congrRight.functor.map
          ((usvalEquivSimpVal L).counit.app F))).hom.app (op (n, A)) (LiftBotVal.val A.2 x) =
        LiftBotVal.val A.2 x :=
    usvalEquivSimpVal_counit_app L F n A.1 (LiftBotVal.val A.2 x)
  rw [hinner]
  rfl

private lemma liftBotValGet_snsetEquiv_homEquiv (S : SNSetCat.{u})
    (T : SNSetNoBotCat.{u}) (φ : snsetEquivSNSetNoBot.{u}.functor.obj S ⟶ T)
    (n : SimplexCategory) (A : NonBot ENNRealᵒᵈ) (s : S.obj.obj (op (n, A.1))) :
    liftBotValGet A.2 (((snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S T φ).hom.app
      (op (n, A.1))) s) = φ.hom.app (op (n, A)) s := by
  let α : S ⟶ snsetEquivSNSetNoBot.{u}.inverse.obj T :=
    snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S T φ
  have htri : snsetEquivSNSetNoBot.{u}.functor.map α ≫
      snsetEquivSNSetNoBot.{u}.counit.app T = φ :=
    (snsetEquivSNSetNoBot.{u}.toAdjunction.homEquiv S T).symm_apply_apply φ
  have hcomp := ConcreteCategory.congr_hom
    (congrArg (fun k : snsetEquivSNSetNoBot.{u}.functor.obj S ⟶ T ↦
      k.hom.app (op (n, A))) htri) s
  have hmap : ((snsetEquivSNSetNoBot.{u}.functor.map α).hom.app (op (n, A))) s =
      (α.hom.app (op (n, A.1))) s := rfl
  change ((usvalEquivUSValNoBot.{0, u} ENNRealᵒᵈ).counit.app T).hom.app (op (n, A))
      (((snsetEquivSNSetNoBot.{u}.functor.map α).hom.app (op (n, A))) s) =
    φ.hom.app (op (n, A)) s at hcomp
  rw [hmap, ← val_liftBotValGet A.2 ((α.hom.app (op (n, A.1))) s)] at hcomp
  exact (usvalEquivUSValNoBot_counit_app_val ENNRealᵒᵈ T n A
    (liftBotValGet A.2 ((α.hom.app (op (n, A.1))) s))).symm.trans hcomp

/-- Point in `metricSimplexFunctor.{u}.obj (⦋n⦌, A)` from a point in `StdSimplex ℝ (Fin (n + 1))`.
-/
def metricSimplexPt (n : ℕ) (A : NonBot ENNRealᵒᵈ) (x : StdSimplex ℝ (Fin (n + 1))) :
    metricSimplexFunctor.{u}.obj (⦋n⦌, A) :=
  ULift.up (MetricSimplex.mk x)

/-- Representative-wise action of `metricRealizationIsoMetReQuotient S` via the adjunction unit
(`Prop:MetRe`). -/
theorem metricRealizationIsoMetReQuotient_hom_apply (S : SNSetCat.{u}) (n : ℕ) (a : ℝ≥0)
    (s : S.obj.obj (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1)))
    (x : MetricSimplex n a) :
    let A : NonBot ENNRealᵒᵈ := nonBotENNRealDualEquivNNReal.symm a
    let η : metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metricRealization.{u}.obj S :=
      ULift.down (liftBotValGet A.2 ((metricRealizationAdj.{u}.unit.app S).hom.app
        (op (⦋n⦌, A.1)) s))
    (metricRealizationIsoMetReQuotient S).hom (η (metricSimplexPt n A x.toSimplex)) =
      metReMk S n a s x := by
  intro A η
  let x₀ := metricSimplexPt.{u} n A x.toSimplex
  have hadj := Adjunction.homEquiv_leftAdjointUniq_hom_app
    metricRealizationAdj.{u} metReQuotientAdj.{u} S
  have hL :
      let φ : metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S :=
        ULift.down (liftBotValGet A.2 ((metricRealizationAdj.{u}.homEquiv S
          (metReQuotientObj S) (metricRealizationIsoMetReQuotient S).hom).hom.app
          (op (⦋n⦌, A.1)) s))
      φ x₀ = (metricRealizationIsoMetReQuotient S).hom (η x₀) := by
    rw [Adjunction.homEquiv_unit]
    let u : LiftBotVal
        (usvalSlice ((singularNerveNoBot.{u}.obj (metricRealization.{u}.obj S)).obj) ⦋n⦌) A.1 :=
      (metricRealizationAdj.{u}.unit.app S).hom.app (op (⦋n⦌, A.1)) s
    have hmap :
        (ULift.down (liftBotValGet A.2 ((singularNerve.{u}.map
          (metricRealizationIsoMetReQuotient S).hom).hom.app (op (⦋n⦌, A.1)) u)) :
          metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S) =
        η ≫ (metricRealizationIsoMetReQuotient S).hom := by
      have h1 : ∀ w : LiftBotVal
          (usvalSlice ((singularNerveNoBot.{u}.obj (metricRealization.{u}.obj S)).obj) ⦋n⦌) A.1,
          ((singularNerve.{u}.map (metricRealizationIsoMetReQuotient S).hom).hom.app
            (op (⦋n⦌, A.1)) w) =
          LiftBotVal.val A.2
            ((singularNerveNoBot.{u}.map (metricRealizationIsoMetReQuotient S).hom).hom.app
              (op (⦋n⦌, A)) (liftBotValGet A.2 w)) := fun w ↦ by
        cases w with
        | bot h => exact False.elim (A.2 h)
        | val _ y => rfl
      exact congrArg (fun v ↦ (ULift.down (liftBotValGet A.2 v) :
        metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S)) (h1 u)
    exact congrArg (fun k : metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S ↦ k x₀)
      hmap
  have hR :
      let ψ : metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S :=
        ULift.down (liftBotValGet A.2 ((metReQuotientAdj.{u}.unit.app S).hom.app
          (op (⦋n⦌, A.1)) s))
      ψ x₀ = metReMk S n a s x := by
    have hunit : liftBotValGet A.2 ((metReQuotientAdj.{u}.unit.app S).hom.app
        (op (⦋n⦌, A.1)) s) =
        (metReQuotientHomEquivNoBot S (metReQuotientObj S) (𝟙 _)).hom.app (op (⦋n⦌, A)) s :=
      liftBotValGet_snsetEquiv_homEquiv S (singularNerveNoBot.{u}.obj (metReQuotientObj S))
        (metReQuotientHomEquivNoBot S (metReQuotientObj S) (𝟙 _)) ⦋n⦌ A s
    dsimp only; rw [hunit]
    have ha : nonBotENNRealDualEquivNNReal A = a :=
      nonBotENNRealDualEquivNNReal.apply_symm_apply a
    have hs : liftSToIndex S ⦋n⦌ A s =
        S.obj.map (𝟙 ⦋n⦌ ×ₘ dualHomOfLE ha.symm.le).op s := by
      dsimp [liftSToIndex]; congr 2
    have hmk :
        (ULift.down ((metReQuotientHomEquivNoBot S (metReQuotientObj S) (𝟙 _)).hom.app
          (op (⦋n⦌, A)) s) :
          metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S) x₀ =
        metReMk S n (nonBotENNRealDualEquivNNReal A) (liftSToIndex S ⦋n⦌ A s) ⟨x.toSimplex⟩ := by
      dsimp [metReQuotientHomEquivNoBot, x₀, metricSimplexPt]; rfl
    have hmap : (⟨StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 ⦋n⦌)) x.toSimplex⟩ :
        MetricSimplex n a) = x :=
      MetricSimplex.ext (by rw [SimplexCategory.id_toOrderHom]; exact x.toSimplex.map_id)
    rw [hmk, hs, metReMk_rel S (𝟙 ⦋n⦌) ha.symm.le s ⟨x.toSimplex⟩, hmap]
  have hcomp := congrArg (fun (α : S ⟶ singularNerve.{u}.obj (metReQuotientObj S)) ↦
    (ULift.down (liftBotValGet A.2 (α.hom.app (op (⦋n⦌, A.1)) s)) :
      metricSimplexFunctor.{u}.obj (⦋n⦌, A) ⟶ metReQuotientObj S) x₀) hadj
  exact hL.symm.trans (hcomp.trans hR)

end MetricRealizationQuotient

end

end Papers.arxiv_2603_03375
