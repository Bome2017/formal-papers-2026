module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.TriangularNormDuality
public import Papers.arxiv_2603_03375.FiniteRealization
public import Papers.arxiv_2603_03375.UMAPDiscussion

/-!
# Formal Errata Counterexample and Repair Witnesses

Explicit Lean 4 counterexamples and companion repair witnesses for the fourteen compiled-source
discrepancies identified in David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. `erratum1_coequalizer_contravariance` (`Lem:CoequalizerFormula`): presheaf contravariance.
2. `erratum2_constIccLeft_not_frameHom` (`Example:MorphismsOfLocales`): constant map fails `⊤`.
3. `erratum3_rpow_two_one_sub_lt_one` (`Rem:L1`): `2^(1/p - 1) < 1` for `p > 1`.
4. `erratum4_not_isometry_metricDegeneracyMap` (`Lem:FaceDegNonExpansive`): degeneracy collapse.
5. `erratum5_inf_cover_unattained` (`Lemma:TProperties`): unattained infimum / locale covers.
6. `erratum6_bestLipConst_unattained` (`Prop:CSing`): unattained best Lipschitz constant `1`.
7. `erratum7_finFuzzyMinLevel_exactLevel_nonempty` (`Thm:FinEquivCM`): `Y^{= l_Y}` is nonempty.
8. `erratum8_no_empty_fuzzySet_identity` (fuzzy union remark): no `(0, 1]`-valued identity `∅`.
9. `erratum9_umap_step1_weight_sign` (UMAP Step 1): `exp(-d - ρ) < exp(-(d - ρ))` for `ρ > 0`.
10. `erratum10_umapLocalEDist_not_triangle` (`Claim:Graph`): `d_i` violates `(M3)` for `N ≥ 3`.
11. `erratum11_localeHom_not_preservesProducts` (`Rem:MorphismOfLocales`): locale morphisms preserve
    finite products and arbitrary coproducts, not arbitrary products.
12. `erratum12_sing_not_leftAdjoint` (`Def:TopRe`): `Sing` is right adjoint to geometric
    realization, not left adjoint.
13. `erratum13_cmetRe_strict_norm_drop` (`Prop:CMetRe`): simplicial face maps can strictly drop
    norm (`‖S(f)(s)‖ < ‖s‖`).
14. `erratum14_bestLipConst_not_lipschitz_with_inf_edist` (`Def:Lipschitz`): `bestLipConst` need
    not be a Lipschitz constant when `edist = ⊤`.

## Source correspondence

* `README.md#formalization-notes` (Items 1–14 across
  `sections/{Preliminaries,EPMetAndMetRe,Discussion}.tex`).

## Formalization Notes

* Provides compiling Lean 4 counterexample and repair witnesses for all fourteen items recorded in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Convexity Metric Opposite
open scoped ENNReal NNReal Simplicial

universe u v

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneErrataWitnesses : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-! ## Erratum 1: Coequalizer Formula Contravariance (`Lem:CoequalizerFormula`) -/

/-- Object assignment `0 ↦ PUnit`, `1 ↦ PEmpty` on `Fin 2`. -/
def coeqContraObj (x : Fin 2) : Type 0 :=
  match x.1 with
  | 0 => PUnit
  | _ + 1 => PEmpty

private lemma subsingleton_coeqContraObj (x : Fin 2) : Subsingleton (coeqContraObj x) := by
  dsimp only [coeqContraObj]
  cases x.1 <;> infer_instance

/-- Concrete presheaf on `Fin 2` sending `op 0` to `PUnit` and `op 1` to `PEmpty`, witnessing a
category and morphism `0 ⟶ 1` with no covariant map `D(0) → D(1)`. -/
def coequalizerContraPresheaf : (Fin 2)ᵒᵖ ⥤ Type 0 where
  obj x := coeqContraObj x.unop
  map {x y} g := TypeCat.ofHom fun a ↦
    match hx : x.unop.1, hy : y.unop.1 with
    | 0, 0 => cast (show PUnit = coeqContraObj y.unop by dsimp only [coeqContraObj]; rw [hy])
        PUnit.unit
    | 0, _ + 1 => False.elim (by have hle : y.unop.1 ≤ x.unop.1 := leOfHom g.unop; omega)
    | _ + 1, _ => (cast (by dsimp only [coeqContraObj]; rw [hx]) a : PEmpty).elim
  map_id x := by have := subsingleton_coeqContraObj x.unop; ext a; exact Subsingleton.elim _ _
  map_comp {x y z} f g := by
    have := subsingleton_coeqContraObj z.unop; ext a; exact Subsingleton.elim _ _

/-- At `0 : Fin 2`, `coequalizerContraPresheaf` evaluates to `PUnit`. -/
@[simp]
theorem coequalizerContraPresheaf_obj_zero :
    coequalizerContraPresheaf.obj (op (0 : Fin 2)) = PUnit := rfl

/-- At `1 : Fin 2`, `coequalizerContraPresheaf` evaluates to `PEmpty`. -/
@[simp]
theorem coequalizerContraPresheaf_obj_one :
    coequalizerContraPresheaf.obj (op (1 : Fin 2)) = PEmpty := rfl

/-- Erratum 1 (`Lem:CoequalizerFormula`): a contravariant functor `D : Cᵒᵖ ⥤ Type 0` turns
`f : C₀ ⟶ C₁` into `D.map f.op : D.obj (op C₁) → D.obj (op C₀)`, while there exist a category `C`,
morphism `f : C₀ ⟶ C₁`, and `D : Cᵒᵖ ⥤ Type 0` with `IsEmpty (D.obj (op C₀) → D.obj (op C₁))`. -/
theorem erratum1_coequalizer_contravariance :
    (∀ (C : Type 0) [Category.{0} C] (D : Cᵒᵖ ⥤ Type 0) {C₀ C₁ : C} (_ : C₀ ⟶ C₁),
      Nonempty (D.obj (op C₁) → D.obj (op C₀))) ∧
    ∃ (C : Type 0) (_ : Category.{0} C) (C₀ C₁ : C) (_ : C₀ ⟶ C₁) (D : Cᵒᵖ ⥤ Type 0),
      IsEmpty (D.obj (op C₀) → D.obj (op C₁)) :=
  ⟨fun _ _ D _ _ f ↦ ⟨D.map f.op⟩,
    Fin 2, inferInstance, 0, 1, homOfLE (by decide : (0 : Fin 2) ≤ 1),
    coequalizerContraPresheaf, ⟨fun φ ↦ PEmpty.elim (φ PUnit.unit)⟩⟩

/-- Repair witness for Erratum 1: in `CoeqDomIdx D`, a morphism `f : C₀ ⟶ C₁` pairs with
`s : D.obj (op C₁)` so that `D.map f.op s ∈ D.obj (op C₀)` is well-typed. -/
theorem erratum1_repaired_coequalizer_index {C : Type u} [Category.{v} C]
    (D : Cᵒᵖ ⥤ Type (max 0 v)) {C₀ C₁ : C} (f : C₀ ⟶ C₁) (s : D.obj (op C₁)) :
    ∃ idx : CoeqDomIdx.{0} D, idx.1 = C₀ ∧ idx.2.1 = C₁ :=
  ⟨⟨C₀, C₁, f, s⟩, rfl, rfl⟩

/-! ## Erratum 2: Constant Map Between Closed-Interval Locales (`Example:MorphismsOfLocales`) -/

/-- Predicate asserting that a map between complete lattices preserves `⊤`, binary meets `⊓`,
and arbitrary suprema `sSup` (matching `FrameHom`). -/
def IsFrameHom {L L' : Type*} [CompleteLattice L] [CompleteLattice L'] (f : L → L') : Prop :=
  f ⊤ = ⊤ ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ S : Set L, f (sSup S) = sSup (f '' S)

/-- `IsFrameHom f` holds iff `f` is the underlying function of some bundled `FrameHom L L'`. -/
theorem isFrameHom_iff_exists_frameHom {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (f : L → L') :
    IsFrameHom f ↔ ∃ φ : FrameHom L L', (φ : L → L') = f :=
  ⟨fun ⟨htop, hinf, hsup⟩ ↦
      ⟨{ toFun := f, map_inf' := hinf, map_top' := htop, map_sSup' := hsup }, rfl⟩,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨map_top φ, map_inf φ, map_sSup φ⟩⟩

/-- Erratum 2 (`Example:MorphismsOfLocales`, bullet 1): `constIccLeft 0 1 0 1 zero_le_one` fails
to preserve `⊤`, hence is not a frame homomorphism (`constIccLeft_counterexample_unitInterval`). -/
theorem erratum2_constIccLeft_not_frameHom :
    ¬ IsFrameHom (constIccLeft (0 : ℝ) 1 (0 : ℝ) 1 zero_le_one) :=
  fun h ↦ constIccLeft_counterexample_unitInterval h.1

/-- Repair witness for Erratum 2: `constIccLeft a b c d` is a frame homomorphism iff `a = b`
(`constIccLeft_isFrameHom_iff`). -/
theorem erratum2_constIccLeft_isFrameHom_iff (a b c d : ℝ) [hab : Fact (a ≤ b)] [Fact (c ≤ d)] :
    IsFrameHom (constIccLeft a b c d hab.out) ↔ a = b :=
  constIccLeft_isFrameHom_iff a b c d

/-! ## Erratum 3: Reversed Exponent Inequality in the `ℓ_p` Remark (`Rem:L1`) -/

/-- Erratum 3 (`Rem:L1` proof): for every `p : ℝ` with `1 < p`, `2^(1/p - 1) < 1`, refuting the
inequality `2^(1/p - 1) > 1` claimed in the proof (`rpow_two_one_sub_lt_one`). -/
theorem erratum3_rpow_two_one_sub_lt_one {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ ((1 : ℝ) / p - 1) < 1 := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have h := rpow_two_one_sub_lt_one h1 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp0] at h

/-- Repair witness for Erratum 3: the statement of `Rem:L1` holds via a two-point distance test
(`topDegeneracyMap_exists_edist_lt_lp`). -/
theorem erratum3_remL1_statement_repaired {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1))
    {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ∃ x y : MetricSimplexLp p (n + 1),
      edist x y < edist (topDegeneracyMapLp p i x) (topDegeneracyMapLp p i y) :=
  topDegeneracyMap_exists_edist_lt_lp hn i hp1 hpt

/-! ## Erratum 4: Degeneracy Maps Are Non-Expansive, Not Isometries (`Lem:FaceDegNonExpansive`) -/

/-- Erratum 4 (`Lem:FaceDegNonExpansive` proof): the degeneracy map `s^0_0 : Δ^{1, 1} → Δ^{0, 1}`
is not an isometry (`not_isometry_metricDegeneracyMap`). -/
theorem erratum4_not_isometry_metricDegeneracyMap :
    ¬ Isometry (metricDegeneracyMap (n := 0) (a := 1) 0) :=
  not_isometry_metricDegeneracyMap one_ne_zero 0

/-- Concrete distance-collapse witness for Erratum 4: on `Δ^{1, 1}`, vertices `e_0` and `e_1`
have `edist = 2`, whereas `s^0_0` collapses both to distance `0`. -/
theorem erratum4_degeneracy_collapses_vertices :
    ∃ x y : MetricSimplex 1 1,
      edist x y = 2 ∧
      edist (metricDegeneracyMap (n := 0) (a := 1) 0 x)
        (metricDegeneracyMap (n := 0) (a := 1) 0 y) = 0 := by
  let x : MetricSimplex 1 1 := ⟨StdSimplex.single (0 : Fin 2)⟩
  let y : MetricSimplex 1 1 := ⟨StdSimplex.single (1 : Fin 2)⟩
  refine ⟨x, y, ?_, ?_⟩
  · rw [metricSimplex_edist_eq_ofReal, NNReal.coe_one, one_mul, Fin.sum_univ_two]
    have hsum : |x.toSimplex.weights 0 - y.toSimplex.weights 0| +
        |x.toSimplex.weights 1 - y.toSimplex.weights 1| = 2 := by
      change |(StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 0 -
          (StdSimplex.single (1 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 0| +
        |(StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 1 -
          (StdSimplex.single (1 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 1| = 2
      simp [StdSimplex.weights_single]; norm_num
    rw [hsum, ENNReal.ofReal_ofNat]
  · have hsame : metricDegeneracyMap (n := 0) (a := 1) 0 x =
        metricDegeneracyMap (n := 0) (a := 1) 0 y := by
      ext k; obtain rfl := Fin.eq_zero k
      have hx := (metricDegeneracyMap (n := 0) (a := 1) 0 x).toSimplex.total_of_fintype
      have hy := (metricDegeneracyMap (n := 0) (a := 1) 0 y).toSimplex.total_of_fintype
      rw [Fin.sum_univ_one] at hx hy; exact hx.trans hy.symm
    rw [hsame, edist_self]

/-- Repair witness for Erratum 4: every metric degeneracy map is non-expansive (`1`-Lipschitz)
(`lipschitzWith_metricDegeneracyMap`). -/
theorem erratum4_degeneracy_nonexpansive_repair {n : ℕ} {a : ℝ≥0} (j : Fin (n + 1)) :
    LipschitzWith 1 (metricDegeneracyMap (a := a) j) :=
  lipschitzWith_metricDegeneracyMap j

/-! ## Erratum 5: Unattained Infimum and Locale Covers (`Lemma:TProperties`) -/

/-- Erratum 5 (`Lemma:TProperties` proof): the countable family `k ↦ 1 / (k + 1)` in `ℝ≥0` has
infimum `0`, yet no index `k` attains `0`. -/
theorem erratum5_inf_cover_unattained :
    (⨅ k : ℕ, ((1 : ℝ≥0) / ((k : ℝ≥0) + 1))) = 0 ∧
      ∀ k : ℕ, ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) ≠ 0 := by
  refine ⟨le_antisymm ?_ zero_le, fun k ↦ div_ne_zero one_ne_zero (by positivity)⟩
  by_contra h
  have hpos : (0 : ℝ≥0) < ⨅ k : ℕ, ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) := lt_of_not_ge h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hpos)
  have hle : (⨅ n : ℕ, ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) ≤ (1 : ℝ≥0) / ((k : ℝ≥0) + 1) :=
    ciInf_le (OrderBot.bddBelow _) k
  have hleR : ((⨅ n : ℕ, ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ) ≤
      (1 : ℝ) / ((k : ℝ) + 1) := by exact_mod_cast hle
  linarith

/-- Dual cover witness in `unitInterval`: `k ↦ 1 - 1 / (k + 2)` forms a locale cover of
`1 : unitInterval` without attaining `1` at any index. -/
theorem erratum5_unitInterval_localeCover_unattained :
    let c : ℕ → unitInterval := fun k ↦
      ⟨1 - 1 / ((k : ℝ) + 2),
        by have h : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
           linarith,
        by have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
           linarith⟩
    IsLocaleCover (1 : unitInterval) c ∧ ∀ k : ℕ, c k ≠ 1 := by
  intro c
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [isLocaleCover_iff]
    refine le_antisymm ?_ (iSup_le fun k ↦ (c k).2.2)
    by_contra h
    have hlt : ((⨆ k : ℕ, c k : unitInterval) : ℝ) < 1 :=
      lt_of_not_ge fun hge ↦ h (Subtype.coe_le_coe.mp hge)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hle : ((c k : unitInterval) : ℝ) ≤ ((⨆ n : ℕ, c n : unitInterval) : ℝ) :=
      Subtype.coe_le_coe.mpr (le_iSup c k)
    have hstep : (1 : ℝ) / ((k : ℝ) + 2) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp only [c] at hle; linarith
  · have hval : (1 : ℝ) - 1 / ((k : ℝ) + 2) = 1 := congrArg Subtype.val hk
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith

/-! ## Erratum 6: Unattained Best Lipschitz Constant (`Prop:CSing`) -/

/-- Concave map `x ↦ x - x^2 / 2` on `[0, 1]` whose best Lipschitz constant is `1` while
`dist (f x) (f y) < dist x y` for every `x ≠ y`. -/
def unattainedLipFun : Set.Icc (0 : ℝ) 1 → ℝ :=
  fun x ↦ (x : ℝ) - (x : ℝ) ^ 2 / 2

private lemma unattainedLipFun_sub (x y : Set.Icc (0 : ℝ) 1) :
    unattainedLipFun x - unattainedLipFun y =
      ((x : ℝ) - (y : ℝ)) * (1 - ((x : ℝ) + (y : ℝ)) / 2) := by
  dsimp only [unattainedLipFun]; ring

/-- `unattainedLipFun` is `1`-Lipschitz on `[0, 1]`. -/
theorem lipschitzWith_one_unattainedLipFun : LipschitzWith 1 unattainedLipFun := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    unattainedLipFun_sub, abs_mul,
    abs_of_nonneg (by linarith [x.2.2, y.2.2] : 0 ≤ 1 - ((x : ℝ) + (y : ℝ)) / 2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [x.2.1, y.2.1])

/-- Erratum 6 (`Prop:CSing` proof): on `X := Set.Icc (0 : ℝ) 1`, `f x := x - x^2 / 2` satisfies
`bestLipConst X ℝ f = 1` while `dist (f x) (f y) < dist x y` for every `x ≠ y`. -/
theorem erratum6_bestLipConst_unattained :
    let X := Set.Icc (0 : ℝ) 1
    let f : X → ℝ := fun x ↦ (x : ℝ) - (x : ℝ) ^ 2 / 2
    bestLipConst X ℝ f = 1 ∧ ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y := by
  intro X f
  change bestLipConst (Set.Icc (0 : ℝ) 1) ℝ unattainedLipFun = 1 ∧
    ∀ x y : Set.Icc (0 : ℝ) 1, x ≠ y → dist (unattainedLipFun x) (unattainedLipFun y) < dist x y
  refine ⟨le_antisymm (bestLipConst_le lipschitzWith_one_unattainedLipFun) ?_, fun x y hxy ↦ ?_⟩
  · refine le_bestLipConst ⟨1, lipschitzWith_one_unattainedLipFun⟩ fun c hc ↦ ?_
    by_contra hlt
    have hc1 : (c : ℝ) < 1 := NNReal.coe_lt_coe.mpr (lt_of_not_ge hlt)
    let t : ℝ := min 1 (1 - (c : ℝ))
    have ht_pos : 0 < t := lt_min zero_lt_one (sub_pos.mpr hc1)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_sub : t ≤ 1 - (c : ℝ) := min_le_right _ _
    have hdist := hc.dist_le_mul ⟨t, ht_pos.le, ht_le1⟩ ⟨0, le_rfl, zero_le_one⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, unattainedLipFun_sub] at hdist
    have hsub : (⟨t, ht_pos.le, ht_le1⟩ : Set.Icc (0 : ℝ) 1).1 - (0 : ℝ) = t := sub_zero t
    have hadd : (⟨t, ht_pos.le, ht_le1⟩ : Set.Icc (0 : ℝ) 1).1 + (0 : ℝ) = t := add_zero t
    rw [hsub, hadd, abs_mul, abs_of_pos ht_pos,
      abs_of_nonneg (by linarith : 0 ≤ 1 - t / 2)] at hdist
    nlinarith
  · rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, unattainedLipFun_sub, abs_mul,
      abs_of_nonneg (by linarith [x.2.2, y.2.2] : 0 ≤ 1 - ((x : ℝ) + (y : ℝ)) / 2)]
    have hne : (x : ℝ) ≠ (y : ℝ) := fun h ↦ hxy (Subtype.ext h)
    have habs : 0 < |(x : ℝ) - (y : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hsum_pos : 0 < (x : ℝ) + (y : ℝ) := by
      rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
      · rcases eq_or_lt_of_le y.2.1 with hy0 | hy0
        · exact False.elim (hne (hx0.symm.trans hy0))
        · linarith
      · linarith [y.2.1]
    nlinarith

/-! ## Erratum 7: Nonemptiness of the Exact Level at `l_Y` (`Thm:FinEquivCM`) -/

/-- For every finite fuzzy set `Y : FinFuzCat.{v}` with nonempty stabilizing fiber `Y^{\ge l_Y}`,
the exact level `Y^{= l_Y}` at `l_Y := finFuzzyMinLevel Y.property` is nonempty. -/
theorem erratum7_finFuz_exactLevel_minLevel_nonempty (Y : FinFuzCat.{v})
    (hY : Nonempty (Y.obj.obj.obj.obj (op (finFuzzyMinLevel Y.property).1))) :
    Nonempty (exactLevel Y.obj (finFuzzyMinLevel Y.property)) := by
  classical
  let l := finFuzzyMinLevel Y.property
  have _instFin : Finite (Y.obj.obj.obj.obj (op l.1)) := Y.property.finite_level l
  let _instFintype : Fintype (Y.obj.obj.obj.obj (op l.1)) := Fintype.ofFinite _
  obtain ⟨s₀, -, hs₀⟩ :=
    Finset.exists_min_image Finset.univ (fun s ↦ trueLevel Y.obj l s) Finset.univ_nonempty
  let b := trueLevel Y.obj l s₀
  have hlb : l.1 ≤ b.1 := le_trueLevel Y.obj l s₀
  have hsurj : Function.Surjective (res Y.obj.obj.obj hlb) := fun s ↦ by
    have hbs : b.1 ≤ (liftToTrueLevel Y.obj l s).1.1 := hs₀ s (Finset.mem_univ s)
    exact ⟨res Y.obj.obj.obj hbs (liftToTrueLevel Y.obj l s).2.1,
      by rw [res_comp]; exact liftToTrueLevel_res_eq Y.obj l s⟩
  have _instFinB : Finite (Y.obj.obj.obj.obj (op b.1)) := Y.property.finite_level b
  have hge := Nat.card_le_card_of_surjective _ hsurj
  have hcard : Nat.card (Y.obj.obj.obj.obj (op b.1)) = finFuzzyMaxCard Y.obj :=
    le_antisymm (card_le_finFuzzyMaxCard Y.property b)
      ((card_finFuzzyMinLevel_eq Y.property).symm.le.trans hge)
  have heq : (liftToTrueLevel Y.obj l s₀).1 = finFuzzyMinLevel Y.property :=
    le_antisymm (le_finFuzzyMinLevel_of_card_eq Y.property hcard) (Subtype.coe_le_coe.mp hlb)
  exact ⟨heq ▸ (liftToTrueLevel Y.obj l s₀).2⟩

/-- Erratum 7 (`Thm:FinEquivCM` proof): for any `X : FinCFuzCat.{0}` with `Nonempty X.obj.carrier`,
setting `Y := finMValFunctor.obj X`, the exact level at `finFuzzyMinLevel Y.property` is nonempty
(whereas `isEmpty_exactLevel_of_lt_finFuzzyMinLevel` holds for `a < l_Y`). -/
theorem erratum7_finFuzzyMinLevel_exactLevel_nonempty (X : FinCFuzCat.{0})
    (hX : Nonempty X.obj.carrier) :
    let Y := finMValFunctor.obj X
    Nonempty (exactLevel Y.obj (finFuzzyMinLevel Y.property)) := by
  intro Y; obtain ⟨x⟩ := hX
  exact erratum7_finFuz_exactLevel_minLevel_nonempty Y
    ⟨finCValEquivMinLevel Y.property ((equivCFuzFuz.unitIso.hom.app X.obj) x)⟩

/-- Repair witness for Erratum 7: exact levels strictly below `l_Y` are empty
(`isEmpty_exactLevel_of_lt_finFuzzyMinLevel`), so the coproduct ranges over `[l_Y, 1]`. -/
theorem erratum7_repair_strictly_below_empty (Y : FinFuzCat.{v}) {a : NonBot unitInterval}
    (ha : a < finFuzzyMinLevel Y.property) :
    IsEmpty (exactLevel Y.obj a) :=
  isEmpty_exactLevel_of_lt_finFuzzyMinLevel Y.property ha

/-! ## Erratum 8: Absence of an Empty-Set Identity for `(0, 1]` Fuzzy Union -/

/-- Inclusion `(0, 1] ↪ [0, 1]` viewing classical fuzzy strengths inside `unitInterval`. -/
def iocToUnitInterval (r : Set.Ioc (0 : ℝ) 1) : unitInterval :=
  ⟨r.1, r.2.1.le, r.2.2⟩

/-- Real coercion of `iocToUnitInterval r` equals `(r : ℝ)`. -/
@[simp]
theorem coe_iocToUnitInterval (r : Set.Ioc (0 : ℝ) 1) :
    (iocToUnitInterval r : ℝ) = (r : ℝ) := rfl

/-- Pointwise failure for `SNorm.product`: whenever `CFuzCat.strength x < 1`, no `(0, 1]`-valued
classical fuzzy set `E` on `A.carrier` preserves `x`'s strength under `SNorm.product`. -/
theorem erratum8_product_ne_of_lt_one {A E : CFuzCat.{v}} (h : E.carrier = A.carrier)
    (x : A.carrier) (hx : (CFuzCat.strength x : ℝ) < 1) :
    SNorm.product (iocToUnitInterval (CFuzCat.strength x))
      (iocToUnitInterval (CFuzCat.strength (cast h.symm x))) ≠
        iocToUnitInterval (CFuzCat.strength x) := by
  intro heq
  have hval := congrArg Subtype.val heq
  rw [SNorm.coe_product, coe_iocToUnitInterval, coe_iocToUnitInterval] at hval
  have hprod_pos : 0 < (CFuzCat.strength (cast h.symm x) : ℝ) *
      (1 - (CFuzCat.strength x : ℝ)) :=
    mul_pos (CFuzCat.strength (cast h.symm x)).2.1 (sub_pos.mpr hx)
  linarith

/-- Universal failure for every T-conorm `S : SNorm`: on any nonempty carrier `X`, no
`(0, 1]`-valued classical fuzzy set `E` on `X` acts as a right identity across all `A` on `X`. -/
theorem erratum8_snorm_no_universal_identity (S : SNorm) {X : Type v} (hX : Nonempty X)
    (E : CFuzCat.{v}) (hE : E.carrier = X) :
    ∃ (A : CFuzCat.{v}) (hA : A.carrier = X) (x : A.carrier),
      S (iocToUnitInterval (CFuzCat.strength x))
        (iocToUnitInterval (CFuzCat.strength (cast (hE.trans hA.symm).symm x))) ≠
          iocToUnitInterval (CFuzCat.strength x) := by
  obtain ⟨x₀⟩ := hX
  let e : Set.Ioc (0 : ℝ) 1 := CFuzCat.strength (cast hE.symm x₀)
  let halfE : Set.Ioc (0 : ℝ) 1 := ⟨(e : ℝ) / 2, half_pos e.2.1, by linarith [e.2.2]⟩
  let A : CFuzCat.{v} := CFuzCat.of X (fun _ ↦ halfE)
  refine ⟨A, rfl, x₀, fun heq ↦ ?_⟩
  have hge := S.right_le (iocToUnitInterval (CFuzCat.strength (X := A) x₀))
    (iocToUnitInterval (CFuzCat.strength (cast hE.symm x₀)))
  have hle : (e : ℝ) ≤ (halfE : ℝ) := by
    have h1 := Subtype.coe_le_coe.mpr (hge.trans_eq heq)
    rwa [coe_iocToUnitInterval, coe_iocToUnitInterval, CFuzCat.strength_of] at h1
  have he_pos : 0 < (e : ℝ) := e.2.1
  dsimp only [halfE] at hle; linarith

/-- Erratum 8 (fuzzy union remark): no `(0, 1]`-valued classical fuzzy set acts as an identity
for `∪_c` on a nonempty carrier — for `SNorm.product` this fails pointwise whenever
`CFuzCat.strength x < 1`, and for `SNorm.godel` (and every `S : SNorm`) no single `E` on a
nonempty carrier `X` works for all `A` on `X`. -/
theorem erratum8_no_empty_fuzzySet_identity :
    (∀ (A E : CFuzCat.{0}) (h : E.carrier = A.carrier) (x : A.carrier),
      (CFuzCat.strength x : ℝ) < 1 →
      SNorm.product (iocToUnitInterval (CFuzCat.strength x))
        (iocToUnitInterval (CFuzCat.strength (cast h.symm x))) ≠
          iocToUnitInterval (CFuzCat.strength x)) ∧
    (∀ (X : Type 0), Nonempty X → ∀ (E : CFuzCat.{0}) (hE : E.carrier = X),
      ∃ (A : CFuzCat.{0}) (hA : A.carrier = X) (x : A.carrier),
        SNorm.godel (iocToUnitInterval (CFuzCat.strength x))
          (iocToUnitInterval (CFuzCat.strength (cast (hE.trans hA.symm).symm x))) ≠
            iocToUnitInterval (CFuzCat.strength x)) :=
  ⟨fun _ _ h x hx ↦ erratum8_product_ne_of_lt_one h x hx,
    fun _ hX E hE ↦ erratum8_snorm_no_universal_identity SNorm.godel hX E hE⟩

/-- Repair witness for Erratum 8: extending membership values from `(0, 1]` to `[0, 1]` admits
`0 : unitInterval` as a right identity for every T-conorm `S : SNorm`. -/
theorem erratum8_unitInterval_zero_identity_repair (S : SNorm) (x : unitInterval) :
    S x 0 = x :=
  S.zero_right x

/-! ## Erratum 9: UMAP Step 1 Edge Weight Sign Discrepancy -/

/-- Erratum 9 (UMAP Step 1 weight vs. Claim 2 local metric): for all `d ρ : ℝ` with `0 < ρ`,
`exp(-d - ρ) < exp(-(d - ρ))`. -/
theorem erratum9_umap_step1_weight_sign {d ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-d - ρ) < Real.exp (-(d - ρ)) :=
  Real.exp_lt_exp.mpr (by linarith)

/-- Nearest-neighbor consequence of Erratum 9: at `d = ρ > 0`, the repaired weight
`exp(-(ρ - ρ))` equals `1`, whereas `exp(-ρ - ρ)` is strictly less than `1`. -/
theorem erratum9_umap_nearest_neighbor_weight {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-ρ - ρ) < 1 ∧ Real.exp (-(ρ - ρ)) = 1 :=
  ⟨Real.exp_lt_one_iff.mpr (by linarith), by rw [sub_self, neg_zero, Real.exp_zero]⟩

/-! ## Erratum 10: UMAP Local Star Distance Triangle Inequality (`Claim:Graph`) -/

/-- Erratum 10 (`Claim:Graph`): for every `N ≥ 3`, the piecewise star formula `umapLocalEDist`
(`0` on diagonal, `d j k - ρ` on star pairs, `⊤` off-star) violates the extended pseudometric
triangle inequality (M3), since `d_i(j, i) + d_i(i, l) < ⊤ = d_i(j, l)` for distinct `j, l ≠ i`. -/
theorem erratum10_umapLocalEDist_not_triangle {N : ℕ} (hN : 3 ≤ N) (d : Fin N → Fin N → ℝ≥0)
    (i : Fin N) (ρ : ℝ≥0) :
    ∃ j l : Fin N,
      umapLocalEDist d i ρ j i + umapLocalEDist d i ρ i l < umapLocalEDist d i ρ j l :=
  umapLocalEDist_not_triangle_of_three_le d i ρ hN

/-- Repair witness for Erratum 10: the shortest-path star closure `umapLocalStarEDist` satisfies
the triangle inequality for all `N`, agrees with `umapLocalEDist` on all center-incident pairs, and
is the largest extended pseudometric bounded above by `umapLocalEDist`. -/
theorem erratum10_umapLocalStarEDist_repair {N : ℕ} {d : Fin N → Fin N → ℝ≥0}
    (hd : ∀ j k, d j k = d k j) (i : Fin N) (ρ : ℝ≥0) :
    (∀ j k l, umapLocalStarEDist d i ρ j l ≤
      umapLocalStarEDist d i ρ j k + umapLocalStarEDist d i ρ k l) ∧
    (∀ j, j ≠ i → umapLocalStarEDist d i ρ i j = umapLocalEDist d i ρ i j) ∧
    (∀ j k, umapLocalStarEDist d i ρ j k ≤ umapLocalEDist d i ρ j k) :=
  ⟨umapLocalStarEDist_triangle d i ρ,
    fun _ hji ↦ (umapLocalStarEDist_center_left d i ρ hji).trans
      (umapLocalEDist_center_left d i ρ hji).symm,
    umapLocalStarEDist_le_umapLocalEDist hd i ρ⟩

/-! ## Erratum 11: Products vs. Coproducts in `Rem:MorphismOfLocales` -/

/-- Concrete locale morphism `Locale.of (Opens PUnit) ⟶ Locale.of (Opens ℝ)` induced by the
continuous point inclusion `() ↦ (0 : ℝ)` (`Rem:MorphismOfLocales` counterexample). -/
def zeroPointOpensLocaleHom :
    Locale.of (TopologicalSpace.Opens PUnit) ⟶ Locale.of (TopologicalSpace.Opens ℝ) :=
  mkLocaleHom (TopologicalSpace.Opens.comap ⟨fun _ : PUnit ↦ (0 : ℝ), continuous_const⟩)

/-- Erratum 11 (`Rem:MorphismOfLocales`, `sections/Preliminaries.tex:537–539`): in a poset category
`(L, ≤)`, meets are categorical products and joins are categorical coproducts. The point-evaluation
locale morphism `zeroPointOpensLocaleHom` fails to preserve the countable product
`⨅ n : ℕ, (-1 / (n + 1), 1 / (n + 1)) = ⊥` in `Opens ℝ` (each factor contains `0` and maps to
`⊤ : Opens PUnit`, while the interior of `{0}` in `ℝ` is `⊥`), so
`¬ PreservesLimitsOfShape (Discrete ℕ) (localeHomFunctor zeroPointOpensLocaleHom)`. -/
theorem erratum11_localeHom_not_preservesProducts :
    ¬ PreservesLimitsOfShape (Discrete ℕ) (localeHomFunctor zeroPointOpensLocaleHom) := by
  intro hpres
  let G : TopologicalSpace.Opens ℝ ⥤ TopologicalSpace.Opens PUnit :=
    localeHomFunctor zeroPointOpensLocaleHom
  have _ : PreservesLimitsOfShape (Discrete ℕ) G := hpres
  let U : ℕ → TopologicalSpace.Opens ℝ := fun n ↦
    ⟨Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)), isOpen_Ioo⟩
  let V : TopologicalSpace.Opens ℝ := ⨅ n : ℕ, U n
  have hbot : V = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen x hx
    have hhi_v : x + ε / 2 ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    have hlo_v : x - ε / 2 ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hhi_u : x + ε / 2 ∈ U n := (iInf_le U n : V ≤ U n) hhi_v
    have hlo_u : x - ε / 2 ∈ U n := (iInf_le U n : V ≤ U n) hlo_v
    have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hspan : ε < 2 / ((n : ℝ) + 1) := by
      have h1 : x + ε / 2 < 1 / ((n : ℝ) + 1) := hhi_u.2
      have h2 : -(1 / ((n : ℝ) + 1)) < x - ε / 2 := hlo_u.1
      ring_nf at h1 h2 ⊢; linarith
    have hgt : 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos']
      have h1 : 2 < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hn
      linarith
    exact (hspan.trans hgt).false
  let c : Cone (Discrete.functor U) := Fan.mk V fun n : ℕ ↦ homOfLE (iInf_le U n)
  have hc : IsLimit (G.mapCone c) := isLimitOfPreserves G (Preorder.isLimitIInf U)
  have hglb : IsGLB (Set.range (Discrete.functor U ⋙ G).obj) (G.obj V) :=
    Preorder.isGLB_of_isLimit (Discrete.functor U ⋙ G) hc
  have hgv : G.obj V = (⊥ : TopologicalSpace.Opens PUnit) := by
    change localeHomFun zeroPointOpensLocaleHom V = ⊥
    rw [hbot]; exact map_bot (localeHomFun zeroPointOpensLocaleHom)
  have htop_lb : (⊤ : TopologicalSpace.Opens PUnit) ∈
      lowerBounds (Set.range ((Discrete.functor U ⋙ G).obj)) := by
    rintro W ⟨⟨n⟩, rfl⟩
    intro ⟨⟩ _
    change (0 : ℝ) ∈ U n
    have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hpos'
    exact ⟨neg_lt_zero.mpr hdiv, hdiv⟩
  have htop_le : (⊤ : TopologicalSpace.Opens PUnit) ≤ ⊥ := hgv ▸ hglb.2 htop_lb
  have hmem : PUnit.unit ∈ (⊥ : TopologicalSpace.Opens PUnit) := htop_le trivial
  exact hmem

/-- Repair witness for Erratum 11: a functor `F : L' ⥤ L` arises from a locale morphism
`Locale.of L ⟶ Locale.of L'` iff `F` preserves finite products and arbitrary coproducts. -/
theorem erratum11_localeHom_repaired_iff {L L' : Type u} [Order.Frame L] [Order.Frame L']
    (F : L' ⥤ L) :
    (∃ φ : Locale.of L ⟶ Locale.of L', localeHomFunctor φ = F) ↔
      (PreservesFiniteProducts F ∧ ∀ (ι : Type u), PreservesColimitsOfShape (Discrete ι) F) :=
  localeHom_iff_preservesFiniteProducts_and_coproducts F

/-! ## Erratum 12: Singular Nerve Is Right Adjoint, Not Left Adjoint (`Def:TopRe`) -/

private noncomputable def stdSimplexOneEval :
    GeomQuotient (SSet.stdSimplex.{0}.obj ⦋1⦌) → StdSimplex ℝ (Fin 2) :=
  Quotient.lift
    (fun a ↦ StdSimplex.map (SSet.stdSimplex.objEquiv.{0} a.1.2).toOrderHom a.2)
    (fun _ _ hab ↦ geomQuotient_lift_sound
      (fun p ↦ StdSimplex.map (SSet.stdSimplex.objEquiv.{0} p.1.2).toOrderHom p.2)
      (fun {m n} f s x ↦ by
        have hmap : SSet.stdSimplex.objEquiv.{0}
            ((SSet.stdSimplex.{0}.obj ⦋1⦌).map f.op s) =
            f ≫ SSet.stdSimplex.objEquiv.{0} s := by
          rw [SSet.stdSimplex.map_apply, Quiver.Hom.unop_op, Equiv.apply_symm_apply]
        dsimp only
        rw [hmap, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          StdSimplex.map_comp]) hab)

private lemma stdSimplexOneEval_geomMk_id (x : StdSimplex ℝ (Fin 2)) :
    stdSimplexOneEval (geomMk (SSet.stdSimplex.{0}.obj ⦋1⦌) 1
      (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) x) = x := by
  change StdSimplex.map
    (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))).toOrderHom x = x
  rw [Equiv.apply_symm_apply, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
    StdSimplex.map_id]

/-- Erratum 12 (`Def:TopRe`, `sections/Preliminaries.tex:458`, also noted in
`sections/EPMetAndMetRe.tex:412, 566`): the singular nerve `TopCat.toSSet` is not left adjoint
to geometric realization `SSet.toTop`. On `X = TopCat.of PUnit` and `Y = Δ[1]`, every
simplicial map `TopCat.toSSet.obj X ⟶ Y` is determined by its `0`-simplex image (since `X` has
a unique simplex in every dimension), so `Hom(Sing(X), Y)` is finite, whereas `Hom(X, |Y|)`
contains the infinite family `[ι_{1, id}(1 - 1/(k+2), 1/(k+2))]`. -/
theorem erratum12_sing_not_leftAdjoint :
    ¬ Nonempty (TopCat.toSSet.{0} ⊣ SSet.toTop.{0}) := by
  rintro ⟨adj⟩
  let X : TopCat.{0} := TopCat.of PUnit.{1}
  let Y : SSet.{0} := SSet.stdSimplex.{0}.obj ⦋1⦌
  have hsub : ∀ m : SimplexCategory, Subsingleton ((TopCat.toSSet.{0}.obj X).obj (op m)) :=
    fun m ↦ ⟨fun _ _ ↦ (TopCat.toSSetObjEquiv X (op m)).injective
      (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  let star0 : (TopCat.toSSet.{0}.obj X).obj (op ⦋0⦌) :=
    (TopCat.toSSetObjEquiv X (op ⦋0⦌)).symm
      (ContinuousMap.const (StdSimplex ℝ (Fin 1)) (PUnit.unit : X))
  let proj0 : (TopCat.toSSet.{0}.obj X ⟶ Y) → Y.obj (op ⦋0⦌) :=
    fun f ↦ f.app (op ⦋0⦌) star0
  have hinj_proj : Function.Injective proj0 := by
    intro f g hfg
    apply NatTrans.ext
    funext m
    rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext
    intro s
    let u : m ⟶ ⦋0⦌ := SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
    have hs : s = (TopCat.toSSet.{0}.obj X).map u.op star0 :=
      @Subsingleton.elim _ (hsub m) s _
    rw [hs]
    have hf := ConcreteCategory.congr_hom (f.naturality u.op) star0
    have hg := ConcreteCategory.congr_hom (g.naturality u.op) star0
    dsimp at hf hg
    rw [hf, hg]
    exact congrArg (Y.map u.op) hfg
  have hfin_hom : Finite (TopCat.toSSet.{0}.obj X ⟶ Y) :=
    Finite.of_injective proj0 hinj_proj
  have hfin_top : Finite (X ⟶ SSet.toTop.{0}.obj Y) :=
    Finite.of_equiv _ (adj.homEquiv X Y)
  let ptSub : ℕ → TopSimplexSubtype 1 := fun k ↦
    ⟨fun i : Fin 2 ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 2) else 1 / ((k : ℝ) + 2),
      fun i ↦ by
        have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
        have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        fin_cases i <;> dsimp <;> linarith,
      by simp [Fin.sum_univ_two]⟩
  let pt : ℕ → StdSimplex ℝ (Fin 2) := fun k ↦ (topSimplexHomeoSubtype 1).symm (ptSub k)
  let emb : ℕ → (X ⟶ SSet.toTop.{0}.obj Y) := fun k ↦
    TopCat.ofHom ⟨fun _ ↦ (toTopIsoGeomQuotient Y).inv
      (geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k)), continuous_const⟩
  have hinj_emb : Function.Injective emb := by
    intro k₁ k₂ hk
    have h1 : (emb k₁) PUnit.unit = (emb k₂) PUnit.unit :=
      congrArg (fun φ : X ⟶ SSet.toTop.{0}.obj Y ↦ φ PUnit.unit) hk
    dsimp [emb] at h1
    have h2 : geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₁) =
        geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₂) := by
      have h1' := congrArg (toTopIsoGeomQuotient Y).hom h1
      have hid₁ : (toTopIsoGeomQuotient Y).hom ((toTopIsoGeomQuotient Y).inv
          (geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₁))) =
          geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₁) :=
        ConcreteCategory.congr_hom (toTopIsoGeomQuotient Y).inv_hom_id _
      have hid₂ : (toTopIsoGeomQuotient Y).hom ((toTopIsoGeomQuotient Y).inv
          (geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₂))) =
          geomMk Y 1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) (pt k₂) :=
        ConcreteCategory.congr_hom (toTopIsoGeomQuotient Y).inv_hom_id _
      exact hid₁.symm.trans (h1'.trans hid₂)
    have h3 : pt k₁ = pt k₂ := by
      have h2' := congrArg stdSimplexOneEval h2
      rwa [stdSimplexOneEval_geomMk_id, stdSimplexOneEval_geomMk_id] at h2'
    have h4 : ((topSimplexHomeoSubtype 1 (pt k₁)).1 1 : ℝ) =
        (topSimplexHomeoSubtype 1 (pt k₂)).1 1 :=
      congrArg (fun x : StdSimplex ℝ (Fin 2) ↦ (topSimplexHomeoSubtype 1 x).1 1) h3
    have hw₁ : (topSimplexHomeoSubtype 1 (pt k₁)).1 1 = 1 / ((k₁ : ℝ) + 2) :=
      congrArg (fun u : TopSimplexSubtype 1 ↦ u.1 1)
        ((topSimplexHomeoSubtype 1).apply_symm_apply (ptSub k₁))
    have hw₂ : (topSimplexHomeoSubtype 1 (pt k₂)).1 1 = 1 / ((k₂ : ℝ) + 2) :=
      congrArg (fun u : TopSimplexSubtype 1 ↦ u.1 1)
        ((topSimplexHomeoSubtype 1).apply_symm_apply (ptSub k₂))
    have h5 : (1 : ℝ) / ((k₁ : ℝ) + 2) = 1 / ((k₂ : ℝ) + 2) := hw₁.symm.trans (h4.trans hw₂)
    have h6 : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := inv_injective (by simpa only [one_div] using h5)
    exact Nat.cast_injective (add_right_cancel h6)
  have hinf_top : Infinite (X ⟶ SSet.toTop.{0}.obj Y) :=
    Infinite.of_injective emb hinj_emb
  exact hinf_top.not_finite hfin_top

/-- Companion repair for Erratum 12 (`Def:TopRe`): geometric realization `SSet.toTop` is left
adjoint to the singular nerve `TopCat.toSSet` (`geomRealizationAdjSing`). -/
theorem erratum12_geomRealizationAdjSing :
    Nonempty (SSet.toTop.{u} ⊣ TopCat.toSSet.{u}) :=
  ⟨geomRealizationAdjSing⟩

/-! ## Erratum 13: Strict Norm Drop on Simplicial Faces in `Prop:CMetRe` -/

/-- Carrier of `strictNormDropSimpCNSet` at simplex dimension `n`. -/
@[reducible]
def strictNormDropCarrier (n : ℕ) : Type 0 := Fin (n + 1) → Fin 2

/-- Norm on `strictNormDropCarrier n`: `0` on constant maps and `1` on non-constant maps. -/
def strictNormDropNorm (n : ℕ) (α : strictNormDropCarrier n) : ℝ≥0 :=
  if (∀ i : Fin (n + 1), α i = α 0) then 0 else 1

/-- Concrete simplicial classical normed set on `Fin 2` assigning norm `0` to constant
simplices and `1` to non-constant simplices (`Prop:CMetRe` counterexample). -/
def strictNormDropSimpCNSet : SimpCNSetCat.{0} where
  obj n := CNSetCat.of (strictNormDropCarrier n.unop.len) (strictNormDropNorm n.unop.len)
  map {m n} f :=
    { toFun := fun α ↦ show strictNormDropCarrier n.unop.len from
        fun i ↦ (α : strictNormDropCarrier m.unop.len) (f.unop.toOrderHom i)
      val_le' := (cnsetHom_val_le_iff _).mpr fun α ↦ by
        let α' : strictNormDropCarrier m.unop.len := α
        have hL : CNSetCat.norm (X := CNSetCat.of (strictNormDropCarrier n.unop.len)
            (strictNormDropNorm n.unop.len))
            (fun i ↦ α' (f.unop.toOrderHom i)) =
            strictNormDropNorm n.unop.len (fun i ↦ α' (f.unop.toOrderHom i)) :=
          CNSetCat.norm_of _ _ _
        have hR : CNSetCat.norm (X := CNSetCat.of (strictNormDropCarrier m.unop.len)
            (strictNormDropNorm m.unop.len)) α' =
            strictNormDropNorm m.unop.len α' :=
          CNSetCat.norm_of _ _ _
        change CNSetCat.norm (X := CNSetCat.of (strictNormDropCarrier n.unop.len)
            (strictNormDropNorm n.unop.len)) _ ≤
          CNSetCat.norm (X := CNSetCat.of (strictNormDropCarrier m.unop.len)
            (strictNormDropNorm m.unop.len)) α'
        rw [hL, hR]
        dsimp only [strictNormDropNorm]
        split_ifs
        · exact le_rfl
        · exact zero_le_one
        · rename_i h1 h2
          exact False.elim (h1 fun i ↦ (h2 _).trans (h2 _).symm)
        · exact le_rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Erratum 13 (`Prop:CMetRe` proof, `sections/EPMetAndMetRe.tex:530–532`): writing
`ι_{n, ‖S(f)(s)‖, s}` requires `‖s‖ ≤ ‖S(f)(s)‖`. For a simplicial morphism `f : [m] ⟶ [n]`,
however, `S(f)` is norm-nonincreasing (`‖S(f)(s)‖ ≤ ‖s‖`) and can strictly drop the norm: on
`S := strictNormDropSimpCNSet` with `s := id : Fin 2 → Fin 2`, `‖S(δ⁰)(s)‖ = 0 < 1 = ‖s‖`. -/
theorem erratum13_cmetRe_strict_norm_drop :
    ∃ (S : SimpCNSetCat.{0}) (s : (S.obj (op ⦋1⦌)).carrier),
      CNSetCat.norm (X := S.obj (op ⦋0⦌)) ((S.map (SimplexCategory.δ 0).op) s) <
        CNSetCat.norm (X := S.obj (op ⦋1⦌)) s := by
  let s₀ : (strictNormDropSimpCNSet.obj (op ⦋1⦌)).carrier :=
    cast (rfl : strictNormDropCarrier 1 = (strictNormDropSimpCNSet.obj (op ⦋1⦌)).carrier)
      (fun i : Fin 2 ↦ i)
  have hnorm : ∀ (n : ℕ) (y : (strictNormDropSimpCNSet.obj (op ⦋n⦌)).carrier),
      CNSetCat.norm (X := strictNormDropSimpCNSet.obj (op ⦋n⦌)) y =
        strictNormDropNorm n y :=
    fun n y ↦ nonBotENNRealDualEquivNNReal.apply_symm_apply _
  refine ⟨strictNormDropSimpCNSet, s₀, ?_⟩
  have h0 : CNSetCat.norm (X := strictNormDropSimpCNSet.obj (op ⦋0⦌))
      ((strictNormDropSimpCNSet.map (SimplexCategory.δ 0).op) s₀) = 0 := by
    rw [hnorm 0]
    dsimp only [strictNormDropNorm]
    split_ifs with h
    · rfl
    · exact False.elim (h fun i ↦ congrArg _ (Fin.ext (by omega)))
  have h1 : CNSetCat.norm (X := strictNormDropSimpCNSet.obj (op ⦋1⦌)) s₀ = 1 := by
    rw [hnorm 1]
    dsimp only [strictNormDropNorm]
    split_ifs with h
    · have h01 := h 1
      dsimp [s₀] at h01
      exact absurd h01 (by decide)
    · rfl
  rw [h0, h1]
  exact zero_lt_one

/-- Companion repair for Erratum 13 (`Prop:CMetRe`): `‖S(f)(s)‖ ≤ ‖s‖` holds in the opposite
direction for all `f : ⦋m⦌ ⟶ ⦋n⦌`, so `cmetRePsi` transports first along `𝟙 ⦋m⦌` from
`‖S(f)(s)‖` to `‖s‖` and then along `f`, yielding `classicalMetricRealizationNatIsoQuotient`. -/
theorem erratum13_cmetRe_repaired :
    (∀ (S : SimpCNSetCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).carrier),
      CNSetCat.norm (X := S.obj (op ⦋m⦌)) (S.map f.op s) ≤
        CNSetCat.norm (X := S.obj (op ⦋n⦌)) s) ∧
    Nonempty (classicalMetricRealization.{u} ≅ cmetReQuotientFunctor.{u}) :=
  ⟨fun S _ _ f s ↦ (cnsetHom_val_le_iff (S.map f.op)).mp (S.map f.op).val_le' s,
    ⟨classicalMetricRealizationNatIsoQuotient.{u}⟩⟩

/-! ## Erratum 14: Unattained Infimum of Lipschitz Constants When `edist = ⊤` (`Def:Lipschitz`) -/

/-- Two-point extended pseudometric space with `edist x y = ⊤` for `x ≠ y`. -/
@[ext]
structure TwoPtInf : Type where
  /-- Underlying `Fin 2` coordinate. -/
  val : Fin 2
  deriving DecidableEq

/-- Extended pseudometric instance on `TwoPtInf` assigning `⊤` to distinct points. -/
instance instPseudoEMetricSpaceTwoPtInf : PseudoEMetricSpace TwoPtInf where
  edist x y := if x = y then 0 else ⊤
  edist_self x := by simp
  edist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  edist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp [hxy, hyz]

/-- Two-point extended pseudometric space with discrete `0`/`1` distance. -/
@[ext]
structure TwoPtUnit : Type where
  /-- Underlying `Fin 2` coordinate. -/
  val : Fin 2
  deriving DecidableEq

/-- Extended pseudometric instance on `TwoPtUnit` assigning `1` to distinct points. -/
instance instPseudoEMetricSpaceTwoPtUnit : PseudoEMetricSpace TwoPtUnit where
  edist x y := if x = y then 0 else 1
  edist_self x := by simp
  edist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  edist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp [hxy, hyz]
    split_ifs <;> norm_num

/-- Erratum 14 (`Def:Lipschitz` prose, `sections/EPMetAndMetRe.tex:581`): on arbitrary extended
pseudometric spaces (allowing `edist = ⊤`), the infimum `bestLipConst` of all valid Lipschitz
constants need not itself be a Lipschitz constant. For `f : TwoPtInf → TwoPtUnit` sending `⟨i⟩` to
`⟨i⟩`, every `c > 0` is a Lipschitz constant (`1 ≤ c * ⊤ = ⊤`), so `f` is Lipschitz with
`bestLipConst TwoPtInf TwoPtUnit f = 0`, yet `0 * ⊤ = 0 < 1` violates the Lipschitz bound. -/
theorem erratum14_bestLipConst_not_lipschitz_with_inf_edist :
    let f : TwoPtInf → TwoPtUnit := fun x ↦ ⟨x.val⟩
    (∃ c : ℝ≥0, IsLipschitzConst TwoPtInf TwoPtUnit f c) ∧
      bestLipConst TwoPtInf TwoPtUnit f = 0 ∧
      ¬ IsLipschitzConst TwoPtInf TwoPtUnit f (bestLipConst TwoPtInf TwoPtUnit f) := by
  intro f
  have hpos_lip : ∀ c : ℝ≥0, 0 < c → IsLipschitzConst TwoPtInf TwoPtUnit f c := by
    intro c hc x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hfx : f x ≠ f y := fun h ↦ hxy (TwoPtInf.ext (congrArg TwoPtUnit.val h))
      have hne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
      change (if f x = f y then (0 : ℝ≥0∞) else 1) ≤
        (c : ℝ≥0∞) * (if x = y then (0 : ℝ≥0∞) else ⊤)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), ENNReal.mul_top hne]
      exact le_top
  have hbest : bestLipConst TwoPtInf TwoPtUnit f = 0 := by
    refine le_antisymm ?_ zero_le
    by_contra hlt
    have hpos : 0 < bestLipConst TwoPtInf TwoPtUnit f := lt_of_not_ge hlt
    have hle : bestLipConst TwoPtInf TwoPtUnit f ≤ bestLipConst TwoPtInf TwoPtUnit f / 2 :=
      bestLipConst_le (hpos_lip _ (half_pos hpos))
    have hlt2 : bestLipConst TwoPtInf TwoPtUnit f / 2 < bestLipConst TwoPtInf TwoPtUnit f :=
      NNReal.half_lt_self hpos.ne'
    exact hlt2.not_ge hle
  refine ⟨⟨1, hpos_lip 1 zero_lt_one⟩, hbest, fun h0 ↦ ?_⟩
  rw [hbest] at h0
  have h01 := h0 ⟨0⟩ ⟨1⟩
  have hne_inf : (⟨0⟩ : TwoPtInf) ≠ ⟨1⟩ := by decide
  have hne_unit : f ⟨0⟩ ≠ f ⟨1⟩ := by decide
  change (if f ⟨0⟩ = f ⟨1⟩ then (0 : ℝ≥0∞) else 1) ≤
    ((0 : ℝ≥0) : ℝ≥0∞) * (if (⟨0⟩ : TwoPtInf) = ⟨1⟩ then (0 : ℝ≥0∞) else ⊤) at h01
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_unit),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne_inf), ENNReal.coe_zero, zero_mul] at h01
  exact one_ne_zero (le_antisymm h01 zero_le)

/-- Companion repair for Erratum 14 (`Def:Lipschitz`): when the domain `M` has finite extended
distances (`∀ x y : M, edist x y ≠ ⊤`), `bestLipConst M N f` is itself a valid Lipschitz constant
for any Lipschitz map `f : M → N` (`lipschitzWith_bestLipConst_of_ne_top`). -/
theorem erratum14_lipschitzWith_bestLipConst_of_ne_top {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {f : M → N}
    (hfin : ∀ x y : M, edist x y ≠ ⊤) (hne : ∃ c : ℝ≥0, IsLipschitzConst M N f c) :
    IsLipschitzConst M N f (bestLipConst M N f) :=
  lipschitzWith_bestLipConst_of_ne_top hfin hne

end

end Papers.arxiv_2603_03375
