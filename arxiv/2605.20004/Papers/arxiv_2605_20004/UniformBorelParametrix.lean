module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.ParametrixTermsStructure
public import Papers.arxiv_2605_20004.SeparatedSymbolBounds
public import TauCeti.Analysis.Pseudodifferential.AsymptoticSum

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Uniform Borel Parametrix Summation

Deterministic coordinate-derivative bounds on `CoeffExpr.evalSOC`, general `Symbol.sharpTerm`
seminorm bounds, uniform Borel-Ritt asymptotic summation for separated parametrix expansions
`rightInvExpansion`, and explicit remainder estimates in every `Symbol.seminorm` in Lean with
standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `CoeffExpr.maxOrder_iterDeriv_le`, `CoeffExpr.abs_coordinateDeriv_evalSOC_le`: deterministic
  order and pointwise derivative bounds for `CoeffExpr.evalSOC` without Baire category.
* `SatisfiesBoundTable`, `CNBoundsOn`, `coeffBoundTable`: uniform derivative bound tables shared by
  deterministic `(γ, q)` realizations and their `meanSmoothOnClosure` expectations.
* `exists_seminorm_sharpTerm_le`, `exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_table_le`,
  `exists_seminorm_sep_table_le`: uniform `Symbol.seminorm` bounds for `sharpTerm` and separated
  spatial Schwartz compositions.
* `sepParamHomogTerm`, `sepParamSymbol`, `borelCutoffSeq`, `borelSepParamSymbol`,
  `borelSepParamRemainder`, `borelSepParamClassical`, `sepParamPartialSum`: constructive uniform
  Borel-Ritt parametrix and its deterministic remainder seminorm estimates.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: uniform-in-$\omega$ classical
  parametrix symbol construction and remainder bounds under uniform $C^N$ hypotheses.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Deterministic `CoeffExpr` Derivative Bounds and Shared Bound Tables -/

section DeterministicCoeffBounds

/-- Upper bound on the maximum derivative order appearing in `e.iterDeriv w`. -/
theorem CoeffExpr.maxOrder_iterDeriv_le {n : ℕ} (e : CoeffExpr n) (w : List (Fin n)) :
    (e.iterDeriv w).maxOrder ≤ e.maxOrder + w.length := by
  have hderiv : ∀ (f : CoeffExpr n) (j : Fin n), (f.deriv j).maxOrder ≤ f.maxOrder + 1 := by
    intro f j
    induction f with
    | const _ => simp
    | gammaDeriv u => simp
    | gammaInv => simp
    | potDeriv u => simp
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [CoeffExpr.deriv_add, CoeffExpr.maxOrder_add, max_le_iff]
      exact ⟨ih₁.trans (Nat.add_le_add_right (le_max_left _ _) 1),
        ih₂.trans (Nat.add_le_add_right (le_max_right _ _) 1)⟩
    | smul c f ih => simpa using ih
    | mul f₁ f₂ ih₁ ih₂ =>
      simp only [CoeffExpr.deriv_mul, CoeffExpr.maxOrder_add, CoeffExpr.maxOrder_mul, max_le_iff]
      refine ⟨⟨ih₁.trans (Nat.add_le_add_right (le_max_left _ _) 1),
          (le_max_right f₁.maxOrder f₂.maxOrder).trans (Nat.le_add_right _ 1)⟩,
        ⟨(le_max_left f₁.maxOrder f₂.maxOrder).trans (Nat.le_add_right _ 1),
          ih₂.trans (Nat.add_le_add_right (le_max_right _ _) 1)⟩⟩
  induction w with
  | nil => simp
  | cons j js ih =>
    rw [CoeffExpr.iterDeriv_cons, List.length_cons]
    exact (hderiv _ j).trans (by omega)

/-- Deterministic pointwise derivative bound for `e.evalSOC γ q` on `Ω` in terms of `c₀` and
`cNorm` bounds at order `e.maxOrder + w.length`. -/
theorem CoeffExpr.abs_coordinateDeriv_evalSOC_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (e : CoeffExpr n) (w : List (Fin n))
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω} {c₀ G Q : ℝ}
    (hc₀ : 0 < c₀) (hγ_lo : ∀ y : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ y)
    (hG : γ.toSmooth.cNorm hΩ (e.maxOrder + w.length) ≤ G)
    (hQ : q.toSmooth.cNorm hΩ (e.maxOrder + w.length) ≤ Q)
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    |TauCeti.coordinateDeriv w (e.evalSOC γ q).eval x| ≤
      (e.iterDeriv w).boundVal c₀⁻¹ G Q := by
  obtain ⟨η, hη_one, hη_rng⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  let γ_ext := smoothExtConductivity γ η
  let q_ext := smoothExtPotential q η
  have hγ_cd : ContDiff ℝ ∞ γ_ext := contDiff_smoothExtConductivity γ η
  have hq_cd : ContDiff ℝ ∞ q_ext := contDiff_smoothExtPotential q η
  have hγ_ne : ∀ y, γ_ext y ≠ 0 := fun y ↦
    (lt_of_lt_of_le (lt_min one_pos hc₀)
      (smoothExtConductivity_lower γ η hη_rng hc₀ hγ_lo y)).ne'
  have hγ_ev : γ_ext =ᶠ[𝓝 x] γ.eval := smoothExtConductivity_eventuallyEq γ (hη_one x rfl)
  have hq_ev : q_ext =ᶠ[𝓝 x] q.eval := smoothExtPotential_eventuallyEq q (hη_one x rfl)
  have hev : (e.evalSOC γ q).eval =ᶠ[𝓝 x] e.evalExt γ_ext q_ext := by
    filter_upwards [Ω.isOpen.mem_nhds hx, hγ_ev.eventually_nhds, hq_ev.eventually_nhds] with
      y hyΩ hyγ hyq
    exact e.evalSOC_eval_eq hyΩ hyγ hyq
  rw [(hev.coordinateDeriv w).self_of_nhds,
    CoeffExpr.coordinateDeriv_evalExt w e hγ_cd hγ_ne hq_cd x]
  have hγx : c₀ ≤ γ.eval x := by
    simpa [SmoothPosConductivity.eval_of_mem _ hx] using hγ_lo ⟨x, subset_closure hx⟩
  exact (e.iterDeriv w).abs_evalExt_le_boundVal hΩ hx hγ_ev hq_ev (e.maxOrder_iterDeriv_le w)
    hc₀ hγx le_rfl hG hQ

/-- Uniform spatial derivative bound table predicate for maps `f : CoeffExpr n → SmoothOnClosure Ω`.
-/
def SatisfiesBoundTable {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (f : CoeffExpr n → SmoothOnClosure Ω) (B : CoeffExpr n → List (Fin n) → ℝ) : Prop :=
  ∀ e w, ∀ x ∈ Ω, |TauCeti.coordinateDeriv w (f e).eval x| ≤ B e w

/-- Uniform lower conductivity bound and `cNorm` sequence bounds on deterministic `(γ, q)`. -/
def CNBoundsOn {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω)
    (c₀ : ℝ) (G Q : ℕ → ℝ) : Prop :=
  0 < c₀ ∧ (∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) ∧
    (∀ N : ℕ, γ.toSmooth.cNorm hΩ N ≤ G N) ∧ (∀ N : ℕ, q.toSmooth.cNorm hΩ N ≤ Q N)

theorem satisfiesBoundTable_iff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {f : CoeffExpr n → SmoothOnClosure Ω} {B : CoeffExpr n → List (Fin n) → ℝ} :
    SatisfiesBoundTable Ω f B ↔
      ∀ e w, ∀ x ∈ Ω, |TauCeti.coordinateDeriv w (f e).eval x| ≤ B e w := by exact Iff.rfl

theorem SatisfiesBoundTable.bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {f : CoeffExpr n → SmoothOnClosure Ω} {B : CoeffExpr n → List (Fin n) → ℝ}
    (hf : SatisfiesBoundTable Ω f B) (e : CoeffExpr n) (w : List (Fin n))
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    |TauCeti.coordinateDeriv w (f e).eval x| ≤ B e w := by exact hf e w x hx

theorem cnBoundsOn_iff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {hΩ : IsBounded (Ω : Set (CoordinateSpace n))}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {c₀ : ℝ} {G Q : ℕ → ℝ} :
    CNBoundsOn hΩ γ q c₀ G Q ↔
      0 < c₀ ∧ (∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) ∧
        (∀ N : ℕ, γ.toSmooth.cNorm hΩ N ≤ G N) ∧ (∀ N : ℕ, q.toSmooth.cNorm hΩ N ≤ Q N) := by
  exact Iff.rfl

theorem CNBoundsOn.mk {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {hΩ : IsBounded (Ω : Set (CoordinateSpace n))}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {c₀ : ℝ} {G Q : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hγ_lo : ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x)
    (hG : ∀ N : ℕ, γ.toSmooth.cNorm hΩ N ≤ G N)
    (hQ : ∀ N : ℕ, q.toSmooth.cNorm hΩ N ≤ Q N) :
    CNBoundsOn hΩ γ q c₀ G Q := by exact ⟨hc₀, hγ_lo, hG, hQ⟩

/-- Canonical `CoeffExpr` derivative bound table built from `(c₀, G, Q)`. -/
def coeffBoundTable {n : ℕ} (c₀ : ℝ) (G Q : ℕ → ℝ) (e : CoeffExpr n) (w : List (Fin n)) : ℝ :=
  (e.iterDeriv w).boundVal c₀⁻¹ (G (e.maxOrder + w.length)) (Q (e.maxOrder + w.length))

theorem coeffBoundTable_nonneg {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ}
    (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N) (e : CoeffExpr n) (w : List (Fin n)) :
    0 ≤ coeffBoundTable c₀ G Q e w :=
  CoeffExpr.boundVal_nonneg _ (inv_pos.mpr hc₀).le (hG _) (hQ _)

theorem satisfiesBoundTable_evalSOC {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {γ : SmoothPosConductivity Ω}
    {q : SmoothNonnegPotential Ω} {c₀ : ℝ} {G Q : ℕ → ℝ}
    (hB : CNBoundsOn hΩ γ q c₀ G Q) :
    SatisfiesBoundTable Ω (fun e ↦ e.evalSOC γ q) (coeffBoundTable c₀ G Q) :=
  fun e w _ hx ↦ CoeffExpr.abs_coordinateDeriv_evalSOC_le hΩ e w hB.1 hB.2.1
    (hB.2.2.1 _) (hB.2.2.2 _) hx

theorem satisfiesBoundTable_meanEvalSOC {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} {G Q : ℕ → ℝ} (_hG : ∀ N, 0 ≤ G N) (_hQ : ∀ N, 0 ≤ Q N)
    (hae : ∀ᵐ s ∂μ, CNBoundsOn hΩ (γ s) (q s) c₀ G Q) :
    SatisfiesBoundTable Ω
      (fun e ↦ meanSmoothOnClosure hΩ (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e))
      (coeffBoundTable c₀ G Q) := by
  intro e w x hx
  have hucn := CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e
  rw [coordinateDeriv_meanSmoothOnClosure_eval hΩ hucn w hx]
  have hc₀ : 0 < c₀ := by
    by_contra! hle
    have hemp : ∀ᵐ s ∂μ, False := hae.mono fun s hs ↦ hle.not_gt hs.1
    exact absurd (by simpa using hemp) (IsProbabilityMeasure.ne_zero μ)
  have hbd : ∀ᵐ s ∂μ, |TauCeti.coordinateDeriv w (e.evalSOC (γ s) (q s)).eval x| ≤
      coeffBoundTable c₀ G Q e w :=
    hae.mono fun s hs ↦ satisfiesBoundTable_evalSOC hΩ hs e w x hx
  have hmeas : Measurable fun s ↦ TauCeti.coordinateDeriv w (e.evalSOC (γ s) (q s)).eval x := by
    have heq : (fun s ↦ TauCeti.coordinateDeriv w (e.evalSOC (γ s) (q s)).eval x) =
        fun s ↦ ((e.evalSOC (γ s) (q s)).iteratedCoordDeriv w).eval x :=
      funext fun s ↦ (SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w _ hx).symm
    rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      ((SmoothOnClosure.continuous_iteratedCoordDeriv w).measurable.comp hucn.1)
  have hint : Integrable (fun s ↦ TauCeti.coordinateDeriv w (e.evalSOC (γ s) (q s)).eval x) μ :=
    (integrable_const (coeffBoundTable c₀ G Q e w)).mono' hmeas.aestronglyMeasurable
      (hbd.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
    (integrable_const (coeffBoundTable c₀ G Q e w))
    (hbd.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)).trans_eq ?_)
  simp

end DeterministicCoeffBounds

/-! ### 2. `Symbol.sharpTerm` and Separated Spatial Seminorm Bounds -/

section SeminormLemmas

private lemma seminorm_sum_le_ubp {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {ι : Type*} (s : Finset ι) (f : ι → Symbol n ℂ ℂ m) :
    Symbol.seminorm K α β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Symbol.seminorm K α β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add (Symbol.seminorm K α β) _ _).trans (add_le_add_right ih _)

private lemma seminorm_list_sum_le_ubp {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (l : List (Symbol n ℂ ℂ m)) :
    Symbol.seminorm K α β l.sum ≤ (l.map (Symbol.seminorm K α β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (map_add_le_add (Symbol.seminorm K α β) a l.sum).trans (by linarith)

/-- Uniform seminorm bound on `Symbol.sharpTerm a b k` in terms of finitely many seminorms of `a`
and `b`. -/
theorem exists_seminorm_sharpTerm_le {n : ℕ} :
    ∀ (k : ℕ) (m₁ m₂ : ℝ) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ (t₁ t₂ : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
        ∀ (a : Symbol n ℂ ℂ m₁) (b : Symbol n ℂ ℂ m₂),
          Symbol.seminorm K α β (a.sharpTerm b k) ≤
            C * (∑ p ∈ t₁, Symbol.seminorm K p.1 p.2 a) *
              (∑ q ∈ t₂, Symbol.seminorm K q.1 q.2 b)
  | 0, m₁, m₂, K, α, β => by
    classical
    let t₁' : Finset (List (Fin n) × List (Fin n)) :=
      (α.sublists'.revzip.map Prod.fst).toFinset ×ˢ (β.sublists'.revzip.map Prod.fst).toFinset
    let t₂' : Finset (List (Fin n) × List (Fin n)) :=
      (α.sublists'.revzip.map Prod.snd).toFinset ×ˢ (β.sublists'.revzip.map Prod.snd).toFinset
    refine ⟨t₁', t₂', ((α.sublists'.revzip.length * β.sublists'.revzip.length : ℕ) : ℝ),
      by positivity, fun a b ↦ ?_⟩
    rw [Symbol.sharpTerm_zero]
    refine (Symbol.seminorm_inclusion_le _ K α β (a.comp b)).trans ?_
    refine (Symbol.seminorm_comp_le K α β a b).trans ?_
    let SA := ∑ p ∈ t₁', Symbol.seminorm K p.1 p.2 a
    let SB := ∑ q ∈ t₂', Symbol.seminorm K q.1 q.2 b
    have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hterm : ∀ t ∈ β.sublists'.revzip, ∀ s ∈ α.sublists'.revzip,
        Symbol.seminorm K s.1 t.1 a * Symbol.seminorm K s.2 t.2 b ≤ SA * SB := fun t ht s hs ↦ by
      have ha_le : Symbol.seminorm K s.1 t.1 a ≤ SA :=
        Finset.single_le_sum (f := fun p : List (Fin n) × List (Fin n) ↦
            Symbol.seminorm K p.1 p.2 a) (a := (s.1, t.1))
          (fun _ _ ↦ apply_nonneg _ _)
          (Finset.mem_product.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩),
            List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)⟩)
      have hb_le : Symbol.seminorm K s.2 t.2 b ≤ SB :=
        Finset.single_le_sum (f := fun q : List (Fin n) × List (Fin n) ↦
            Symbol.seminorm K q.1 q.2 b) (a := (s.2, t.2))
          (fun _ _ ↦ apply_nonneg _ _)
          (Finset.mem_product.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩),
            List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)⟩)
      exact mul_le_mul ha_le hb_le (apply_nonneg _ _) hSA
    have hrow : ∀ t ∈ β.sublists'.revzip,
        (α.sublists'.revzip.map fun s ↦
          Symbol.seminorm K s.1 t.1 a * Symbol.seminorm K s.2 t.2 b).sum ≤
          (α.sublists'.revzip.length : ℝ) * (SA * SB) := fun t ht ↦ by
      have hconst : (α.sublists'.revzip.map fun _ ↦ SA * SB).sum =
          (α.sublists'.revzip.length : ℝ) * (SA * SB) := by
        simp [List.sum_replicate]
      rw [← hconst]
      refine List.sum_le_sum fun s hs ↦ hterm t ht s hs
    have hfull : (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
        Symbol.seminorm K s.1 t.1 a * Symbol.seminorm K s.2 t.2 b).sum).sum ≤
        (β.sublists'.revzip.length : ℝ) * ((α.sublists'.revzip.length : ℝ) * (SA * SB)) := by
      have hconst : (β.sublists'.revzip.map fun _ ↦
          (α.sublists'.revzip.length : ℝ) * (SA * SB)).sum =
          (β.sublists'.revzip.length : ℝ) * ((α.sublists'.revzip.length : ℝ) * (SA * SB)) := by
        simp [List.sum_replicate]
      rw [← hconst]
      exact List.sum_le_sum fun t ht ↦ hrow t ht
    exact hfull.trans_eq (by push_cast; ring)
  | k + 1, m₁, m₂, K, α, β => by
    classical
    obtain ⟨t₁₀, t₂₀, C₀, hC₀, ih⟩ :=
      exists_seminorm_sharpTerm_le k (m₁ - 1) m₂ K α β
    let t₁ : Finset (List (Fin n) × List (Fin n)) :=
      (Finset.univ : Finset (Fin n)).biUnion fun j ↦
        t₁₀.image fun p ↦ (p.1, p.2 ++ [j])
    let t₂ : Finset (List (Fin n) × List (Fin n)) :=
      (Finset.univ : Finset (Fin n)).biUnion fun j ↦
        t₂₀.image fun q ↦ (q.1 ++ [j], q.2)
    let cNorm : ℝ := ‖(-Complex.I / (k + 1 : ℂ))‖
    refine ⟨t₁, t₂, cNorm * n * C₀, by positivity, fun a b ↦ ?_⟩
    rw [Symbol.sharpTerm_succ]
    refine (Symbol.seminorm_inclusion_le _ K α β _).trans ?_
    rw [map_smul_eq_mul]
    let SA := ∑ p ∈ t₁, Symbol.seminorm K p.1 p.2 a
    let SB := ∑ q ∈ t₂, Symbol.seminorm K q.1 q.2 b
    have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hj_le : ∀ j : Fin n,
        Symbol.seminorm K α β ((Symbol.frequencyDeriv j a).sharpTerm (Symbol.spatialDeriv j b) k) ≤
          C₀ * SA * SB := fun j ↦ by
      refine (ih (Symbol.frequencyDeriv j a) (Symbol.spatialDeriv j b)).trans ?_
      have h1 : ∑ p ∈ t₁₀, Symbol.seminorm K p.1 p.2 (Symbol.frequencyDeriv j a) ≤ SA := by
        simp_rw [Symbol.seminorm_frequencyDeriv]
        have hinj : Set.InjOn (fun p : List (Fin n) × List (Fin n) ↦ (p.1, p.2 ++ [j])) t₁₀ :=
          fun p₁ _ p₂ _ h ↦ by
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext h1 (List.append_cancel_right h2)
        calc ∑ p ∈ t₁₀, Symbol.seminorm K p.1 (p.2 ++ [j]) a
            = ∑ p ∈ t₁₀.image (fun p ↦ (p.1, p.2 ++ [j])),
                Symbol.seminorm K p.1 p.2 a :=
              (Finset.sum_image (f := fun p : List (Fin n) × List (Fin n) ↦
                Symbol.seminorm K p.1 p.2 a) hinj).symm
          _ ≤ SA := Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hp ↦ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hp⟩)
              (fun _ _ _ ↦ apply_nonneg _ _)
      have h2 : ∑ q ∈ t₂₀, Symbol.seminorm K q.1 q.2 (Symbol.spatialDeriv j b) ≤ SB := by
        simp_rw [Symbol.seminorm_spatialDeriv]
        have hinj : Set.InjOn (fun q : List (Fin n) × List (Fin n) ↦ (q.1 ++ [j], q.2)) t₂₀ :=
          fun q₁ _ q₂ _ h ↦ by
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext (List.append_cancel_right h1) h2
        calc ∑ q ∈ t₂₀, Symbol.seminorm K (q.1 ++ [j]) q.2 b
            = ∑ q ∈ t₂₀.image (fun q ↦ (q.1 ++ [j], q.2)),
                Symbol.seminorm K q.1 q.2 b :=
              (Finset.sum_image (f := fun q : List (Fin n) × List (Fin n) ↦
                Symbol.seminorm K q.1 q.2 b) hinj).symm
          _ ≤ SB := Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hq ↦ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hq⟩)
              (fun _ _ _ ↦ apply_nonneg _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₀) h2
        (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mul_nonneg hC₀ hSA)
    have hsum_bd : ∑ j : Fin n, Symbol.seminorm K α β
        ((Symbol.frequencyDeriv j a).sharpTerm (Symbol.spatialDeriv j b) k) ≤
        n * (C₀ * SA * SB) := by
      refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left
      ((seminorm_sum_le_ubp K α β Finset.univ _).trans hsum_bd)
      (norm_nonneg (-Complex.I / (k + 1 : ℂ)))).trans_eq ?_
    dsimp only [cNorm, SA, SB]
    ring

private lemma exists_bound_norm_iteratedFDeriv_test_ubp {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η : 𝓓(Ω, ℝ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ m, ∀ x : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (η : _ → ℝ) x‖ ≤ B := by
  have hbd : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ x : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (η : _ → ℝ) x‖ ≤ B_i := fun i ↦ by
    obtain ⟨M, hM⟩ := η.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ((η.contDiff.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    refine ⟨max 0 M, le_max_left 0 M, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (η : CoordinateSpace n → ℝ)
    · simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (hM x hx).trans (le_max_right 0 M)
    · have h0 : (η : CoordinateSpace n → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
      have hd : iteratedFDeriv ℝ i (η : CoordinateSpace n → ℝ) x = 0 := by
        rw [(h0.iteratedFDeriv ℝ i).self_of_nhds]; simp
      rw [hd, norm_zero]
      exact le_max_left 0 M
  choose B hB0 hB using hbd
  refine ⟨∑ i ∈ Finset.range (m + 1), B i, Finset.sum_nonneg fun i _ ↦ hB0 i, fun i hi x ↦ ?_⟩
  exact (hB i x).trans (Finset.single_le_sum (fun j _ ↦ hB0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private lemma norm_coordinateDeriv_mulSmoothSchwartz_table_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η : 𝓓(Ω, ℝ)) (α : List (Fin n))
    (B : List (Fin n) → ℝ) (hB : ∀ w, 0 ≤ B w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      (∀ w : List (Fin n), w.length ≤ α.length → ∀ x ∈ Ω,
        |TauCeti.coordinateDeriv w k.eval x| ≤ B w) →
      ∀ x : CoordinateSpace n,
        ‖TauCeti.coordinateDeriv α (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) x‖ ≤ C := by
  obtain ⟨B_η, hBη0, hBη⟩ := exists_bound_norm_iteratedFDeriv_test_ubp η α.length
  let B_k : ℝ := ∑ i ∈ Finset.range (α.length + 1),
    ∑ w : Fin i → Fin n, B (List.ofFn w)
  have hBk0 : 0 ≤ B_k := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun w _ ↦ hB _
  let C : ℝ := (∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ)) * (B_k * B_η)
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg hBk0 hBη0),
    fun k hk x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · have hfun : (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) =
        Complex.ofRealCLM ∘ (fun y ↦ k.eval y * η y) := by
      ext y; simp
    have hcd_real : ContDiff ℝ ∞ fun y ↦ k.eval y * η y :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
        k.contDiffOn_eval η.contDiff.contDiffOn Ω.isOpen η.tsupport_subset
    have hcd_C : ContDiff ℝ α.length fun y ↦ (mulSmoothSchwartz k η y : ℂ) := by
      rw [hfun]; exact (Complex.ofRealCLM.contDiff.comp hcd_real).of_le (by simp)
    have hnorm_ofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one fun r ↦ by simp
    refine (TauCeti.norm_coordinateDeriv_le α hcd_C x).trans ?_
    rw [hfun]
    refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (hcd_real.contDiffAt.of_le (by simp)) le_rfl).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hnorm_ofReal).trans ?_
    rw [← iteratedFDerivWithin_of_isOpen α.length Ω.isOpen hx]
    refine (norm_iteratedFDerivWithin_mul_le k.contDiffOn_eval η.contDiff.contDiffOn
      Ω.isOpen.uniqueDiffOn hx (by simp)).trans ?_
    have hk_bound : ∀ i ≤ α.length,
        ‖iteratedFDerivWithin ℝ i k.eval (Ω : Set (CoordinateSpace n)) x‖ ≤ B_k := fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i Ω.isOpen hx]
      obtain ⟨ψ, hψ_one, -⟩ :=
        exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
      let k_loc : CoordinateSpace n → ℝ := fun y ↦ ψ y • k.eval y
      have hk_loc : ContDiff ℝ ∞ k_loc :=
        k.contDiffOn_eval.contDiff_smul_of_tsupport_subset Ω.isOpen
          ψ.contDiff.contDiffOn ψ.tsupport_subset
      have heq_k : k_loc =ᶠ[𝓝 x] k.eval :=
        (hψ_one x rfl).mono fun y hy ↦ by simp [k_loc, hy]
      rw [(heq_k.symm.iteratedFDeriv ℝ i).eq_of_nhds]
      refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hk_loc.of_le (mod_cast le_top)) x).trans ?_
      have hsum_i : ∑ r : Fin i → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) k_loc x‖ ≤
          ∑ r : Fin i → Fin n, B (List.ofFn r) := Finset.sum_le_sum fun r _ ↦ by
        rw [Real.norm_eq_abs, (heq_k.coordinateDeriv (List.ofFn r)).eq_of_nhds]
        exact hk (List.ofFn r) (by simpa using hi) x hx
      refine hsum_i.trans (Finset.single_le_sum (f := fun j ↦ ∑ w : Fin j → Fin n, B (List.ofFn w))
        (fun j _ ↦ Finset.sum_nonneg fun w _ ↦ hB _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have hterm : ∀ i ∈ Finset.range (α.length + 1),
        (α.length.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i k.eval (Ω : Set (CoordinateSpace n)) x‖ *
            ‖iteratedFDerivWithin ℝ (α.length - i) (η : _ → ℝ) (Ω : Set (CoordinateSpace n)) x‖ ≤
          (α.length.choose i : ℝ) * (B_k * B_η) := fun i hi ↦ by
      have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen (α.length - i) Ω.isOpen hx, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hk_bound i hi_le)
        (hBη (α.length - i) (Nat.sub_le _ _) x) (norm_nonneg _) hBk0) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul]
  · have hzero : (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) =ᶠ[𝓝 x] 0 := by
      have hnt : x ∉ tsupport (η : CoordinateSpace n → ℝ) := fun h ↦ hx (η.tsupport_subset h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnt] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [(hzero.coordinateDeriv α).self_of_nhds, TauCeti.coordinateDeriv_zero, Pi.zero_apply,
      norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg hBk0 hBη0)

/-- Uniform `Symbol.seminorm` bound on `Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)` from a
spatial coordinate-derivative bound table `B`. -/
theorem exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_table_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ))
    (α β : List (Fin n)) (B : List (Fin n) → ℝ) (hB : ∀ w, 0 ≤ B w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      (∀ w : List (Fin n), w.length ≤ α.length → ∀ x ∈ Ω,
        |TauCeti.coordinateDeriv w k.eval x| ≤ B w) →
      Symbol.seminorm K α β (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) ≤ C := by
  by_cases hβ : β = []
  · subst hβ
    obtain ⟨C, hC0, hC⟩ := norm_coordinateDeriv_mulSmoothSchwartz_table_le η α B hB
    refine ⟨C, hC0, fun k hk ↦ Symbol.seminorm_le_bound K α [] _ hC0 fun x _ _ ↦ ?_⟩
    let f : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
      fun y ↦ (mulSmoothSchwartz k η y : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hcoeff : (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).coefficient =
        fun p ↦ f p.1 := funext fun ⟨_, _⟩ ↦ by simp [f, Symbol.coefficient_ofSpatialSchwartz]
    rw [hcoeff, TauCeti.mixedDeriv_nil_comp_fst f]
    let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    have hL : f = L ∘ (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) :=
      funext fun y ↦ by simp [f, L, ContinuousLinearMap.smulRight_apply]
    rw [hL, L.coordinateDeriv_comp_left α ((mulSmoothSchwartz k η).smooth ⊤ |>.of_le (by simp)) x]
    simp only [L, ContinuousLinearMap.smulRight_apply, List.length_nil, Nat.cast_zero, sub_zero,
      norm_smul, ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id, mul_one, zero_div,
      Real.rpow_zero]
    exact hC k hk x
  · refine ⟨0, le_rfl, fun k _ ↦ Symbol.seminorm_le_bound K α β _ le_rfl fun x _ ξ ↦ ?_⟩
    let f : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
      fun y ↦ (mulSmoothSchwartz k η y : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hcoeff : (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).coefficient =
        fun p ↦ f p.1 := funext fun ⟨_, _⟩ ↦ by simp [f, Symbol.coefficient_ofSpatialSchwartz]
    rw [hcoeff, TauCeti.mixedDeriv_comp_fst f α hβ x ξ, norm_zero, zero_mul]

/-- Uniform `Symbol.seminorm` bound on `(Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).comp
f_sym` from a spatial coordinate-derivative bound table `B`. -/
theorem exists_seminorm_sep_table_le {n : ℕ} {d : ℝ}
    {Ω : Opens (CoordinateSpace n)} (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ))
    (f_sym : Symbol n ℂ ℂ d) (α β : List (Fin n)) (B : List (Fin n) → ℝ) (hB : ∀ w, 0 ≤ B w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      (∀ w : List (Fin n), w.length ≤ α.length → ∀ x ∈ Ω,
        |TauCeti.coordinateDeriv w k.eval x| ≤ B w) →
      Symbol.seminorm K α β
        ((Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).comp f_sym) ≤ C := by
  let S_α := α.sublists'.revzip
  have hlen : ∀ s ∈ S_α, s.1.length ≤ α.length := fun s hs ↦ by
    have h := (List.revzip_sublists' α s.1 s.2 hs).length_eq
    rw [List.length_append] at h
    omega
  have hsp : ∀ s ∈ S_α, ∀ β₁ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      (∀ w : List (Fin n), w.length ≤ α.length → ∀ x ∈ Ω,
        |TauCeti.coordinateDeriv w k.eval x| ≤ B w) →
      Symbol.seminorm K s.1 β₁ (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) ≤ C :=
    fun s hs β₁ ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_table_le
      K η s.1 β₁ B hB
    exact ⟨C, hC0, fun k hk ↦ hC k fun w hw x hx ↦ hk w (hw.trans (hlen s hs)) x hx⟩
  choose C_sp hC_sp0 hC_sp using fun s : {s : List (Fin n) × List (Fin n) // s ∈ S_α} ↦
    fun β₁ : List (Fin n) ↦ hsp s.1 s.2 β₁
  let C : ℝ := (β.sublists'.revzip.map fun t ↦ (S_α.attach.map fun s ↦
    C_sp s t.1 * Symbol.seminorm K s.1.2 t.2 f_sym).sum).sum
  have hC0 : 0 ≤ C := List.sum_nonneg fun _ ht ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    exact List.sum_nonneg fun _ hs ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
      exact mul_nonneg (hC_sp0 s t.1) (apply_nonneg _ _)
  refine ⟨C, hC0, fun k hk ↦ (Symbol.seminorm_comp_le K α β _ f_sym).trans ?_⟩
  have hattach : ∀ t : List (Fin n) × List (Fin n),
      (S_α.map fun s ↦
        Symbol.seminorm K s.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
          Symbol.seminorm K s.2 t.2 f_sym).sum =
      (S_α.attach.map fun s ↦
        Symbol.seminorm K s.1.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
          Symbol.seminorm K s.1.2 t.2 f_sym).sum := fun t ↦
    congrArg List.sum (List.attach_map_val (l := S_α)).symm
  calc (β.sublists'.revzip.map fun t ↦ (S_α.map fun s ↦
          Symbol.seminorm K s.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
            Symbol.seminorm K s.2 t.2 f_sym).sum).sum
      = (β.sublists'.revzip.map fun t ↦ (S_α.attach.map fun s ↦
          Symbol.seminorm K s.1.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
            Symbol.seminorm K s.1.2 t.2 f_sym).sum).sum :=
        congrArg List.sum (List.map_congr_left fun t _ ↦ hattach t)
    _ ≤ C := List.sum_le_sum fun t _ ↦ List.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_right (hC_sp s t.1 k hk) (apply_nonneg _ _)

end SeminormLemmas

/-! ### 3. Separated Parametrix Terms and Uniform Borel-Ritt Summation -/

section BorelParametrix

private def spatialMulHomogSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) {d : ℝ} (pf : PureFreqHomog n d) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d :=
  HomogeneousSymbol.mk'
    (fun p ↦ (mulSmoothSchwartz k η p.1 : ℂ) • pf.sym.coefficient p)
    (((mulSmoothSchwartz k η).smooth ⊤).comp contDiff_fst |>.contDiffOn.smul
      pf.sym.contDiffOn_coefficient)
    (fun x ξ _ t ht ↦ by dsimp only; rw [pf.sym.homogeneous x ξ t ht, smul_comm])

private lemma coefficient_spatialMulHomogSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) {d : ℝ} (pf : PureFreqHomog n d)
    (x ξ : CoordinateSpace n) :
    (spatialMulHomogSymbol k η pf).coefficient (x, ξ) =
      (mulSmoothSchwartz k η x : ℂ) • pf.sym.coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · exact HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Localized `k`-th homogeneous parametrix term associated with a coefficient-expression map
`f : CoeffExpr n → SmoothOnClosure Ω` and spatial cutoff `η : 𝓓(Ω, ℝ)`. -/
def sepParamHomogTerm {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) (k : ℕ) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ (-2 - k) :=
  ((rightInvExpansion n k).map fun p ↦ spatialMulHomogSymbol (f p.1) η p.2).sum

theorem coefficient_sepParamHomogTerm {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) (k : ℕ) (x ξ : CoordinateSpace n) :
    (sepParamHomogTerm f η k).coefficient (x, ξ) =
      ((rightInvExpansion n k).map fun p ↦
        (mulSmoothSchwartz (f p.1) η x : ℂ) • p.2.sym.coefficient (x, ξ)).sum := by
  rw [sepParamHomogTerm]
  induction rightInvExpansion n k with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, HomogeneousSymbol.coefficient_add, Pi.add_apply,
      coefficient_spatialMulHomogSymbol, ih]

/-- Separated `k`-th parametrix `Symbol` of order `-2 - k` localized by `η` and cut off at high
frequencies by `χ₀`. -/
def sepParamSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (k : ℕ) : Symbol n ℂ ℂ (-2 - k) :=
  Symbol.inclusion (by linarith : (0 : ℝ) + (-2 - k) ≤ -2 - k)
    (((rightInvExpansion n k).map fun p ↦
      (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (f p.1) η)).comp
        (p.2.cutoffSymbol2 χ₀)).sum)

theorem coefficient_sepParamSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (k : ℕ) (x ξ : CoordinateSpace n) :
    (sepParamSymbol f η χ₀ k).coefficient (x, ξ) =
      χ₀ ((1 / 2 : ℝ) • ξ) • (sepParamHomogTerm f η k).coefficient (x, ξ) := by
  rw [sepParamSymbol, Symbol.coefficient_inclusion, coefficient_sepParamHomogTerm]
  induction rightInvExpansion n k with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz,
      PureFreqHomog.coefficient_cutoffSymbol2, ih, smul_add]
    congr 1
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    exact smul_comm _ _ _

theorem coefficient_sepParamSymbol_eq_zero_of_notMem {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (k : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (sepParamSymbol f η χ₀ k).coefficient (x, ξ) = 0 := by
  have hη : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [coefficient_sepParamSymbol, coefficient_sepParamHomogTerm]
  have hsum : ((rightInvExpansion n k).map fun p ↦
      (mulSmoothSchwartz (f p.1) η x : ℂ) • p.2.sym.coefficient (x, ξ)).sum = 0 := by
    simp [mulSmoothSchwartz_apply, hη]
  rw [hsum, smul_zero]

/-- Deterministic `Symbol.seminorm` bound on `sepParamSymbol f η χ₀ k` depending only on the bound
table `B`. -/
theorem exists_seminorm_sepParamSymbol_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (k : ℕ) (α β : List (Fin n)) (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      Symbol.seminorm K α β (sepParamSymbol f η χ₀ k) ≤ C := by
  choose Cp hCp0 hCp using fun p : CoeffExpr n × PureFreqHomog n (-2 - k) ↦
    exists_seminorm_sep_table_le K η (p.2.cutoffSymbol2 χ₀) α β (B p.1) (hB p.1)
  refine ⟨((rightInvExpansion n k).map Cp).sum,
    List.sum_nonneg fun c hc ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hc; exact hCp0 p,
    fun f hf ↦ ?_⟩
  rw [sepParamSymbol]
  refine (Symbol.seminorm_inclusion_le _ K α β _).trans
    ((seminorm_list_sum_le_ubp K α β _).trans ?_)
  rw [List.map_map]
  exact List.sum_le_sum fun p _ ↦ hCp p (f p.1) fun w _ x hx ↦ hf p.1 w x hx

private def dilatedCutoffUbp {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t) : Symbol n W W 0 where
  coefficient p :=
    χ (t⁻¹ • p.2) • (Symbol.const (ContinuousLinearMap.id ℂ W) : Symbol n W W 0).coefficient p
  contDiff_coefficient := (Symbol.const _).contDiff_cutoff_smul_coefficient χ t
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := (Symbol.const (ContinuousLinearMap.id ℂ W) : Symbol n W W 0)
      |>.exists_norm_mixedDeriv_cutoff_smul_le χ hK α β
    exact ⟨C, hC0, fun x hx ξ ↦ by simpa using hC t ht 0 le_rfl x hx ξ⟩

private lemma exists_dilatedCutoff_bound_on_closedBall {n : ℕ}
    (χ : FrequencyCutoff (CoordinateSpace n)) (j : ℕ) (α β : List (Fin n)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ x ∈ closedBall (0 : CoordinateSpace n) j, ∀ ξ,
      ‖TauCeti.mixedDeriv α β
        (fun p : CoordinateSpace n × CoordinateSpace n ↦
          χ (t⁻¹ • p.2) • ContinuousLinearMap.id ℂ ℂ) x ξ‖ ≤
        D * t⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((1 - (β.length : ℝ)) / 2) := by
  obtain ⟨C, hC0, hC⟩ := (Symbol.const (ContinuousLinearMap.id ℂ ℂ) : Symbol n ℂ ℂ 0)
    |>.exists_norm_mixedDeriv_cutoff_smul_le χ (isCompact_closedBall 0 j) α β
  refine ⟨C, hC0, fun {t} ht x hx ξ ↦ ?_⟩
  have h := hC t ht 1 zero_le_one x hx ξ
  simpa [zero_sub, Real.rpow_neg_one, mul_assoc] using h

private def wordsUpTo (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | m + 1 => wordsUpTo n m ++ (List.finRange n).flatMap fun j ↦
      (wordsUpTo n m).map fun w ↦ j :: w

private lemma mem_wordsUpTo {n m : ℕ} {w : List (Fin n)} :
    w.length ≤ m → w ∈ wordsUpTo n m := by
  induction m generalizing w with
  | zero =>
    intro hw
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst this; simp [wordsUpTo]
  | succ m ih =>
    intro hw
    cases w with
    | nil =>
      rw [wordsUpTo]; exact List.mem_append_left _ (ih (Nat.zero_le m))
    | cons j js =>
      rw [wordsUpTo]
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j,
        List.mem_map.2 ⟨js, ih (by simpa using hw), rfl⟩⟩)

private def borelCutoffSeqAux {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) (j : ℕ) : ℝ :=
  let K : Compacts (CoordinateSpace n) := ⟨closedBall 0 j, isCompact_closedBall 0 j⟩
  let W := wordsUpTo n j
  let D_fn := fun s s' ↦ (exists_dilatedCutoff_bound_on_closedBall χ_b j s s').choose
  let M_fn := fun s s' ↦ (exists_seminorm_sepParamSymbol_le K η χ₀ j s s' B hB).choose
  let C_pair := fun (α β : List (Fin n)) ↦
    (β.sublists'.revzip.map fun s' ↦ (α.sublists'.revzip.map fun s ↦
      D_fn s.1 s'.1 * M_fn s.2 s'.2).sum).sum
  let C_j := (W.map fun α ↦ (W.map fun β ↦ C_pair α β).sum).sum
  max ((j : ℝ) + 1) (2 ^ j * C_j)

/-- Deterministic cutoff radius `t j ≥ j + 1` ensuring `(1/2)^j` decay on `closedBall 0 j`
simultaneously for every `f` satisfying the bound table `B`. -/
@[irreducible]
def borelCutoffSeq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) (j : ℕ) : ℝ :=
  borelCutoffSeqAux η χ₀ χ_b B hB j

private lemma borelCutoffSeq_eq_aux {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) (j : ℕ) :
    borelCutoffSeq η χ₀ χ_b B hB j = borelCutoffSeqAux η χ₀ χ_b B hB j := by
  unfold borelCutoffSeq; rfl

theorem le_borelCutoffSeq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) (j : ℕ) :
    (j : ℝ) + 1 ≤ borelCutoffSeq η χ₀ χ_b B hB j := by
  rw [borelCutoffSeq_eq_aux]; exact le_max_left _ _

private lemma one_le_borelCutoffSeq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) (j : ℕ) :
    1 ≤ borelCutoffSeq η χ₀ χ_b B hB j := by
  linarith [le_borelCutoffSeq η χ₀ χ_b B hB j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma list_le_sum_of_mem_nonneg {l : List ℝ} (hl : ∀ r ∈ l, 0 ≤ r) {x : ℝ} (hx : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_add_of_nonneg_right (List.sum_nonneg fun r hr ↦ hl r (List.mem_cons_of_mem x hr))
    · exact (ih (fun r hr ↦ hl r (List.mem_cons_of_mem a hr)) hx').trans
        (le_add_of_nonneg_left (hl a List.mem_cons_self))

private lemma borelCutoffSeq_decay {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (j : ℕ)
    {α β : List (Fin n)} (hα : α.length ≤ j) (hβ : β.length ≤ j)
    {x : CoordinateSpace n} (hx : x ∈ closedBall (0 : CoordinateSpace n) j)
    (ξ : CoordinateSpace n) :
    ‖TauCeti.mixedDeriv α β (fun p ↦ χ_b ((borelCutoffSeq η χ₀ χ_b B hB j)⁻¹ • p.2) •
        (sepParamSymbol f η χ₀ j).coefficient p) x ξ‖ ≤
      (1 / 2 : ℝ) ^ j * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (j : ℝ)) + 1 - β.length) / 2) := by
  let K : Compacts (CoordinateSpace n) := ⟨closedBall 0 j, isCompact_closedBall 0 j⟩
  let t := borelCutoffSeq η χ₀ χ_b B hB j
  have ht1 : 1 ≤ t := one_le_borelCutoffSeq η χ₀ χ_b B hB j
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  let D_fn := fun s s' ↦ (exists_dilatedCutoff_bound_on_closedBall χ_b j s s').choose
  let M_fn := fun s s' ↦ (exists_seminorm_sepParamSymbol_le K η χ₀ j s s' B hB).choose
  have hD0 : ∀ s s', 0 ≤ D_fn s s' :=
    fun s s' ↦ (exists_dilatedCutoff_bound_on_closedBall χ_b j s s').choose_spec.1
  have hD : ∀ s s', ‖TauCeti.mixedDeriv s s' (fun p : CoordinateSpace n × CoordinateSpace n ↦
      χ_b (t⁻¹ • p.2) • ContinuousLinearMap.id ℂ ℂ) x ξ‖ ≤
      (t⁻¹ * D_fn s s') * (1 + ‖ξ‖ ^ 2) ^ ((1 - (s'.length : ℝ)) / 2) := fun s s' ↦ by
    have h := (exists_dilatedCutoff_bound_on_closedBall χ_b j s s').choose_spec.2 ht1 x hx ξ
    exact h.trans_eq (by ring)
  have hM : ∀ s s', ‖TauCeti.mixedDeriv s s' (sepParamSymbol f η χ₀ j).coefficient x ξ‖ ≤
      M_fn s s' * (1 + ‖ξ‖ ^ 2) ^ ((-2 - (j : ℝ) - (s'.length : ℝ)) / 2) := fun s s' ↦ by
    have hm1 := Symbol.le_seminorm K s s' (sepParamSymbol f η χ₀ j) hx ξ
    have hm2 := (exists_seminorm_sepParamSymbol_le K η χ₀ j s s' B hB).choose_spec.2 f hf
    exact hm1.trans (mul_le_mul_of_nonneg_right hm2 (rpow_weight_pos ξ _).le)
  have hχ_cd : ContDiff ℝ ∞
      (fun p : CoordinateSpace n × CoordinateSpace n ↦
        χ_b (t⁻¹ • p.2) • ContinuousLinearMap.id ℂ ℂ) :=
    (χ_b.contDiff.comp (contDiff_snd.const_smul t⁻¹)).smul contDiff_const
  have hcomp := Symbol.norm_mixedDeriv_comp_le (m' := (1 : ℝ)) (m := -2 - (j : ℝ))
    hχ_cd (sepParamSymbol f η χ₀ j).contDiff_coefficient
    (C := fun s s' ↦ t⁻¹ * D_fn s s') (D := M_fn) hD hM α β
  have hfun : (fun p : CoordinateSpace n × CoordinateSpace n ↦
      χ_b (t⁻¹ • p.2) • (sepParamSymbol f η χ₀ j).coefficient p) =
      fun p ↦ (χ_b (t⁻¹ • p.2) • ContinuousLinearMap.id ℂ ℂ).comp
        ((sepParamSymbol f η χ₀ j).coefficient p) := funext fun p ↦ by simp
  let C_pair := (β.sublists'.revzip.map fun s' ↦ (α.sublists'.revzip.map fun s ↦
    D_fn s.1 s'.1 * M_fn s.2 s'.2).sum).sum
  have hsum : (β.sublists'.revzip.map fun s' ↦ (α.sublists'.revzip.map fun s ↦
      t⁻¹ * D_fn s.1 s'.1 * M_fn s.2 s'.2).sum).sum = t⁻¹ * C_pair := by
    simp only [mul_assoc, List.sum_map_mul_left, C_pair]
  have hC_pair_nn : 0 ≤ C_pair := List.sum_nonneg fun _ hs' ↦ by
    obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs'
    exact List.sum_nonneg fun _ hs ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
      exact mul_nonneg (hD0 s.1 s'.1)
        (exists_seminorm_sepParamSymbol_le K η χ₀ j s.2 s'.2 B hB).choose_spec.1
  let W := wordsUpTo n j
  let C_row := fun α' : List (Fin n) ↦ (W.map fun β' ↦ (β'.sublists'.revzip.map fun s' ↦
    (α'.sublists'.revzip.map fun s ↦ D_fn s.1 s'.1 * M_fn s.2 s'.2).sum).sum).sum
  have hC_row_nn : ∀ α', 0 ≤ C_row α' := fun α' ↦ List.sum_nonneg fun _ hβ' ↦ by
    obtain ⟨β', _, rfl⟩ := List.mem_map.1 hβ'
    exact List.sum_nonneg fun _ hs' ↦ by
      obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs'
      exact List.sum_nonneg fun _ hs ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
        exact mul_nonneg (hD0 s.1 s'.1)
          (exists_seminorm_sepParamSymbol_le K η χ₀ j s.2 s'.2 B hB).choose_spec.1
  have hC_pair_le_row : C_pair ≤ C_row α := by
    refine list_le_sum_of_mem_nonneg (fun _ hβ' ↦ ?_) (List.mem_map.2 ⟨β, mem_wordsUpTo hβ, rfl⟩)
    obtain ⟨β', _, rfl⟩ := List.mem_map.1 hβ'
    exact List.sum_nonneg fun _ hs' ↦ by
      obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs'
      exact List.sum_nonneg fun _ hs ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
        exact mul_nonneg (hD0 s.1 s'.1)
          (exists_seminorm_sepParamSymbol_le K η χ₀ j s.2 s'.2 B hB).choose_spec.1
  have hC_pair_le : C_pair ≤ (W.map C_row).sum :=
    hC_pair_le_row.trans (list_le_sum_of_mem_nonneg
      (fun _ hc ↦ by obtain ⟨α', _, rfl⟩ := List.mem_map.1 hc; exact hC_row_nn α')
      (List.mem_map.2 ⟨α, mem_wordsUpTo hα, rfl⟩))
  have h2t : 2 ^ j * C_pair ≤ t := by
    have ht2 : 2 ^ j * (W.map C_row).sum ≤ t := by
      dsimp only [t]; rw [borelCutoffSeq_eq_aux]; exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_left hC_pair_le (by positivity)).trans ht2
  rw [hfun]
  refine hcomp.trans (le_of_eq_of_le (by rw [hsum, add_comm (1 : ℝ) (-2 - (j : ℝ))]) ?_)
  gcongr
  rw [inv_mul_le_iff₀ ht0, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le h2t

private def borelSumSep {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ_b : FrequencyCutoff (CoordinateSpace n)) (t : ℕ → ℝ)
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (p : CoordinateSpace n × CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  ∑ᶠ k, χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p

private lemma borelSumSep_eq_sum {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ_b : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {J : ℕ}
    {p : CoordinateSpace n × CoordinateSpace n} (hp : ‖p.2‖ < J) :
    borelSumSep χ_b t f η χ₀ p =
      ∑ k ∈ Finset.range J, χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p := by
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hkJ
  have hJk : (J : ℝ) ≤ k := by exact_mod_cast not_lt.1 hkJ
  have htk : 0 < t k := by linarith [ht k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact hk (by simp only [χ_b.apply_inv_smul_eq_zero htk (by linarith [ht k]), zero_smul])

private lemma borelSumSep_eventuallyEq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ_b : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {J : ℕ}
    {p₀ : CoordinateSpace n × CoordinateSpace n} (hJ : ‖p₀.2‖ < J) :
    borelSumSep χ_b t f η χ₀ =ᶠ[𝓝 p₀]
      ∑ k ∈ Finset.range J, fun p ↦
        χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p := by
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hJ] with p hp
  rw [borelSumSep_eq_sum χ_b ht f η χ₀ hp, Finset.sum_apply]

private lemma contDiff_borelSumSep {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ_b : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) :
    ContDiff ℝ ∞ (borelSumSep χ_b t f η χ₀) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ ↦ ?_
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖p₀.2‖
  have hs : ContDiff ℝ ∞
      (∑ k ∈ Finset.range J,
        fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) := by
    simpa only [Finset.sum_fn] using
      ContDiff.sum fun k _ ↦ (sepParamSymbol f η χ₀ k).contDiff_cutoff_smul_coefficient χ_b (t k)
  exact hs.contDiffAt.congr_of_eventuallyEq (borelSumSep_eventuallyEq χ_b ht f η χ₀ hJ)

private lemma exists_forall_ge_tail_index {n : ℕ} (N : ℕ) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ j₁, N ≤ j₁ ∧ ∀ j, j₁ ≤ j →
      (∀ (g : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ),
        (∀ α' ∈ {l : List (Fin n) | l.length ≤ j},
          ∀ β' ∈ {l : List (Fin n) | l.length ≤ j},
          ∀ x ∈ closedBall (0 : CoordinateSpace n) j, ∀ ξ,
            ‖TauCeti.mixedDeriv α' β' g x ξ‖ ≤
              (1 / 2 : ℝ) ^ j * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (j : ℝ)) + 1 - β'.length) / 2)) →
        ∀ x ∈ K, ∀ ξ,
          ‖TauCeti.mixedDeriv α β g x ξ‖ ≤
            (1 / 2 : ℝ) ^ j * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2)) := by
  obtain ⟨JK, hJK⟩ : ∃ JK : ℕ, K ⊆ closedBall 0 JK := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨JK, hJK⟩ := exists_nat_ge r
    exact ⟨JK, hr.trans (closedBall_subset_closedBall hJK)⟩
  refine ⟨max (N + 1) (max JK (max α.length β.length)),
    (Nat.le_succ N).trans (le_max_left _ _), fun j hj g hg x hx ξ ↦ ?_⟩
  have hαj : α.length ≤ j := by omega
  have hβj : β.length ≤ j := by omega
  have hNj1 : N + 1 ≤ j := by omega
  have hxj : x ∈ closedBall (0 : CoordinateSpace n) j :=
    closedBall_subset_closedBall (by exact_mod_cast (show JK ≤ j by omega)) (hJK hx)
  refine (hg α hαj β hβj x hxj ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) ?_) (by positivity))
  have hNj : (N : ℝ) + 1 ≤ j := by exact_mod_cast hNj1
  linarith

private lemma mixedDeriv_borelSumSep_sub {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ_b : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {N j₁ J : ℕ} (hNj₁ : N ≤ j₁) (hj₁J : j₁ ≤ J)
    (α β : List (Fin n)) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ‖ξ‖ < J) :
    TauCeti.mixedDeriv α β
        (borelSumSep χ_b t f η χ₀ - ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient)
        x ξ =
      ∑ k ∈ Finset.range N,
          TauCeti.mixedDeriv α β
            ((fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) -
              (sepParamSymbol f η χ₀ k).coefficient) x ξ +
        (∑ k ∈ Finset.Ico N j₁,
            TauCeti.mixedDeriv α β
              (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ +
          ∑ k ∈ Finset.Ico j₁ J,
            TauCeti.mixedDeriv α β
              (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ) := by
  let g : ℕ → CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ :=
    fun k p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p
  have hg : ∀ k, ContDiff ℝ ∞ (g k) :=
    fun k ↦ (sepParamSymbol f η χ₀ k).contDiff_cutoff_smul_coefficient χ_b (t k)
  have hloc : borelSumSep χ_b t f η χ₀ =ᶠ[𝓝 (x, ξ)] ∑ k ∈ Finset.range J, g k :=
    borelSumSep_eventuallyEq χ_b ht f η χ₀ hξ
  have heq : borelSumSep χ_b t f η χ₀ -
        ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient =ᶠ[𝓝 (x, ξ)]
      ∑ k ∈ Finset.range N, (g k - (sepParamSymbol f η χ₀ k).coefficient) +
        (∑ k ∈ Finset.Ico N j₁, g k + ∑ k ∈ Finset.Ico j₁ J, g k) := by
    filter_upwards [hloc] with p hp
    rw [Pi.sub_apply, hp, Finset.sum_Ico_consecutive _ hNj₁ hj₁J,
      ← Finset.sum_range_add_sum_Ico _ (hNj₁.trans hj₁J), Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hs₁ : ContDiff ℝ ∞
      (∑ k ∈ Finset.range N, (g k - (sepParamSymbol f η χ₀ k).coefficient)) := by
    simpa only [Finset.sum_fn, Pi.sub_apply] using
      ContDiff.sum fun k _ ↦ (hg k).sub (sepParamSymbol f η χ₀ k).contDiff_coefficient
  have hs₂ : ContDiff ℝ ∞ (∑ k ∈ Finset.Ico N j₁, g k) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hg k
  have hs₃ : ContDiff ℝ ∞ (∑ k ∈ Finset.Ico j₁ J, g k) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hg k
  have hs₂₃ : ContDiff ℝ ∞
      (∑ k ∈ Finset.Ico N j₁, g k + ∑ k ∈ Finset.Ico j₁ J, g k) := hs₂.add hs₃
  have hsub_cd : ∀ k, ContDiff ℝ ∞ (g k - (sepParamSymbol f η χ₀ k).coefficient) :=
    fun k ↦ (hg k).sub (sepParamSymbol f η χ₀ k).contDiff_coefficient
  rw [heq.mixedDeriv_eq, TauCeti.mixedDeriv_add hs₁ hs₂₃, TauCeti.mixedDeriv_add hs₂ hs₃,
    TauCeti.mixedDeriv_sum (fun k _ ↦ hsub_cd k),
    TauCeti.mixedDeriv_sum (fun k _ ↦ hg k), TauCeti.mixedDeriv_sum (fun k _ ↦ hg k)]

private lemma exists_uniform_norm_mixedDeriv_borelSumSep_sub_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η : 𝓓(Ω, ℝ))
    (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    (N : ℕ) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      ∀ x ∈ K, ∀ ξ,
        ‖TauCeti.mixedDeriv α β (borelSumSep χ_b (borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ -
            ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient) x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2) := by
  let t := borelCutoffSeq η χ₀ χ_b B hB
  have ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j := le_borelCutoffSeq η χ₀ χ_b B hB
  have ht1 : ∀ j, 1 ≤ t j := one_le_borelCutoffSeq η χ₀ χ_b B hB
  obtain ⟨j₁, hNj₁, htail⟩ := exists_forall_ge_tail_index (n := n) N K.isCompact α β
  have he_rem_bound : ∀ k : ℕ, ∃ D₁ : ℝ, 0 ≤ D₁ ∧
      ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      ∀ x ∈ K, ∀ ξ,
        ‖TauCeti.mixedDeriv α β
          ((fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) -
            (sepParamSymbol f η χ₀ k).coefficient) x ξ‖ ≤
          D₁ * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2) := fun k ↦ by
    let e_k : Symbol n ℂ ℂ ((-2 - (N : ℝ)) - (-2 - (k : ℝ))) :=
      Symbol.ofBoundedFrequencySupport
        (fun p ↦ (χ_b ((t k)⁻¹ • p.2) - 1) • ContinuousLinearMap.id ℂ ℂ)
        ((((χ_b.contDiff (n := ⊤)).comp (contDiff_snd.const_smul (t k)⁻¹)).sub contDiff_const).smul
          contDiff_const) (2 * t k) fun x ξ hξ ↦ by
          simp [χ_b.apply_inv_smul_eq_one (one_pos.trans_le (ht1 k)) hξ]
    let D₁ : ℝ := (β.sublists'.revzip.map fun s' ↦ (α.sublists'.revzip.map fun s ↦
      Symbol.seminorm K s.1 s'.1 e_k *
        (exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose).sum).sum
    have hD₁0 : 0 ≤ D₁ := List.sum_nonneg fun _ hs' ↦ by
      obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs'
      exact List.sum_nonneg fun _ hs ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
        exact mul_nonneg (apply_nonneg _ _)
          (exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose_spec.1
    refine ⟨D₁, hD₁0, fun f hf x hx ξ ↦ ?_⟩
    let comp_k : Symbol n ℂ ℂ (-2 - (N : ℝ)) :=
      Symbol.inclusion (by linarith : (-2 - (N : ℝ) - (-2 - (k : ℝ))) + (-2 - (k : ℝ)) ≤ -2 - N)
        (e_k.comp (sepParamSymbol f η χ₀ k))
    have hcoeff : comp_k.coefficient =
        (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) -
          (sepParamSymbol f η χ₀ k).coefficient := by
      funext p; simp [comp_k, e_k, sub_smul]
    have hsem : Symbol.seminorm K α β comp_k ≤ D₁ := by
      refine (Symbol.seminorm_inclusion_le _ K α β _).trans
        ((Symbol.seminorm_comp_le K α β e_k (sepParamSymbol f η χ₀ k)).trans ?_)
      refine List.sum_le_sum fun s' _ ↦ List.sum_le_sum fun s _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        ((exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose_spec.2 f hf)
        (apply_nonneg _ _)
    rw [← hcoeff]
    exact (Symbol.le_seminorm K α β comp_k hx ξ).trans
      (mul_le_mul_of_nonneg_right hsem (rpow_weight_pos ξ _).le)
  have hcutoff_bound : ∀ k : ℕ, N ≤ k → ∃ D₂ : ℝ, 0 ≤ D₂ ∧
      ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      ∀ x ∈ K, ∀ ξ,
        ‖TauCeti.mixedDeriv α β
          (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ‖ ≤
          D₂ * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2) := fun k hNk ↦ by
    let dc : Symbol n ℂ ℂ 0 := dilatedCutoffUbp χ_b (ht1 k)
    let D₂ : ℝ := (β.sublists'.revzip.map fun s' ↦ (α.sublists'.revzip.map fun s ↦
      Symbol.seminorm K s.1 s'.1 dc *
        (exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose).sum).sum
    have hD₂0 : 0 ≤ D₂ := List.sum_nonneg fun _ hs' ↦ by
      obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs'
      exact List.sum_nonneg fun _ hs ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
        exact mul_nonneg (apply_nonneg _ _)
          (exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose_spec.1
    refine ⟨D₂, hD₂0, fun f hf x hx ξ ↦ ?_⟩
    let comp_k : Symbol n ℂ ℂ (-2 - (N : ℝ)) :=
      Symbol.inclusion (by linarith : (0 : ℝ) + (-2 - (N : ℝ)) ≤ -2 - N)
        (dc.comp (Symbol.inclusion
          (by linarith [show (N : ℝ) ≤ k from by exact_mod_cast hNk])
          (sepParamSymbol f η χ₀ k)))
    have hcoeff : comp_k.coefficient =
        fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p := by
      funext p; simp [comp_k, dc, dilatedCutoffUbp]
    have hsem : Symbol.seminorm K α β comp_k ≤ D₂ := by
      refine (Symbol.seminorm_inclusion_le _ K α β _).trans
        ((Symbol.seminorm_comp_le K α β dc _).trans ?_)
      refine List.sum_le_sum fun s' _ ↦ List.sum_le_sum fun s _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ((Symbol.seminorm_inclusion_le _ K s.2 s'.2 _).trans ?_)
        (apply_nonneg _ _)
      exact (exists_seminorm_sepParamSymbol_le K η χ₀ k s.2 s'.2 B hB).choose_spec.2 f hf
    rw [← hcoeff]
    exact (Symbol.le_seminorm K α β comp_k hx ξ).trans
      (mul_le_mul_of_nonneg_right hsem (rpow_weight_pos ξ _).le)
  have hcutoff_bound' : ∀ k : ℕ, ∃ D₂ : ℝ, 0 ≤ D₂ ∧ (N ≤ k →
      ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      ∀ x ∈ K, ∀ ξ,
        ‖TauCeti.mixedDeriv α β
          (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ‖ ≤
          D₂ * (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2)) := fun k ↦
    if h : N ≤ k then
      let ⟨D₂, hD₂0, hD₂⟩ := hcutoff_bound k h
      ⟨D₂, hD₂0, fun _ ↦ hD₂⟩
    else ⟨0, le_rfl, fun hNk ↦ absurd hNk h⟩
  choose D₁ hD₁0 hD₁ using he_rem_bound
  choose D₂ hD₂0 hD₂ using hcutoff_bound'
  refine ⟨∑ k ∈ Finset.range N, D₁ k + ∑ k ∈ Finset.range j₁, D₂ k + 2,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ ↦ hD₁0 k)
      (Finset.sum_nonneg fun k _ ↦ hD₂0 k)) zero_le_two, fun f hf x hx ξ ↦ ?_⟩
  set w := (1 + ‖ξ‖ ^ 2) ^ (((-2 - (N : ℝ)) - β.length) / 2)
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ‖ξ‖
  rw [mixedDeriv_borelSumSep_sub χ_b ht f η χ₀ hNj₁ (le_max_right J₀ j₁) α β x
    (hJ₀.trans_le (by exact_mod_cast le_max_left _ _))]
  have h1 := (norm_sum_le (Finset.range N) _).trans (Finset.sum_le_sum fun k _ ↦ hD₁ k f hf x hx ξ)
  have h2 : ∑ k ∈ Finset.Ico N j₁, ‖TauCeti.mixedDeriv α β
      (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ‖ ≤
      ∑ k ∈ Finset.range j₁, D₂ k * w := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      fun k _ _ ↦ mul_nonneg (hD₂0 k) hw0)
    exact hD₂ k (Finset.mem_Ico.1 hk).1 f hf x hx ξ
  have h3 : ∑ k ∈ Finset.Ico j₁ (max J₀ j₁), ‖TauCeti.mixedDeriv α β
      (fun p ↦ χ_b ((t k)⁻¹ • p.2) • (sepParamSymbol f η χ₀ k).coefficient p) x ξ‖ ≤ 2 * w := by
    refine (Finset.sum_le_sum fun k hk ↦
      htail k (Finset.mem_Ico.1 hk).1 _ (fun α' hα' β' hβ' y hy ζ ↦
        borelCutoffSeq_decay η χ₀ χ_b B hB hf k hα' hβ' hy ζ) x hx ξ).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun _ _ _ ↦ by positivity).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) hw0
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans h2) ((norm_sum_le _ _).trans h3)))).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- The remainder symbol `borelSumSep - ∑ k < N, sepParamSymbol k` of order `-2 - N` with uniform
seminorm bounds whenever `f` satisfies `B`. -/
def borelSepParamRemainder {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (N : ℕ) :
    Symbol n ℂ ℂ (-2 - N) where
  coefficient := borelSumSep χ_b (borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ -
    ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient
  contDiff_coefficient := (contDiff_borelSumSep χ_b (le_borelCutoffSeq η χ₀ χ_b B hB) f η χ₀).sub
    (by simpa only [Finset.sum_fn] using
      ContDiff.sum fun k _ ↦ (sepParamSymbol f η χ₀ k).contDiff_coefficient)
  exists_bound K hK α β := by
    let Kc : Compacts (CoordinateSpace n) := ⟨K, hK⟩
    obtain ⟨C, hC0, hC⟩ :=
      exists_uniform_norm_mixedDeriv_borelSumSep_sub_le η χ₀ χ_b B hB N Kc α β
    exact ⟨C, hC0, fun x hx ξ ↦ hC f hf x hx ξ⟩

private lemma coefficient_borelSepParamRemainder {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (N : ℕ) :
    (borelSepParamRemainder η χ₀ χ_b B hB hf N).coefficient =
      borelSumSep χ_b (borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ -
        ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient := by rfl

/-- Uniform `Symbol.seminorm` bound on `borelSepParamRemainder` independent of `f`. -/
theorem exists_seminorm_borelSepParamRemainder_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    (N : ℕ) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B),
      Symbol.seminorm K α β (borelSepParamRemainder η χ₀ χ_b B hB hf N) ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniform_norm_mixedDeriv_borelSumSep_sub_le η χ₀ χ_b B hB N K α β
  refine ⟨C, hC0, fun hf ↦ Symbol.seminorm_le_bound K α β _ hC0 fun x hx ξ ↦ ?_⟩
  exact hC _ hf x hx ξ

/-- Vanishing of `borelSepParamRemainder` outside `tsupport η`. -/
theorem coefficient_borelSepParamRemainder_eq_zero_of_notMem {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η : 𝓓(Ω, ℝ))
    (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (N : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (borelSepParamRemainder η χ₀ χ_b B hB hf N).coefficient (x, ξ) = 0 := by
  rw [coefficient_borelSepParamRemainder, Pi.sub_apply]
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖ξ‖
  rw [borelSumSep_eq_sum χ_b (le_borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ (p := (x, ξ)) hJ,
    Finset.sum_apply]
  have h1 : ∑ k ∈ Finset.range J, χ_b ((borelCutoffSeq η χ₀ χ_b B hB k)⁻¹ • ξ) •
      (sepParamSymbol f η χ₀ k).coefficient (x, ξ) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [coefficient_sepParamSymbol_eq_zero_of_notMem f η χ₀ k hx ξ, smul_zero]
  have h2 : ∑ k ∈ Finset.range N, (sepParamSymbol f η χ₀ k).coefficient (x, ξ) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ coefficient_sepParamSymbol_eq_zero_of_notMem f η χ₀ k hx ξ
  rw [h1, h2, sub_zero]

/-- Full Borel parametrix `Symbol` of order `-2` associated with `f`. -/
def borelSepParamSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) : Symbol n ℂ ℂ (-2) :=
  Symbol.inclusion (by simp) (borelSepParamRemainder η χ₀ χ_b B hB hf 0)

private lemma coefficient_borelSepParamSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) :
    (borelSepParamSymbol η χ₀ χ_b B hB hf).coefficient =
      borelSumSep χ_b (borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ := by
  funext p
  rw [borelSepParamSymbol, Symbol.coefficient_inclusion, coefficient_borelSepParamRemainder]
  simp

theorem hasCompactSpatialSupport_borelSepParamSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) :
    (borelSepParamSymbol η χ₀ χ_b B hB hf).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
    η.hasCompactSupport.isCompact, fun x hx ξ ↦ by
      rw [borelSepParamSymbol, Symbol.coefficient_inclusion]
      exact coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB hf 0 hx ξ⟩

/-- Constructive uniform `ClassicalSymbol n ℂ ℂ (-2)` for the localized Borel parametrix, with
explicit homogeneous terms `sepParamHomogTerm f η k`. -/
def borelSepParamClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) :
    ClassicalSymbol n ℂ ℂ (-2) where
  toSymbol := borelSepParamSymbol η χ₀ χ_b B hB hf
  term k := sepParamHomogTerm f η k
  exists_remainder' := by
    refine ⟨χ₀, fun N ↦ ?_⟩
    let r_b := borelSepParamRemainder η χ₀ χ_b B hB hf N
    let diffFun : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ := fun p ↦
      ∑ k ∈ Finset.range N, ((sepParamSymbol f η χ₀ k).coefficient p -
        χ₀ p.2 • (sepParamHomogTerm f η k).coefficient p)
    have hdiff_cd : ContDiff ℝ ∞ diffFun := by
      simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦
        (sepParamSymbol f η χ₀ k).contDiff_coefficient.sub
          ((sepParamHomogTerm f η k).contDiff_smul_coefficient χ₀)
    let r_low : Symbol n ℂ ℂ (-2 - N) := Symbol.ofBoundedFrequencySupport diffFun hdiff_cd 4
      fun x ξ hξ ↦ Finset.sum_eq_zero fun k _ ↦ by
        have h2 : 2 ≤ ‖ξ‖ := by linarith
        have h4 : 2 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
        have h4' : χ₀ ((2 : ℝ)⁻¹ • ξ) = 1 := by
          simpa [one_div] using χ₀.apply_eq_one_of_two_le_norm h4
        rw [coefficient_sepParamSymbol, one_div, h4', χ₀.apply_eq_one_of_two_le_norm h2,
          one_smul, sub_self]
    refine ⟨r_b + r_low, fun p ↦ ?_⟩
    simp only [Symbol.coefficient_add, Pi.add_apply, r_b, coefficient_borelSepParamRemainder,
      r_low, Symbol.coefficient_ofBoundedFrequencySupport, diffFun, coefficient_borelSepParamSymbol,
      Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
    abel

theorem toSymbol_borelSepParamClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) :
    (borelSepParamClassical η χ₀ χ_b B hB hf).toSymbol =
      borelSepParamSymbol η χ₀ χ_b B hB hf := by rfl

theorem term_borelSepParamClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (k : ℕ) :
    (borelSepParamClassical η χ₀ χ_b B hB hf).term k = sepParamHomogTerm f η k := by rfl

theorem coefficient_borelSepParamSymbol_eq_sum {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B)
    {J : ℕ} {x ξ : CoordinateSpace n} (hξ : ‖ξ‖ < J) :
    (borelSepParamSymbol η χ₀ χ_b B hB hf).coefficient (x, ξ) =
      ∑ k ∈ Finset.range J, χ_b ((borelCutoffSeq η χ₀ χ_b B hB k)⁻¹ • ξ) •
        (sepParamSymbol f η χ₀ k).coefficient (x, ξ) := by
  rw [coefficient_borelSepParamSymbol,
    borelSumSep_eq_sum χ_b (le_borelCutoffSeq η χ₀ χ_b B hB) f η χ₀ (p := (x, ξ)) hξ]

/-- Partial sum `∑ k < N, inclusion (sepParamSymbol f η χ₀ k)` of order `-2`. -/
def sepParamPartialSum {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) : Symbol n ℂ ℂ (-2) :=
  ∑ k ∈ Finset.range N, Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg k))
    (sepParamSymbol f η χ₀ k)

theorem sepParamPartialSum_eq_sum {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    sepParamPartialSum f η χ₀ N =
      ∑ k ∈ Finset.range N, Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg k))
        (sepParamSymbol f η χ₀ k) := by rfl

theorem coefficient_sepParamPartialSum_eq_zero_of_notMem {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (sepParamPartialSum f η χ₀ N).coefficient (x, ξ) = 0 := by
  simp only [sepParamPartialSum, Symbol.coefficient_sum, Finset.sum_apply,
    Symbol.coefficient_inclusion, coefficient_sepParamSymbol_eq_zero_of_notMem f η χ₀ _ hx ξ,
    Finset.sum_const_zero]

theorem hasCompactSpatialSupport_sepParamPartialSum {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    (sepParamPartialSum f η χ₀ N).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
    η.hasCompactSupport.isCompact,
    fun _ hx ξ ↦ coefficient_sepParamPartialSum_eq_zero_of_notMem f η χ₀ N hx ξ⟩

@[simp]
theorem sepParamPartialSum_zero {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) :
    sepParamPartialSum f η χ₀ 0 = 0 := by
  simp [sepParamPartialSum]

theorem borelSepParamSymbol_eq_add_remainder {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) (N : ℕ) :
    borelSepParamSymbol η χ₀ χ_b B hB hf =
      sepParamPartialSum f η χ₀ N +
        Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg N))
          (borelSepParamRemainder η χ₀ χ_b B hB hf N) := by
  ext p
  simp only [sepParamPartialSum, Symbol.coefficient_add, Symbol.coefficient_sum,
    Symbol.coefficient_inclusion, Pi.add_apply, Finset.sum_apply,
    coefficient_borelSepParamSymbol]
  rw [coefficient_borelSepParamRemainder]
  simp only [Pi.sub_apply, Finset.sum_apply]
  abel_nf

theorem borelSepParamSymbol_eq_inclusion_remainder_zero {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w)
    {f : CoeffExpr n → SmoothOnClosure Ω} (hf : SatisfiesBoundTable Ω f B) :
    borelSepParamSymbol η χ₀ χ_b B hB hf =
      Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg 0))
        (borelSepParamRemainder η χ₀ χ_b B hB hf 0) := by
  rw [borelSepParamSymbol_eq_add_remainder η χ₀ χ_b B hB hf 0, sepParamPartialSum_zero, zero_add]

end BorelParametrix

end Papers.arxiv_2605_20004
