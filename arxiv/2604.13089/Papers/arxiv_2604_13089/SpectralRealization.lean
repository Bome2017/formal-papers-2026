module

public import Papers.arxiv_2604_13089.ElementaryTransfer

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Transfinite Spectral Series Realization in Saturated Nonstandard Models

This module formalizes the unified Hirshfeld–Shnirelman transfinite series realization argument
used in Sections 4.5 and 5 of Alexander Shnirelman's paper *On the Structure of Asymptotic Space
of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:577–596, 625–695`):
- **Saturation realization (`exists_realize_of_isLambdaSaturated`)**: translating finite
  satisfiability of an indexed family of bounded formulas over parameters of cardinality $< \lambda$
  in a $\lambda$-saturated $\mathcal{L}$-structure $K$ into a simultaneous witness via a saturated
  ultrapower (`Ultrafilter.saturatedUltrafilter`).
- **Transfinite spectral realization (`exists_realize_spectral_series`, equations `(5.1)–(5.9)`)**:
  constructing an element $s_\alpha \in K$ with prescribed strictly decreasing Archimedean class
  sequence $(\lambda_i)_{i < \alpha}$ and nonzero real coefficients $(c_i)_{i < \alpha}$ by
  transfinite recursion (`Ordinal.limitRecOn`), taking $\prec$-minimal realizations (`hirshfeldMin`)
  of the approximate-partial-sum formula system at limit ordinals.

## Main declarations

- `Papers.«arxiv-2604.13089».exists_realize_of_isLambdaSaturated`: simultaneous realization of
  finitely satisfiable bounded formula families in $\lambda$-saturated $\mathcal{L}$-models.
- `Papers.«arxiv-2604.13089».exists_realize_spectral_series`: realization of well-ordered formal
  spectral series $\sum_{i < \alpha} c_i a_{\lambda_i}$ (`(5.1)–(5.9)`).

## Source correspondence

- `main.tex`, Sections 4.5 and 5 (`main.tex:577–596, 625–695`):
  equations `(5.1)–(5.9)`.
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### Unified Hirshfeld–Shnirelman Transfinite Series Realization (`(5.1)–(5.9)`) -/

section RealizeSpectralSeries

attribute [local instance] nonstandardRealStructure

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Given a saturation bound `lam : Cardinal.{u}` with
`nonstandardRealLanguage.IsLambdaSaturated K lam`, any finitely satisfiable indexed family of
bounded formulas with parameters `a : I → K` (`#I < lam`) is simultaneously realized in `K`. -/
theorem exists_realize_of_isLambdaSaturated {lam : Cardinal.{u}}
    (hsat : @IsLambdaSaturated nonstandardRealLanguage K (nonstandardRealStructure K) lam)
    {I J : Type u} (hI : #I < lam) (a : I → K)
    (φ : J → nonstandardRealLanguage.BoundedFormula I 1)
    (hfin : ∀ s : Finset J, ∃ x : K, ∀ j ∈ s,
      @BoundedFormula.Realize nonstandardRealLanguage K (nonstandardRealStructure K)
        I 1 (φ j) a (fun _ ↦ x)) :
    ∃ x : K, ∀ j : J,
      @BoundedFormula.Realize nonstandardRealLanguage K (nonstandardRealStructure K)
        I 1 (φ j) a (fun _ ↦ x) := by
  classical
  let Usat := Ultrafilter.saturatedUltrafilter K
  have hUsat : Usat.IsSaturatedUltrapower K :=
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter K
  have hfin_set : ∀ s : Finset (nonstandardRealLanguage.BoundedFormula I 1),
      (s : Set (nonstandardRealLanguage.BoundedFormula I 1)) ⊆ Set.range φ →
      ∃ ys : Fin 1 → K, ∀ ψ ∈ s, ψ.Realize a ys := by
    intro s hs
    choose idx hidx using fun ψ : s ↦ hs ψ.2
    obtain ⟨x, hx⟩ := hfin (Finset.univ.image idx)
    refine ⟨fun _ ↦ x, fun ψ hψ ↦ ?_⟩
    have heq := hidx ⟨ψ, hψ⟩
    dsimp only at heq
    rw [← heq]
    exact hx (idx ⟨ψ, hψ⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨xs, hxs⟩ :=
    Ultrapower.exists_realize_of_isSaturatedUltrapower (L := nonstandardRealLanguage) hUsat hfin_set
  obtain ⟨c, hc⟩ := hsat (Ultrapower.elementaryEmbedding nonstandardRealLanguage K Usat) hI a (xs 0)
  refine ⟨c, fun j ↦ ?_⟩
  let ψ : nonstandardRealLanguage.Formula (I ⊕ Unit) :=
    (φ j).toFormula.relabel (Sum.elim Sum.inl (fun _ : Fin 1 ↦ Sum.inr ()))
  have hrel : ψ.Realize
      (Sum.elim (Ultrapower.elementaryEmbedding nonstandardRealLanguage K Usat ∘ a)
        (fun _ : Unit ↦ xs 0)) := by
    have hx0 : xs = fun _ : Fin 1 ↦ xs 0 := by ext i; rw [Fin.eq_zero i]
    have h1 := hxs (φ j) (Set.mem_range_self j)
    rw [hx0] at h1
    simpa [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula, Function.comp_def] using h1
  have hc' := (hc ψ).mpr hrel
  simpa [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula, Function.comp_def] using hc'

/-- **Unified Hirshfeld–Shnirelman Transfinite Series Realization** (`main.tex:581–586, 628–695`):
in any model $K$ satisfying `IsLambdaSaturated K lam` with
`Order.succ #(Set.Iio α) ≤ Cardinal.lift.{u + 1, u} lam`,
every strictly decreasing sequence $(\lambda_i)_{i < \alpha}$ of nonzero Archimedean classes with
nonzero real coefficients $(c_i)_{i < \alpha}$ is realized by an element $s_\alpha \in K$ with
$\mathrm{spec}(s_\alpha) = \{\lambda_i \mid i < \alpha\}$ and $f_{s_\alpha}(\lambda_i) = c_i$. -/
theorem exists_realize_spectral_series {lam : Cardinal.{u}}
    (hsat : @IsLambdaSaturated nonstandardRealLanguage K (nonstandardRealStructure K) lam)
    {α : Ordinal.{u}} (hα_card : Order.succ #(Set.Iio α) ≤ Cardinal.lift.{u + 1, u} lam)
    (lseq : Set.Iio α → ArchClassGroup K)
    (hlseq_pos : ∀ i : Set.Iio α, (⊥ : ArchClassGroup K) < lseq i)
    (hlseq_anti : ∀ i j : Set.Iio α, i < j → lseq j < lseq i)
    (cseq : Set.Iio α → ℝ) (hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0) :
    ∃ x : K,
      decompositionLength K x = α ∧
      (∀ (β : Ordinal.{u}) (hβ : β < α),
        classSeq K β x = lseq ⟨β, hβ⟩ ∧ coeffSeq K β x = cseq ⟨β, hβ⟩) ∧
      (∀ l : ArchClassGroup K,
        spectralCoeff K x l =
          @dite ℝ (∃ i : Set.Iio α, lseq i = l) (Classical.propDecidable _)
            (fun h ↦ cseq (Classical.choose h)) (fun _ ↦ 0)) := by
  classical
  have hK_uncountable : (ℵ₀ : Cardinal.{u}) < #K := by
    have hR_le : Cardinal.lift.{u, 0} #ℝ ≤ #K := by
      have h0 := Cardinal.mk_le_of_injective
        (f := fun r : ULift.{u} ℝ ↦ NonstandardRealExt.toReal r.down)
        (fun _ _ h ↦ ULift.ext ((NonstandardRealExt.toReal (K := K)).injective h))
      simpa [Cardinal.mk_uLift] using h0
    have h1 : (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{u, 0} #ℝ := by
      rw [← Cardinal.lift_aleph0.{u, 0}]
      exact Cardinal.lift_lt.mpr (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum)
    exact h1.trans_le hR_le
  -- First-order formula expressing `(n + 1 : K) * |v₀ - p₀| < |p₁|` with parameters `(p₀, p₁)`
  let approxFormula (n : ℕ) : nonstandardRealLanguage.BoundedFormula (Fin 2) 1 :=
    let xVar : nonstandardRealLanguage.Term (Fin 2 ⊕ Fin 1) := var (Sum.inr 0)
    let sVar : nonstandardRealLanguage.Term (Fin 2 ⊕ Fin 1) := var (Sum.inl 0)
    let aVar : nonstandardRealLanguage.Term (Fin 2 ⊕ Fin 1) := var (Sum.inl 1)
    let nConst : nonstandardRealLanguage.Term (Fin 2 ⊕ Fin 1) :=
      Constants.term (NonstandardRealConst.realConst ((n + 1 : ℕ) : ℝ))
    let negS := Functions.apply₁ (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1)
      sVar
    let diffTerm := Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
      xVar negS
    let negDiff := Functions.apply₁ (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1)
      diffTerm
    let negA := Functions.apply₁ (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1)
      aVar
    let lhsPos := Functions.apply₂ (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2)
      nConst diffTerm
    let lhsNeg := Functions.apply₂ (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2)
      nConst negDiff
    let ltRel : nonstandardRealLanguage.Relations 2 := NonstandardRealRel.lt
    ((Relations.boundedFormula₂ ltRel lhsPos aVar) ⊓
      (Relations.boundedFormula₂ ltRel lhsNeg aVar)) ⊔
      ((Relations.boundedFormula₂ ltRel lhsPos negA) ⊓
        (Relations.boundedFormula₂ ltRel lhsNeg negA))
  have happrox_iff : ∀ (n : ℕ) (s a x : K),
      (approxFormula n).Realize ![s, a] (fun _ ↦ x) ↔
        ((n + 1 : ℕ) : K) * |x - s| < |a| := by
    intro n s a x
    dsimp only [approxFormula]
    rw [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂,
      BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂,
      Term.realize_functions_apply₂, Term.realize_functions_apply₂,
      Term.realize_functions_apply₁, Term.realize_functions_apply₂,
      Term.realize_functions_apply₁, Term.realize_functions_apply₁,
      Term.realize_constants, Term.realize_var, Term.realize_var, Term.realize_var]
    change ((NonstandardRealExt.toReal ((n + 1 : ℕ) : ℝ) : K) * (x + -s) < a ∧
        (NonstandardRealExt.toReal ((n + 1 : ℕ) : ℝ) : K) * -(x + -s) < a) ∨
      ((NonstandardRealExt.toReal ((n + 1 : ℕ) : ℝ) : K) * (x + -s) < -a ∧
        (NonstandardRealExt.toReal ((n + 1 : ℕ) : ℝ) : K) * -(x + -s) < -a) ↔
      ((n + 1 : ℕ) : K) * |x - s| < |a|
    simp only [map_natCast, ← sub_eq_add_neg]
    set P : K := ((n + 1 : ℕ) : K) * (x - s)
    have hmul_neg' : ((n + 1 : ℕ) : K) * -(x - s) = -P := by dsimp [P]; ring
    have hpos_n : (0 : K) < ((n + 1 : ℕ) : K) := by positivity
    rw [hmul_neg']
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine lt_of_lt_of_le ?_ (le_abs_self a)
        rcases le_total 0 (x - s) with hxs | hxs
        · rwa [abs_of_nonneg hxs]
        · rw [abs_of_nonpos hxs, hmul_neg']; exact h2
      · refine lt_of_lt_of_le ?_ (neg_le_abs a)
        rcases le_total 0 (x - s) with hxs | hxs
        · rwa [abs_of_nonneg hxs]
        · rw [abs_of_nonpos hxs, hmul_neg']; exact h2
    · intro hlt
      rcases le_total 0 a with ha | ha
      · left
        rw [abs_of_nonneg ha] at hlt
        rcases le_total 0 (x - s) with hxs | hxs
        · rw [abs_of_nonneg hxs] at hlt
          have hP : 0 ≤ P := mul_nonneg hpos_n.le hxs
          exact ⟨hlt, by linarith⟩
        · rw [abs_of_nonpos hxs, hmul_neg'] at hlt
          have hP : P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos_n.le hxs
          exact ⟨by linarith, hlt⟩
      · right
        rw [abs_of_nonpos ha] at hlt
        rcases le_total 0 (x - s) with hxs | hxs
        · rw [abs_of_nonneg hxs] at hlt
          have hP : 0 ≤ P := mul_nonneg hpos_n.le hxs
          exact ⟨hlt, by linarith⟩
        · rw [abs_of_nonpos hxs, hmul_neg'] at hlt
          have hP : P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos_n.le hxs
          exact ⟨by linarith, hlt⟩
  -- Global transfinite partial-sum sequence `s : Ordinal.{u} → K`
  let limPred : Ordinal.{u} → (Ordinal.{u} → K) → K → Prop := fun δ sFn y ↦
    ∀ (ξ : Ordinal.{u}) (hξ : ξ < δ), ∃ (hξα : ξ < α),
      archClassOf (y - sFn (ξ + 1)) < lseq ⟨ξ, hξα⟩
  let s : Ordinal.{u} → K := fun o ↦ Ordinal.limitRecOn (motive := fun _ ↦ K) o
    0
    (fun γ sγ ↦ if h : γ < α then
      sγ + NonstandardRealExt.toReal (cseq ⟨γ, h⟩) * archRep K (lseq ⟨γ, h⟩)
      else sγ)
    (fun δ hlim sPrev ↦
      let p : K → Prop := fun y ↦ ∀ (ξ : Ordinal.{u}) (hξ : ξ < δ), ∃ (hξα : ξ < α),
        archClassOf (y - sPrev (ξ + 1) (hlim.add_one_lt hξ)) < lseq ⟨ξ, hξα⟩
      if h : ∃ y : K, p y then hirshfeldMin {y : K | p y} h else 0)
  have hs_zero : s 0 = 0 := Ordinal.limitRecOn_zero _ _ _
  have hs_add_one : ∀ γ : Ordinal.{u}, s (γ + 1) =
      if h : γ < α then
        s γ + NonstandardRealExt.toReal (cseq ⟨γ, h⟩) * archRep K (lseq ⟨γ, h⟩)
      else s γ := fun γ ↦ Ordinal.limitRecOn_add_one _ _ _ _
  have hs_limit : ∀ {δ : Ordinal.{u}} (hlim : Order.IsSuccLimit δ),
      s δ = if h : ∃ y : K, limPred δ s y then hirshfeldMin {y : K | limPred δ s y} h else 0 := by
    intro δ hlim
    dsimp [s]
    rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
  -- Helper lemmas for `ArchimedeanClass.mk` positivity and division
  have mk_pos_iff' : ∀ {z : K}, 0 < ArchimedeanClass.mk z ↔ ∀ n : ℕ, n • |z| < 1 := by
    intro z
    rw [← not_le]
    change ¬ ArchimedeanClass.mk z ≤ ArchimedeanClass.mk 1 ↔ _
    rw [ArchimedeanClass.mk_le_mk]
    push Not
    simp
  have mk_div_nonneg : ∀ {u v : K}, v ≠ 0 →
      ArchimedeanClass.mk v ≤ ArchimedeanClass.mk u → 0 ≤ ArchimedeanClass.mk (u / v) := by
    intro u v hv hle
    obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hle
    refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
    rw [abs_one, abs_div, div_le_iff₀ (abs_pos.mpr hv), nsmul_one, ← _root_.nsmul_eq_mul]
    exact hn
  have mk_div_pos : ∀ {u v : K}, v ≠ 0 →
      ArchimedeanClass.mk v < ArchimedeanClass.mk u → 0 < ArchimedeanClass.mk (u / v) := by
    intro u v hv hlt
    refine mk_pos_iff'.mpr fun n ↦ ?_
    rw [abs_div, _root_.nsmul_eq_mul, mul_div_assoc', div_lt_one (abs_pos.mpr hv),
      ← _root_.nsmul_eq_mul]
    by_contra hle
    push Not at hle
    exact hlt.not_ge (ArchimedeanClass.mk_le_mk.mpr ⟨n, hle⟩)
  -- By transfinite induction on `β ≤ α`, prove all differential spectral relations for `s`
  have hs_prop : ∀ β : Ordinal.{u}, β ≤ α →
      (∀ (ξ ζ : Ordinal.{u}) (hξ : ξ < β) (hζ : ζ < ξ) (hξα : ξ < α),
        archClassOf (s ξ - s ζ) = lseq ⟨ζ, hζ.trans hξα⟩ ∧
        stdPart ((s ξ - s ζ) / archRep K (lseq ⟨ζ, hζ.trans hξα⟩)) =
          cseq ⟨ζ, hζ.trans hξα⟩) ∧
      (∀ (ζ : Ordinal.{u}) (hζ : ζ < β) (hζα : ζ < α),
        archClassOf (s β - s ζ) = lseq ⟨ζ, hζα⟩ ∧
        stdPart ((s β - s ζ) / archRep K (lseq ⟨ζ, hζα⟩)) = cseq ⟨ζ, hζα⟩) := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro _
      exact ⟨fun _ _ hξ _ _ ↦ absurd hξ (not_lt_of_ge bot_le),
        fun _ hζ _ ↦ absurd hζ (not_lt_of_ge bot_le)⟩
    | add_one γ ih =>
      intro hγα
      have hγ_lt : γ < α := Order.add_one_le_iff.mp hγα
      obtain ⟨ih_lt, ih_eq⟩ := ih ((Order.le_succ γ).trans hγα)
      have hstep : ∀ (ζ : Ordinal.{u}) (hζ : ζ < γ + 1) (hζα : ζ < α),
          archClassOf (s (γ + 1) - s ζ) = lseq ⟨ζ, hζα⟩ ∧
          stdPart ((s (γ + 1) - s ζ) / archRep K (lseq ⟨ζ, hζα⟩)) = cseq ⟨ζ, hζα⟩ := by
        intro ζ hζ hζα
        rw [hs_add_one, dite_eq_left hγ_lt]
        set aγ := archRep K (lseq ⟨γ, hγ_lt⟩)
        have haγ_ne : aγ ≠ 0 := archRep_ne_zero_of_ne_bot (hlseq_pos ⟨γ, hγ_lt⟩).ne'
        have hterm_cl :
            archClassOf (NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) =
              lseq ⟨γ, hγ_lt⟩ := by
          have hmk : ArchimedeanClass.mk (NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) =
              ArchimedeanClass.mk aγ := by
            rw [mk_mul, NonstandardRealExt.archimedeanClassMk_toReal (hcseq_ne ⟨γ, hγ_lt⟩),
              zero_add]
          exact (congrArg OrderDual.toDual hmk).trans
            (archClassOf_archRep_of_ne_bot (hlseq_pos ⟨γ, hγ_lt⟩).ne')
        rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hζ) with hζ_lt | rfl
        · set aζ := archRep K (lseq ⟨ζ, hζα⟩)
          have haζ_ne : aζ ≠ 0 := archRep_ne_zero_of_ne_bot (hlseq_pos ⟨ζ, hζα⟩).ne'
          have haζ_cl : ArchimedeanClass.mk aζ = OrderDual.ofDual (lseq ⟨ζ, hζα⟩) :=
            congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot (hlseq_pos ⟨ζ, hζα⟩).ne')
          have hprev := ih_eq ζ hζ_lt hζα
          have hprev_mk : ArchimedeanClass.mk (s γ - s ζ) = OrderDual.ofDual (lseq ⟨ζ, hζα⟩) :=
            congrArg OrderDual.ofDual hprev.1
          have hterm_mk :
              ArchimedeanClass.mk (NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) =
                OrderDual.ofDual (lseq ⟨γ, hγ_lt⟩) :=
            congrArg OrderDual.ofDual hterm_cl
          have hdiff_eq : s γ + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ - s ζ =
              (s γ - s ζ) + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ := by ring
          rw [hdiff_eq]
          have hlt_mk :
              ArchimedeanClass.mk (s γ - s ζ) <
                ArchimedeanClass.mk (NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) := by
            rw [hprev_mk, hterm_mk]
            exact OrderDual.ofDual_lt_ofDual.mpr
              (hlseq_anti ⟨ζ, hζα⟩ ⟨γ, hγ_lt⟩ (Subtype.mk_lt_mk.mpr hζ_lt))
          refine ⟨?_, ?_⟩
          · have hmk1 : ArchimedeanClass.mk (s γ - s ζ) ≤
                ArchimedeanClass.mk
                  (s γ - s ζ + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) :=
              (le_min le_rfl hlt_mk.le).trans (ArchimedeanClass.min_le_mk_add _ _)
            have hmk2 :
                ArchimedeanClass.mk
                  (s γ - s ζ + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) ≤
                  ArchimedeanClass.mk (s γ - s ζ) := by
              by_contra hnot
              push Not at hnot
              have hmin_lt : ArchimedeanClass.mk (s γ - s ζ) <
                  min
                    (ArchimedeanClass.mk
                      (s γ - s ζ + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ))
                    (ArchimedeanClass.mk (-(NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ))) :=
                lt_min hnot (by rwa [ArchimedeanClass.mk_neg])
              have hle := ArchimedeanClass.min_le_mk_add
                (s γ - s ζ + NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ)
                (-(NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ))
              rw [add_neg_cancel_right] at hle
              exact hmin_lt.not_ge hle
            exact (congrArg OrderDual.toDual (le_antisymm hmk2 hmk1)).trans hprev.1
          · rw [add_div]
            have hq1_fin : 0 ≤ ArchimedeanClass.mk ((s γ - s ζ) / aζ) :=
              mk_div_nonneg haζ_ne (by rw [hprev_mk, haζ_cl])
            have hq2_inf :
                0 < ArchimedeanClass.mk
                  ((NonstandardRealExt.toReal (cseq ⟨γ, hγ_lt⟩) * aγ) / aζ) :=
              mk_div_pos haζ_ne (by
                rw [hterm_mk, haζ_cl]
                exact OrderDual.ofDual_lt_ofDual.mpr
                  (hlseq_anti ⟨ζ, hζα⟩ ⟨γ, hγ_lt⟩ (Subtype.mk_lt_mk.mpr hζ_lt)))
            rw [stdPart_add hq1_fin hq2_inf.le, stdPart_eq_zero.mpr hq2_inf.ne', add_zero]
            exact hprev.2
        · have hsub : s ζ + NonstandardRealExt.toReal (cseq ⟨ζ, hγ_lt⟩) * aγ - s ζ =
              NonstandardRealExt.toReal (cseq ⟨ζ, hγ_lt⟩) * aγ := by ring
          rw [hsub]
          refine ⟨hterm_cl, ?_⟩
          have hdiv : (NonstandardRealExt.toReal (cseq ⟨ζ, hγ_lt⟩) * aγ) / aγ =
              NonstandardRealExt.toReal (cseq ⟨ζ, hγ_lt⟩) := mul_div_cancel_right₀ _ haγ_ne
          rw [hdiv, NonstandardRealExt.stdPart_toReal]
      refine ⟨fun ξ ζ hξ hζ hξα ↦ ?_, hstep⟩
      rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hξ) with hξ_lt | rfl
      · exact ih_lt ξ ζ hξ_lt hζ hξα
      · exact ih_eq ζ hζ (hζ.trans hξα)
    | limit δ hlim ih =>
      intro hδα
      have ih_lt : ∀ (ξ ζ : Ordinal.{u}) (hξ : ξ < δ) (hζ : ζ < ξ) (hξα : ξ < α),
          archClassOf (s ξ - s ζ) = lseq ⟨ζ, hζ.trans hξα⟩ ∧
          stdPart ((s ξ - s ζ) / archRep K (lseq ⟨ζ, hζ.trans hξα⟩)) =
            cseq ⟨ζ, hζ.trans hξα⟩ := fun ξ ζ hξ hζ hξα ↦
        (ih (ξ + 1) (hlim.add_one_lt hξ) ((hlim.add_one_lt hξ).le.trans hδα)).1
          ξ ζ (Order.lt_succ ξ) hζ hξα
      -- Show `limPred δ s` is inhabited by saturation (`(5.5)`)
      have hex_lim : ∃ y : K, limPred δ s y := by
        let I0 : Type u := δ.ToType
        let valOf : I0 → Ordinal.{u} := fun ξ ↦ (Ordinal.ToType.toOrd ξ).1
        have hval_lt : ∀ ξ : I0, valOf ξ < δ := fun ξ ↦ (Ordinal.ToType.toOrd ξ).2
        have hval_mono : StrictMono valOf := fun _ _ h ↦ Ordinal.ToType.mk.symm.strictMono h
        let I : Type u := I0 ⊕ I0
        let a : I → K := Sum.elim
          (fun ξ ↦ s (valOf ξ + 1))
          (fun ξ ↦ archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩))
        let J : Type u := I0 × ℕ
        let φ : J → nonstandardRealLanguage.BoundedFormula I 1 := fun ⟨ξ, n⟩ ↦
          (approxFormula n).relabel
            (fun i : Fin 2 ↦ Sum.inl (if i = 0 then (Sum.inl ξ : I) else Sum.inr ξ))
        have hrel_iff : ∀ (n : ℕ) (ξ : I0) (z : K),
            (φ ⟨ξ, n⟩).Realize a (fun _ ↦ z) ↔
              ((n + 1 : ℕ) : K) * |z - s (valOf ξ + 1)| <
                |archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩)| := by
          intro n ξ z
          simp only [φ, a, BoundedFormula.realize_relabel, Function.comp_def, Sum.elim_inl]
          have hvec : (fun i : Fin 2 ↦ Sum.elim (fun ξ' : I0 ↦ s (valOf ξ' + 1))
              (fun ξ' : I0 ↦ archRep K (lseq ⟨valOf ξ', (hval_lt ξ').trans_le hδα⟩))
              (if i = 0 then (Sum.inl ξ : I) else Sum.inr ξ)) =
              ![s (valOf ξ + 1), archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩)] := by
            ext i; fin_cases i <;> rfl
          rw [hvec, happrox_iff]
        have hI_lt : #I < lam := by
          have hI0_le : Cardinal.lift.{u + 1, u} #I0 ≤ #(Set.Iio α) := by
            have h1 : Cardinal.lift.{u + 1, u} #I0 = #(Set.Iio δ) :=
              Cardinal.mk_congr (Equiv.ulift.{u + 1, u}.trans Ordinal.ToType.mk.symm.toEquiv)
            rw [h1]
            exact Cardinal.mk_le_of_injective
              (f := fun ξ : Set.Iio δ ↦ (⟨ξ.1, ξ.2.trans_le hδα⟩ : Set.Iio α))
              (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          have hI_lift : Cardinal.lift.{u + 1, u} #I ≤ #(Set.Iio α) + #(Set.Iio α) := by
            simp only [I, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_add]
            exact add_le_add hI0_le hI0_le
          have hω_le : (ℵ₀ : Cardinal.{u + 1}) ≤ #(Set.Iio α) := by
            have h1 : Cardinal.lift.{u + 1, u} #(Ordinal.omega0.{u}).ToType =
                #(Set.Iio Ordinal.omega0.{u}) :=
              Cardinal.mk_congr
                (Equiv.ulift.{u + 1, u}.trans
                  (Ordinal.ToType.mk (o := Ordinal.omega0.{u})).symm.toEquiv)
            have h2 : Cardinal.lift.{u + 1, u} #(Ordinal.omega0.{u}).ToType ≤ #(Set.Iio α) := by
              rw [h1]
              exact Cardinal.mk_le_of_injective
                (f := fun ξ : Set.Iio Ordinal.omega0.{u} ↦
                  (⟨ξ.1, ξ.2.trans_le
                    ((Ordinal.omega0_le_of_isSuccLimit hlim).trans hδα)⟩ : Set.Iio α))
                (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            simpa using h2
          have hI_le' : Cardinal.lift.{u + 1, u} #I ≤ #(Set.Iio α) :=
            hI_lift.trans_eq (Cardinal.add_eq_self hω_le)
          exact Cardinal.lift_lt.mp ((Order.lt_succ_of_le hI_le').trans_le hα_card)
        obtain ⟨y, hy⟩ := exists_realize_of_isLambdaSaturated K hsat hI_lt a φ (fun F ↦ by
          rcases F.eq_empty_or_nonempty with rfl | hF
          · exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
          · let ξ₀ : I0 := F.sup' hF Prod.fst
            refine ⟨s (valOf ξ₀ + 1), fun ⟨ξ, n⟩ hmem ↦ ?_⟩
            have hξ_le : ξ ≤ ξ₀ := Finset.le_sup' Prod.fst hmem
            rw [hrel_iff]
            have ha_pos : 0 < |archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩)| :=
              abs_pos.mpr (archRep_ne_zero_of_ne_bot
                (hlseq_pos ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩).ne')
            rcases eq_or_lt_of_le hξ_le with rfl | hξ_lt
            · simp [ha_pos]
            · have hdiff_cl := ih_lt (valOf ξ₀ + 1) (valOf ξ + 1) (hlim.add_one_lt (hval_lt ξ₀))
                (Order.succ_lt_succ (hval_mono hξ_lt))
                ((hlim.add_one_lt (hval_lt ξ₀)).trans_le hδα)
              have hcl_lt : archClassOf (s (valOf ξ₀ + 1) - s (valOf ξ + 1)) <
                  lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩ := by
                rw [hdiff_cl.1]
                exact hlseq_anti ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩
                  ⟨valOf ξ + 1,
                    ((Order.succ_lt_succ (hval_mono hξ_lt)).trans
                      (hlim.add_one_lt (hval_lt ξ₀))).trans_le hδα⟩
                  (Subtype.mk_lt_mk.mpr (Order.lt_succ (valOf ξ)))
              have ha_cl_i :
                  ArchimedeanClass.mk (archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩)) =
                    OrderDual.ofDual (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩) :=
                congrArg OrderDual.ofDual
                  (archClassOf_archRep_of_ne_bot
                    (hlseq_pos ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩).ne')
              have hmk_pos : 0 < ArchimedeanClass.mk
                  ((s (valOf ξ₀ + 1) - s (valOf ξ + 1)) /
                    archRep K (lseq ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩)) :=
                mk_div_pos (archRep_ne_zero_of_ne_bot
                  (hlseq_pos ⟨valOf ξ, (hval_lt ξ).trans_le hδα⟩).ne') (by
                  rw [ha_cl_i]
                  exact OrderDual.ofDual_lt_ofDual.mpr hcl_lt)
              have hns := mk_pos_iff'.mp hmk_pos (n + 1)
              rw [_root_.nsmul_eq_mul, abs_div, mul_div_assoc', div_lt_one ha_pos] at hns
              simpa [Nat.cast_add, Nat.cast_one] using hns)
        refine ⟨y, fun ξ hξ ↦ ⟨hξ.trans_le hδα, ?_⟩⟩
        have ha_ne : archRep K (lseq ⟨ξ, hξ.trans_le hδα⟩) ≠ 0 :=
          archRep_ne_zero_of_ne_bot (hlseq_pos ⟨ξ, hξ.trans_le hδα⟩).ne'
        have ha_pos : 0 < |archRep K (lseq ⟨ξ, hξ.trans_le hδα⟩)| := abs_pos.mpr ha_ne
        have hmk_pos : 0 < ArchimedeanClass.mk
            ((y - s (ξ + 1)) / archRep K (lseq ⟨ξ, hξ.trans_le hδα⟩)) := by
          refine mk_pos_iff'.mpr fun n ↦ ?_
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
            let ξ' : I0 := Ordinal.ToType.mk ⟨ξ, hξ⟩
            have hval_ξ' : valOf ξ' = ξ :=
              congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨ξ, hξ⟩)
            have h1 := hy ⟨ξ', m⟩
            rw [hrel_iff] at h1
            simp only [hval_ξ'] at h1
            rw [_root_.nsmul_eq_mul, abs_div, mul_div_assoc', div_lt_one ha_pos]
            simpa [Nat.cast_add, Nat.cast_one] using h1
        have hmk_lt :
            ArchimedeanClass.mk (archRep K (lseq ⟨ξ, hξ.trans_le hδα⟩)) <
              ArchimedeanClass.mk (y - s (ξ + 1)) := by
          by_contra hle
          push Not at hle
          obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hle
          have hlt_n := mk_pos_iff'.mp hmk_pos n
          rw [_root_.nsmul_eq_mul, abs_div, mul_div_assoc', div_lt_one ha_pos] at hlt_n
          rw [_root_.nsmul_eq_mul] at hn
          exact hlt_n.not_ge hn
        have ha_cl_ξ :
            ArchimedeanClass.mk (archRep K (lseq ⟨ξ, hξ.trans_le hδα⟩)) =
              OrderDual.ofDual (lseq ⟨ξ, hξ.trans_le hδα⟩) :=
          congrArg OrderDual.ofDual
            (archClassOf_archRep_of_ne_bot (hlseq_pos ⟨ξ, hξ.trans_le hδα⟩).ne')
        rw [ha_cl_ξ] at hmk_lt
        exact OrderDual.ofDual_lt_ofDual.mp hmk_lt
      have hsδ_mem : limPred δ s (s δ) := by
        rw [hs_limit hlim, dite_eq_left hex_lim]
        exact hirshfeldMin_mem {y : K | limPred δ s y} hex_lim
      refine ⟨ih_lt, fun ζ hζ hζα ↦ ?_⟩
      obtain ⟨hζα', hcl_tail⟩ := hsδ_mem ζ hζ
      have h1 := (ih (ζ + 1) (hlim.add_one_lt hζ) ((hlim.add_one_lt hζ).le.trans hδα)).2
        ζ (Order.lt_succ ζ) hζα
      set aζ := archRep K (lseq ⟨ζ, hζα⟩)
      have haζ_ne : aζ ≠ 0 := archRep_ne_zero_of_ne_bot (hlseq_pos ⟨ζ, hζα⟩).ne'
      have h1_mk : ArchimedeanClass.mk (s (ζ + 1) - s ζ) = OrderDual.ofDual (lseq ⟨ζ, hζα⟩) :=
        congrArg OrderDual.ofDual h1.1
      have hdiff_eq : s δ - s ζ = (s (ζ + 1) - s ζ) + (s δ - s (ζ + 1)) := by ring
      rw [hdiff_eq]
      have hlt_mk : ArchimedeanClass.mk (s (ζ + 1) - s ζ) <
          ArchimedeanClass.mk (s δ - s (ζ + 1)) := by
        rw [h1_mk]
        exact OrderDual.ofDual_lt_ofDual.mpr hcl_tail
      refine ⟨?_, ?_⟩
      · have hmk1 : ArchimedeanClass.mk (s (ζ + 1) - s ζ) ≤
            ArchimedeanClass.mk (s (ζ + 1) - s ζ + (s δ - s (ζ + 1))) :=
          (le_min le_rfl hlt_mk.le).trans (ArchimedeanClass.min_le_mk_add _ _)
        have hmk2 : ArchimedeanClass.mk (s (ζ + 1) - s ζ + (s δ - s (ζ + 1))) ≤
            ArchimedeanClass.mk (s (ζ + 1) - s ζ) := by
          by_contra hnot
          push Not at hnot
          have hmin_lt : ArchimedeanClass.mk (s (ζ + 1) - s ζ) <
              min (ArchimedeanClass.mk (s (ζ + 1) - s ζ + (s δ - s (ζ + 1))))
                (ArchimedeanClass.mk (-(s δ - s (ζ + 1)))) :=
            lt_min hnot (by rwa [ArchimedeanClass.mk_neg])
          have hle := ArchimedeanClass.min_le_mk_add
            (s (ζ + 1) - s ζ + (s δ - s (ζ + 1))) (-(s δ - s (ζ + 1)))
          rw [add_neg_cancel_right] at hle
          exact hmin_lt.not_ge hle
        exact (congrArg OrderDual.toDual (le_antisymm hmk2 hmk1)).trans h1.1
      · rw [add_div]
        have haζ_cl : ArchimedeanClass.mk aζ = OrderDual.ofDual (lseq ⟨ζ, hζα⟩) :=
          congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot (hlseq_pos ⟨ζ, hζα⟩).ne')
        have hq1_fin : 0 ≤ ArchimedeanClass.mk ((s (ζ + 1) - s ζ) / aζ) :=
          mk_div_nonneg haζ_ne (by rw [h1_mk, haζ_cl])
        have hq2_inf : 0 < ArchimedeanClass.mk ((s δ - s (ζ + 1)) / aζ) :=
          mk_div_pos haζ_ne (by rw [haζ_cl]; exact OrderDual.ofDual_lt_ofDual.mpr hcl_tail)
        rw [stdPart_add hq1_fin hq2_inf.le, stdPart_eq_zero.mpr hq2_inf.ne', add_zero]
        exact h1.2
  -- Now set `x := s α` and prove by induction on `β ≤ α` that `partialSumSeq K β x = s β` and
  -- for every `y : K`, `y` agrees with `x` below `β` iff `limPred β s y`
  let x : K := s α
  have archClassOf_add_eq_left_of_gt : ∀ {u v : K},
      archClassOf v < archClassOf u → archClassOf (u + v) = archClassOf u := by
    intro u v huv
    have huv' : ArchimedeanClass.mk u < ArchimedeanClass.mk v := OrderDual.ofDual_lt_ofDual.mpr huv
    have h1 : ArchimedeanClass.mk u ≤ ArchimedeanClass.mk (u + v) :=
      (le_min le_rfl huv'.le).trans (ArchimedeanClass.min_le_mk_add u v)
    have h2 : ArchimedeanClass.mk (u + v) ≤ ArchimedeanClass.mk u := by
      by_contra hnot
      push Not at hnot
      have hmin_lt : ArchimedeanClass.mk u <
          min (ArchimedeanClass.mk (u + v)) (ArchimedeanClass.mk (-v)) :=
        lt_min hnot (by rwa [ArchimedeanClass.mk_neg])
      have hle := ArchimedeanClass.min_le_mk_add (u + v) (-v)
      rw [add_neg_cancel_right] at hle
      exact hmin_lt.not_ge hle
    exact congrArg OrderDual.toDual (le_antisymm h2 h1)
  have hstep_from_tail : ∀ (ζ : Ordinal.{u}) (hζ : ζ < α) (y : K),
      partialSumSeq K ζ y = s ζ →
      archClassOf (y - s (ζ + 1)) < lseq ⟨ζ, hζ⟩ →
      remSeq K ζ y ≠ 0 ∧ classSeq K ζ y = lseq ⟨ζ, hζ⟩ ∧ coeffSeq K ζ y = cseq ⟨ζ, hζ⟩ := by
    intro ζ hζ y hpsζ hcl_tail
    have h1' := (hs_prop (ζ + 1) (Order.succ_le_of_lt hζ)).2 ζ (Order.lt_succ ζ) hζ
    set aζ := archRep K (lseq ⟨ζ, hζ⟩)
    have haζ_ne : aζ ≠ 0 := archRep_ne_zero_of_ne_bot (hlseq_pos ⟨ζ, hζ⟩).ne'
    have h1'_mk : ArchimedeanClass.mk (s (ζ + 1) - s ζ) = OrderDual.ofDual (lseq ⟨ζ, hζ⟩) :=
      congrArg OrderDual.ofDual h1'.1
    have hdiff_eq : y - s ζ = (s (ζ + 1) - s ζ) + (y - s (ζ + 1)) := by ring
    have hcl_tail' : archClassOf (y - s (ζ + 1)) < archClassOf (s (ζ + 1) - s ζ) := by
      rw [h1'.1]; exact hcl_tail
    have hremζ : remSeq K ζ y = y - s ζ := by rw [remSeq_def, hpsζ]
    have hcl_eq : classSeq K ζ y = lseq ⟨ζ, hζ⟩ := by
      rw [classSeq_def, hremζ, hdiff_eq]
      exact (archClassOf_add_eq_left_of_gt hcl_tail').trans h1'.1
    have hrem_ne : remSeq K ζ y ≠ 0 := by
      intro h0
      have hbot : archClassOf (remSeq K ζ y) = ⊥ := archClassOf_eq_bot_iff.mpr h0
      rw [← classSeq_def K ζ y, hcl_eq] at hbot
      exact (hlseq_pos ⟨ζ, hζ⟩).ne' hbot
    have hcf_eq : coeffSeq K ζ y = cseq ⟨ζ, hζ⟩ := by
      rw [coeffSeq_def, hremζ, hcl_eq, hdiff_eq, add_div]
      have haζ_cl : ArchimedeanClass.mk aζ = OrderDual.ofDual (lseq ⟨ζ, hζ⟩) :=
        congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot (hlseq_pos ⟨ζ, hζ⟩).ne')
      have hq1_fin : 0 ≤ ArchimedeanClass.mk ((s (ζ + 1) - s ζ) / aζ) :=
        mk_div_nonneg haζ_ne (by rw [h1'_mk, haζ_cl])
      have hq2_inf : 0 < ArchimedeanClass.mk ((y - s (ζ + 1)) / aζ) :=
        mk_div_pos haζ_ne (by rw [haζ_cl]; exact OrderDual.ofDual_lt_ofDual.mpr hcl_tail)
      rw [stdPart_add hq1_fin hq2_inf.le, stdPart_eq_zero.mpr hq2_inf.ne', add_zero]
      exact h1'.2
    exact ⟨hrem_ne, hcl_eq, hcf_eq⟩
  have hps_eq : ∀ β : Ordinal.{u}, β ≤ α → partialSumSeq K β x = s β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => intro _; rw [partialSumSeq_zero, hs_zero]
    | add_one γ ih =>
      intro hγα
      have hγ_lt : γ < α := Order.add_one_le_iff.mp hγα
      have hpsγ : partialSumSeq K γ x = s γ := ih ((Order.le_succ γ).trans hγα)
      have hremγ : remSeq K γ x = x - s γ := by rw [remSeq_def, hpsγ]
      have hcl_cf := (hs_prop α le_rfl).2 γ hγ_lt hγ_lt
      have hrem_ne : remSeq K γ x ≠ 0 := by
        intro h0
        have hbot : archClassOf (x - s γ) = ⊥ := archClassOf_eq_bot_iff.mpr (hremγ ▸ h0)
        rw [hcl_cf.1] at hbot
        exact (hlseq_pos ⟨γ, hγ_lt⟩).ne' hbot
      have hcl_eq : classSeq K γ x = lseq ⟨γ, hγ_lt⟩ := by
        rw [classSeq_def, hremγ]; exact hcl_cf.1
      have hcf_eq : coeffSeq K γ x = cseq ⟨γ, hγ_lt⟩ := by
        rw [coeffSeq_def, hremγ, hcl_eq]; exact hcl_cf.2
      rw [partialSumSeq_add_one, ite_eq_right hrem_ne, hpsγ, hcl_eq, hcf_eq,
        hs_add_one, dite_eq_left hγ_lt]
    | limit δ hlim ih =>
      intro hδα
      have hagree_x : ∀ (ξ : Ordinal.{u}) (hξ : ξ < δ),
          remSeq K ξ x ≠ 0 ∧ classSeq K ξ x = lseq ⟨ξ, hξ.trans_le hδα⟩ ∧
          coeffSeq K ξ x = cseq ⟨ξ, hξ.trans_le hδα⟩ := by
        intro ξ hξ
        have hpsξ : partialSumSeq K ξ x = s ξ := ih ξ hξ (hξ.le.trans hδα)
        have hremξ : remSeq K ξ x = x - s ξ := by rw [remSeq_def, hpsξ]
        have hcl_cf := (hs_prop α le_rfl).2 ξ (hξ.trans_le hδα) (hξ.trans_le hδα)
        have hrem_ne : remSeq K ξ x ≠ 0 := by
          intro h0
          have hbot : archClassOf (x - s ξ) = ⊥ := archClassOf_eq_bot_iff.mpr (hremξ ▸ h0)
          rw [hcl_cf.1] at hbot
          exact (hlseq_pos ⟨ξ, hξ.trans_le hδα⟩).ne' hbot
        have hcl_eq : classSeq K ξ x = lseq ⟨ξ, hξ.trans_le hδα⟩ := by
          rw [classSeq_def, hremξ]; exact hcl_cf.1
        have hcf_eq : coeffSeq K ξ x = cseq ⟨ξ, hξ.trans_le hδα⟩ := by
          rw [coeffSeq_def, hremξ, hcl_eq]; exact hcl_cf.2
        exact ⟨hrem_ne, hcl_eq, hcf_eq⟩
      have hnex : ¬ ∃ (ξ : Ordinal.{u}) (_ : ξ < δ), remSeq K ξ x = 0 := by
        rintro ⟨ξ, hξ, h0⟩; exact (hagree_x ξ hξ).1 h0
      rw [partialSumSeq_limit K hlim, dite_eq_right hnex]
      have hex_lim : ∃ y : K, limPred δ s y := by
        refine ⟨x, fun ξ hξ ↦ ⟨hξ.trans_le hδα, ?_⟩⟩
        have h1 := (hs_prop α le_rfl).2 (ξ + 1)
          ((hlim.add_one_lt hξ).trans_le hδα) ((hlim.add_one_lt hξ).trans_le hδα)
        rw [h1.1]
        exact hlseq_anti ⟨ξ, hξ.trans_le hδα⟩ ⟨ξ + 1, (hlim.add_one_lt hξ).trans_le hδα⟩
          (Subtype.mk_lt_mk.mpr (Order.lt_succ ξ))
      have hlim_to_hps : ∀ (μ : Ordinal.{u}) (hμ : μ ≤ δ) (y : K),
          limPred μ s y → partialSumSeq K μ y = s μ := by
        intro μ
        induction μ using Ordinal.limitRecOn with
        | zero => intro _ _ _; rw [partialSumSeq_zero, hs_zero]
        | add_one ζ ihζ =>
          intro hζ1 y hy
          have hζ_lt : ζ < δ := Order.add_one_le_iff.mp hζ1
          obtain ⟨_, hcl_tail⟩ := hy ζ (Order.lt_succ ζ)
          have hst := hstep_from_tail ζ (hζ_lt.trans_le hδα) y
            (ihζ hζ_lt.le y fun τ hτ ↦ hy τ (hτ.trans (Order.lt_succ ζ))) hcl_tail
          rw [partialSumSeq_add_one, ite_eq_right hst.1,
            ihζ hζ_lt.le y (fun τ hτ ↦ hy τ (hτ.trans (Order.lt_succ ζ))),
            hst.2.1, hst.2.2, hs_add_one, dite_eq_left (hζ_lt.trans_le hδα)]
        | limit ν hlimν ihν =>
          intro hνδ y hy
          have hnex_y : ¬ ∃ (ζ : Ordinal.{u}) (_ : ζ < ν), remSeq K ζ y = 0 := by
            rintro ⟨ζ, hζ, h0⟩
            obtain ⟨_, hcl_tail⟩ := hy ζ hζ
            exact (hstep_from_tail ζ ((hζ.trans_le hνδ).trans_le hδα) y
              (ihν ζ hζ (hζ.le.trans hνδ) y fun τ hτ ↦ hy τ (hτ.trans hζ)) hcl_tail).1 h0
          rw [partialSumSeq_limit K hlimν, dite_eq_right hnex_y]
          have hex_ν : ∃ z : K, limPred ν s z := ⟨y, hy⟩
          have hset_ν :
              {z : K | agreeBefore K ν (fun ζ _ ↦ partialSumSeq K ζ) y z} =
              {z : K | limPred ν s z} := by
            ext z
            simp only [Set.mem_ofPred_eq]
            rw [agreeBefore_def]
            dsimp only [limPred]
            constructor
            · intro hz ζ hζ
              have hζ1 := hz (ζ + 1) (hlimν.add_one_lt hζ)
              have hps1_z : partialSumSeq K (ζ + 1) z = s (ζ + 1) := by
                have hps0_z : partialSumSeq K ζ z = s ζ := by
                  rw [← ihν ζ hζ (hζ.le.trans hνδ) y (fun τ hτ ↦ hy τ (hτ.trans hζ))]
                  refine partialSumSeq_eq_of_agree K (fun τ hτ ↦ ?_)
                  have hτ' := hz τ (hτ.trans hζ)
                  rw [remSeq_def, remSeq_def, classSeq_def, classSeq_def, coeffSeq_def,
                    coeffSeq_def]
                  simp only [remSeq_def, classSeq_def]
                  exact ⟨hτ'.2.1, hτ'.1, hτ'.2.2.1.symm, hτ'.2.2.2.symm⟩
                obtain ⟨_, hcl_tail_y⟩ := hy ζ hζ
                have hζ_y := hstep_from_tail ζ ((hζ.trans_le hνδ).trans_le hδα) y
                  (ihν ζ hζ (hζ.le.trans hνδ) y fun τ hτ ↦ hy τ (hτ.trans hζ)) hcl_tail_y
                have hζ_z := hz ζ hζ
                have hrem_z : remSeq K ζ z ≠ 0 := by rw [remSeq_def]; exact hζ_z.2.1
                have hcl_z : classSeq K ζ z = classSeq K ζ y := by
                  rw [classSeq_def, classSeq_def, remSeq_def, remSeq_def]
                  exact hζ_z.2.2.1
                have hcf_z : coeffSeq K ζ z = coeffSeq K ζ y := by
                  rw [coeffSeq_def, coeffSeq_def, classSeq_def, classSeq_def,
                    remSeq_def, remSeq_def]
                  exact hζ_z.2.2.2
                rw [partialSumSeq_add_one, ite_eq_right hrem_z, hps0_z, hcl_z, hcf_z,
                  hζ_y.2.1, hζ_y.2.2, hs_add_one, dite_eq_left ((hζ.trans_le hνδ).trans_le hδα)]
              have hrem1_z : remSeq K (ζ + 1) z = z - s (ζ + 1) := by
                rw [remSeq_def, hps1_z]
              obtain ⟨_, hcl_tail_y1⟩ := hy (ζ + 1) (hlimν.add_one_lt hζ)
              have hζ1_y := hstep_from_tail (ζ + 1)
                (((hlimν.add_one_lt hζ).trans_le hνδ).trans_le hδα) y
                (ihν (ζ + 1) (hlimν.add_one_lt hζ) ((hlimν.add_one_lt hζ).le.trans hνδ) y
                  fun τ hτ ↦ hy τ (hτ.trans (hlimν.add_one_lt hζ))) hcl_tail_y1
              have hcl1_z : classSeq K (ζ + 1) z =
                  lseq ⟨ζ + 1, (((hlimν.add_one_lt hζ).trans_le hνδ).trans_le hδα)⟩ :=
                hζ1.2.2.1.trans hζ1_y.2.1
              rw [classSeq_def, hrem1_z] at hcl1_z
              refine ⟨(hζ.trans_le hνδ).trans_le hδα, ?_⟩
              rw [hcl1_z]
              exact hlseq_anti ⟨ζ, (hζ.trans_le hνδ).trans_le hδα⟩
                ⟨ζ + 1, (((hlimν.add_one_lt hζ).trans_le hνδ).trans_le hδα)⟩
                (Subtype.mk_lt_mk.mpr (Order.lt_succ ζ))
            · intro hz ζ hζ
              obtain ⟨_, hcl_tail_z⟩ := hz ζ hζ
              obtain ⟨_, hcl_tail_y⟩ := hy ζ hζ
              have hζ_z := hstep_from_tail ζ ((hζ.trans_le hνδ).trans_le hδα) z
                (ihν ζ hζ (hζ.le.trans hνδ) z fun τ hτ ↦ hz τ (hτ.trans hζ)) hcl_tail_z
              have hζ_y := hstep_from_tail ζ ((hζ.trans_le hνδ).trans_le hδα) y
                (ihν ζ hζ (hζ.le.trans hνδ) y fun τ hτ ↦ hy τ (hτ.trans hζ)) hcl_tail_y
              have hres := And.intro hζ_y.1 (And.intro hζ_z.1 (And.intro
                (hζ_z.2.1.trans hζ_y.2.1.symm) (hζ_z.2.2.trans hζ_y.2.2.symm)))
              simpa only [remSeq_def, classSeq_def, coeffSeq_def] using hres
          simp only [hset_ν]
          rw [hs_limit hlimν, dite_eq_left hex_ν]
      have hset_eq :
          {y : K | agreeBefore K δ (fun ξ _ ↦ partialSumSeq K ξ) x y} =
          {y : K | limPred δ s y} := by
        ext y
        simp only [Set.mem_ofPred_eq]
        rw [agreeBefore_def]
        dsimp only [limPred]
        constructor
        · intro hy ξ hξ
          have hξ1 := hy (ξ + 1) (hlim.add_one_lt hξ)
          have hps1 : partialSumSeq K (ξ + 1) y = s (ξ + 1) := by
            rw [← ih (ξ + 1) (hlim.add_one_lt hξ) ((hlim.add_one_lt hξ).le.trans hδα)]
            refine partialSumSeq_eq_of_agree K (fun ζ hζ ↦ ?_)
            have hζ' := hy ζ (hζ.trans (hlim.add_one_lt hξ))
            have hres := And.intro hζ'.2.1 (And.intro
              (hagree_x ζ (hζ.trans (hlim.add_one_lt hξ))).1
              (And.intro hζ'.2.2.1.symm hζ'.2.2.2.symm))
            simpa only [remSeq_def, classSeq_def, coeffSeq_def] using hres
          have hrem1 : remSeq K (ξ + 1) y = y - s (ξ + 1) := by rw [remSeq_def, hps1]
          have hcl1 : classSeq K (ξ + 1) y = lseq ⟨ξ + 1, (hlim.add_one_lt hξ).trans_le hδα⟩ :=
            hξ1.2.2.1.trans (hagree_x (ξ + 1) (hlim.add_one_lt hξ)).2.1
          rw [classSeq_def, hrem1] at hcl1
          refine ⟨hξ.trans_le hδα, ?_⟩
          rw [hcl1]
          exact hlseq_anti ⟨ξ, hξ.trans_le hδα⟩
            ⟨ξ + 1, (hlim.add_one_lt hξ).trans_le hδα⟩ (Subtype.mk_lt_mk.mpr (Order.lt_succ ξ))
        · intro hy ξ hξ
          obtain ⟨_, hcl_tail_y⟩ := hy ξ hξ
          have hξ_y := hstep_from_tail ξ (hξ.trans_le hδα) y
            (hlim_to_hps ξ hξ.le y fun τ hτ ↦ hy τ (hτ.trans hξ)) hcl_tail_y
          have hξ_x := hagree_x ξ hξ
          have hres := And.intro hξ_x.1 (And.intro hξ_y.1 (And.intro
            (hξ_y.2.1.trans hξ_x.2.1.symm) (hξ_y.2.2.trans hξ_x.2.2.symm)))
          simpa only [remSeq_def, classSeq_def, coeffSeq_def] using hres
      simp only [hset_eq]
      rw [hs_limit hlim, dite_eq_left hex_lim]
  -- Conclude `decompositionLength K x = α` and spectral identities
  have hrem_α : remSeq K α x = 0 := by
    rw [remSeq_def, hps_eq α le_rfl]; exact sub_self x
  have hlen_eq : decompositionLength K x = α := by
    refine le_antisymm (csInf_le' hrem_α) (le_csInf ⟨α, hrem_α⟩ fun β hβ0 ↦ ?_)
    by_contra hlt
    push Not at hlt
    have hpsβ : partialSumSeq K β x = s β := hps_eq β hlt.le
    have hremβ : remSeq K β x = x - s β := by rw [remSeq_def, hpsβ]
    have hcl_cf := (hs_prop α le_rfl).2 β hlt hlt
    have hbot : archClassOf (x - s β) = ⊥ := archClassOf_eq_bot_iff.mpr (hremβ ▸ hβ0)
    rw [hcl_cf.1] at hbot
    exact (hlseq_pos ⟨β, hlt⟩).ne' hbot
  refine ⟨x, hlen_eq, fun β hβ ↦ ?_, fun l ↦ ?_⟩
  · have hpsβ : partialSumSeq K β x = s β := hps_eq β hβ.le
    have hremβ : remSeq K β x = x - s β := by rw [remSeq_def, hpsβ]
    have hcl_cf := (hs_prop α le_rfl).2 β hβ hβ
    have hcl_eq : classSeq K β x = lseq ⟨β, hβ⟩ := by
      rw [classSeq_def, hremβ]; exact hcl_cf.1
    have hcf_eq : coeffSeq K β x = cseq ⟨β, hβ⟩ := by
      rw [coeffSeq_def, hremβ, hcl_eq]; exact hcl_cf.2
    exact ⟨hcl_eq, hcf_eq⟩
  · by_cases hex : ∃ i : Set.Iio α, lseq i = l
    · rw [dite_eq_left hex]
      let i₀ := Classical.choose hex
      have hspec : lseq i₀ = l := Classical.choose_spec hex
      change spectralCoeff K x l = cseq i₀
      rw [← hspec]
      have hβ_lt : i₀.1 < decompositionLength K x := by rw [hlen_eq]; exact i₀.2
      have hpsβ : partialSumSeq K i₀.1 x = s i₀.1 := hps_eq i₀.1 i₀.2.le
      have hremβ : remSeq K i₀.1 x = x - s i₀.1 := by rw [remSeq_def, hpsβ]
      have hcl_cf := (hs_prop α le_rfl).2 i₀.1 i₀.2 i₀.2
      have hcl_eq : classSeq K i₀.1 x = lseq i₀ := by
        rw [classSeq_def, hremβ]; exact hcl_cf.1
      have hcf_eq : coeffSeq K i₀.1 x = cseq i₀ := by
        rw [coeffSeq_def, hremβ, hcl_eq]; exact hcl_cf.2
      rw [← hcl_eq, spectralCoeff_apply_of_lt K hβ_lt, hcf_eq]
    · rw [dite_eq_right hex]
      refine spectralCoeff_eq_zero_of_notMem K ?_
      rintro ⟨⟨β, hβ⟩, rfl⟩
      have hβ_lt : β < α := hlen_eq ▸ hβ
      have hpsβ : partialSumSeq K β x = s β := hps_eq β hβ_lt.le
      have hremβ : remSeq K β x = x - s β := by rw [remSeq_def, hpsβ]
      have hcl_cf := (hs_prop α le_rfl).2 β hβ_lt hβ_lt
      have hcl_eq : classSeq K β x = lseq ⟨β, hβ_lt⟩ := by
        rw [classSeq_def, hremβ]; exact hcl_cf.1
      exact hex ⟨⟨β, hβ_lt⟩, hcl_eq.symm⟩

end RealizeSpectralSeries

end Papers.arxiv_2604_13089
