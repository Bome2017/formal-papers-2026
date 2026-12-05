module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13392.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistency Theory, Proposition 2, and Arc Consistency Closure

This module formalizes Section 2.3 and Section 2.4 of Asaf Lev-Ran, Pavel Arkhipov, and Vladimir
Kolmogorov, *Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency*
(`arXiv:2605.13392`):

- Proposition 2(a) (`prop_cspZero_satisfiable`, `main.tex:344-346`): if `CSP_0(θ)` is satisfiable,
  then `Φ(θ) = min_x f[θ](x)` and solutions of `CSP_0(θ)` coincide with minimizers of `f[θ]`.
- Proposition 2(b) (`prop_cspZero_jConsistent_iff_localMax`, `main.tex:347-349`): `CSP_0(θ)` is
  `J`-consistent if and only if `θ` is a local maximum of block-coordinate ascent (no finite
  sequence of non-decreasing single-factor star or single-edge reparameterizations strictly
  increases `Φ(θ)`).
- The maximal `J`-arc-consistent sub-instance `jacClosure` (and 2-CSP arc consistency closure
  `acClosure`, `main.tex:361-379`), its equivalence with `IsJConsistent`, the pairwise
  characterization `isArcConsistent_iff`, and the positive-margin AC simulation `jac_reparam_eps`
  used to analyze Algorithm 1's preprocessing step.
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section Proposition2a

variable {V : Type*} {X : V → Type*} [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Characterization of solutions of `CSP_0(θ)`: a labeling `x` solves `CSP_0(θ)` iff every
factor attains its minimum at `x`. -/
theorem isSolution_cspZero_iff {F : Finset (Finset V)} {θ : CostVec X} {x : Labeling X} :
    IsSolution (cspEps F θ 0) x ↔ ∀ α ∈ F, θ α (restrict x α) = factorMin θ α := by
  constructor
  · intro hx α hα
    have hle : θ α (restrict x α) ≤ factorMin θ α + 0 := hx α hα
    exact le_antisymm (by linarith) (factorMin_le θ α (restrict x α))
  · intro hx α hα
    change θ α (restrict x α) ≤ factorMin θ α + 0
    linarith [hx α hα]

/-- Proposition 2(a) (`main.tex:344-346`): if `CSP_0(θ)` is satisfiable, then `Φ(θ)` equals the
minimum value of `f[θ](x)`, and `x` is a solution of `CSP_0(θ)` iff `x ∈ argmin f[θ]`. -/
theorem prop_cspZero_satisfiable {F : Finset (Finset V)} {θ : CostVec X}
    (hsat : IsSatisfiable (cspEps F θ 0)) :
    (∀ y : Labeling X, dualBound F θ ≤ objective F θ y) ∧
    (∃ x : Labeling X, objective F θ x = dualBound F θ) ∧
    (∀ x : Labeling X,
      IsSolution (cspEps F θ 0) x ↔ ∀ y : Labeling X, objective F θ x ≤ objective F θ y) := by
  obtain ⟨x₀, hx₀⟩ := hsat
  have hx₀_eq : objective F θ x₀ = dualBound F θ := by
    rw [objective_eq_sum, dualBound_eq_sum]
    exact Finset.sum_congr rfl fun α hα ↦ isSolution_cspZero_iff.mp hx₀ α hα
  refine ⟨fun y ↦ dualBound_le_objective F θ y, ⟨x₀, hx₀_eq⟩, fun x ↦ ?_⟩
  constructor
  · intro hx y
    have hxeq : objective F θ x = dualBound F θ := by
      rw [objective_eq_sum, dualBound_eq_sum]
      exact Finset.sum_congr rfl fun α hα ↦ isSolution_cspZero_iff.mp hx α hα
    rw [hxeq]
    exact dualBound_le_objective F θ y
  · intro hmin
    have hle : objective F θ x ≤ dualBound F θ := by
      rw [← hx₀_eq]
      exact hmin x₀
    have hge : dualBound F θ ≤ objective F θ x := dualBound_le_objective F θ x
    have heq : ∑ α ∈ F, factorMin θ α = ∑ α ∈ F, θ α (restrict x α) := le_antisymm hge hle
    rw [isSolution_cspZero_iff]
    intro α hα
    have hterm := (Finset.sum_eq_sum_iff_of_le
      (fun β _ ↦ factorMin_le θ β (restrict x β))).mp heq α hα
    exact hterm.symm

/-- Finite-vertex form of Proposition 2(a): `Φ(θ) = min_{x ∈ 𝒳} f[θ](x)`. -/
theorem prop_cspZero_dualBound_eq_min [Fintype V] {F : Finset (Finset V)} {θ : CostVec X}
    (hsat : IsSatisfiable (cspEps F θ 0)) :
    dualBound F θ = Finset.univ.inf' Finset.univ_nonempty (objective F θ) := by
  obtain ⟨hle, ⟨x₀, hx₀⟩, _⟩ := prop_cspZero_satisfiable hsat
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro y _
    exact hle y
  · rw [← hx₀]
    exact Finset.inf'_le (objective F θ) (Finset.mem_univ x₀)

end Proposition2a

section StarMessages

variable {V : Type*} {X : V → Type*}

/-- A message vector supported only on `D`-edges incident to a single factor `β` (a star
block-coordinate update as in SRMP / max-sum diffusion). -/
@[expose] public def IsStarMessage (D : FactorDAG V) (β : Finset V) (lam : MessageVec X) : Prop :=
  ∀ e ∈ D.edges, e.1 ≠ β → e.2 ≠ β → lam e.1 e.2 = 0

/-- A message vector supported only on a single edge `e ∈ D.edges`. -/
@[expose] public def IsSingleEdgeMessage (D : FactorDAG V) (e : Finset V × Finset V)
    (lam : MessageVec X) : Prop :=
  e ∈ D.edges ∧ ∀ e' ∈ D.edges, e' ≠ e → lam e'.1 e'.2 = 0

theorem isStarMessage_of_isSingleEdgeMessage {D : FactorDAG V} {e : Finset V × Finset V}
    {lam : MessageVec X} (h : IsSingleEdgeMessage D e lam) :
    IsStarMessage D e.2 lam := by
  intro e' he' _ h2
  apply h.2 e' he'
  intro heq
  exact h2 (congrArg Prod.snd heq)

variable [DecidableEq V]

private theorem reparamDelta_star_outside {D : FactorDAG V} {β δ : Finset V} {lam : MessageVec X}
    (hstar : IsStarMessage D β lam)
    (hδ : δ ≠ β) (hnotIn : (δ, β) ∉ D.edges) (hnotOut : (β, δ) ∉ D.edges)
    (xδ : LocalLabeling X δ) :
    reparamDelta D lam δ xδ = 0 := by
  rw [reparamDelta_eq_sub]
  have h1 : ∑ e ∈ D.edges.filter (fun e ↦ e.2 = δ), lam e.1 δ xδ = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    have he1 : e.1 ≠ β := by
      intro h
      apply hnotOut
      have : e = (β, δ) := Prod.ext h he'.2
      exact this ▸ he'.1
    have hzero := hstar e he'.1 he1 (he'.2.symm ▸ hδ)
    have hzero' : lam e.1 δ = 0 := by
      have h2 := he'.2
      subst h2
      exact hzero
    exact congrFun hzero' xδ
  have h2 : ∑ e ∈ D.edges.filter (fun e ↦ e.1 = δ),
      (if h : e.2 ⊆ δ then lam δ e.2 (restrictSub h xδ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    split_ifs with hsub
    · have he2 : e.2 ≠ β := by
        intro h
        apply hnotIn
        have : e = (δ, β) := Prod.ext he'.2 h
        exact this ▸ he'.1
      have hzero := hstar e he'.1 (he'.2.symm ▸ hδ) he2
      have hzero' : lam δ e.2 = 0 := by
        have h1 := he'.2
        subst h1
        exact hzero
      exact congrFun hzero' (restrictSub hsub xδ)
    · rfl
  rw [h1, h2, sub_self]

private theorem reparamDelta_star_in {D : FactorDAG V} {β α : Finset V} {lam : MessageVec X}
    (hstar : IsStarMessage D β lam) (hαβ : (α, β) ∈ D.edges) (xα : LocalLabeling X α) :
    reparamDelta D lam α xα =
      -lam α β (restrictSub (D.edges_valid (α, β) hαβ).2.2.subset xα) := by
  have hlt : β ⊂ α := (D.edges_valid (α, β) hαβ).2.2
  have hne : α ≠ β := hlt.ne.symm
  rw [reparamDelta_eq_sub]
  have h1 : ∑ e ∈ D.edges.filter (fun e ↦ e.2 = α), lam e.1 α xα = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    have he1 : e.1 ≠ β := by
      intro h
      have hsub : α ⊂ β := by
        have := (D.edges_valid e he'.1).2.2
        rw [h, he'.2] at this
        exact this
      exact (hlt.trans hsub).ne rfl
    have hzero := hstar e he'.1 he1 (he'.2.symm ▸ hne)
    have hzero' : lam e.1 α = 0 := by
      have h2 := he'.2
      subst h2
      exact hzero
    exact congrFun hzero' xα
  have h2 : ∑ e ∈ D.edges.filter (fun e ↦ e.1 = α),
      (if h : e.2 ⊆ α then lam α e.2 (restrictSub h xα) else 0) =
      lam α β (restrictSub hlt.subset xα) := by
    rw [Finset.sum_eq_single (α, β)]
    · simp only [hlt.subset, ↓reduceDIte]
    · intro e he hne'
      have he' := Finset.mem_filter.mp he
      split_ifs with hsub
      · have he2 : e.2 ≠ β := by
          intro h
          exact hne' (Prod.ext he'.2 h)
        have hzero := hstar e he'.1 (he'.2.symm ▸ hne) he2
        have hzero' : lam α e.2 = 0 := by
          have h1 := he'.2
          subst h1
          exact hzero
        exact congrFun hzero' (restrictSub hsub xα)
      · rfl
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hαβ, rfl⟩)).elim
  rw [h1, h2, zero_sub]

private theorem reparamDelta_star_out {D : FactorDAG V} {β γ : Finset V} {lam : MessageVec X}
    (hstar : IsStarMessage D β lam) (hβγ : (β, γ) ∈ D.edges) (xγ : LocalLabeling X γ) :
    reparamDelta D lam γ xγ = lam β γ xγ := by
  have hlt : γ ⊂ β := (D.edges_valid (β, γ) hβγ).2.2
  have hne : γ ≠ β := hlt.ne
  rw [reparamDelta_eq_sub]
  have h1 : ∑ e ∈ D.edges.filter (fun e ↦ e.2 = γ), lam e.1 γ xγ = lam β γ xγ := by
    rw [Finset.sum_eq_single (β, γ)]
    · intro e he hne'
      have he' := Finset.mem_filter.mp he
      have he1 : e.1 ≠ β := by
        intro h
        exact hne' (Prod.ext h he'.2)
      have hzero := hstar e he'.1 he1 (he'.2.symm ▸ hne)
      have hzero' : lam e.1 γ = 0 := by
        have h2 := he'.2
        subst h2
        exact hzero
      exact congrFun hzero' xγ
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hβγ, rfl⟩)).elim
  have h2 : ∑ e ∈ D.edges.filter (fun e ↦ e.1 = γ),
      (if h : e.2 ⊆ γ then lam γ e.2 (restrictSub h xγ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    split_ifs with hsub
    · have he2 : e.2 ≠ β := by
        intro h
        have hsub' : β ⊂ γ := by
          have := (D.edges_valid e he'.1).2.2
          rw [h, he'.2] at this
          exact this
        exact (hsub'.trans hlt).ne rfl
      have hzero := hstar e he'.1 (he'.2.symm ▸ hne) he2
      have hzero' : lam γ e.2 = 0 := by
        have h1 := he'.2
        subst h1
        exact hzero
      exact congrFun hzero' (restrictSub hsub xγ)
    · rfl
  rw [h1, h2, sub_zero]

private theorem isSingleEdgeMessage_elemMessage {D : FactorDAG V} {α β : Finset V}
    (he : (α, β) ∈ D.edges) (f : LocalLabeling X β → ℝ) :
    IsSingleEdgeMessage D (α, β) (elemMessage α β f) := by
  refine ⟨he, fun e' _ hne' ↦ ?_⟩
  funext y
  have hnot : ¬ (e'.1 = α ∧ e'.2 = β) := fun ⟨h1, h2⟩ ↦ hne' (Prod.ext h1 h2)
  exact elemMessage_eq_zero hnot y

end StarMessages

section Proposition2b

variable {V : Type*} {X : V → Type*} [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- One non-decreasing single-factor star block-coordinate ascent step on `Φ(θ)`. -/
@[expose] public def BlockAscentStep (D : FactorDAG V) (θ₁ θ₂ : CostVec X) : Prop :=
  ∃ β ∈ D.factors, ∃ lam : MessageVec X,
    IsStarMessage D β lam ∧
    θ₂ = reparam D θ₁ lam ∧
    dualBound D.factors θ₁ ≤ dualBound D.factors θ₂

/-- One non-decreasing single-edge block-coordinate ascent step on `Φ(θ)`. -/
@[expose] public def EdgeAscentStep (D : FactorDAG V) (θ₁ θ₂ : CostVec X) : Prop :=
  ∃ e ∈ D.edges, ∃ lam : MessageVec X,
    IsSingleEdgeMessage D e lam ∧
    θ₂ = reparam D θ₁ lam ∧
    dualBound D.factors θ₁ ≤ dualBound D.factors θ₂

theorem blockAscentStep_of_edgeAscentStep {D : FactorDAG V} {θ₁ θ₂ : CostVec X}
    (h : EdgeAscentStep D θ₁ θ₂) : BlockAscentStep D θ₁ θ₂ := by
  rcases h with ⟨e, he, lam, hsingle, rfl, hle⟩
  exact ⟨e.2, (D.edges_valid e he).2.1, lam, isStarMessage_of_isSingleEdgeMessage hsingle, rfl, hle⟩

private theorem star_step_preserves_jArcConsistent {D : FactorDAG V} {θ : CostVec X}
    {I' : CSPInstance X} (hsub : SubInstance I' (cspEps D.factors θ 0))
    (hne : IsNonemptyCSP I') (hac : IsJArcConsistent D I')
    {β : Finset V} (hβ : β ∈ D.factors) {lam : MessageVec X} (hstar : IsStarMessage D β lam) :
    dualBound D.factors (reparam D θ lam) ≤ dualBound D.factors θ ∧
    (dualBound D.factors θ ≤ dualBound D.factors (reparam D θ lam) →
      SubInstance I' (cspEps D.factors (reparam D θ lam) 0)) := by
  classical
  let θ' := reparam D θ lam
  let inF : Finset (Finset V) := D.factors.filter (fun α ↦ (α, β) ∈ D.edges)
  let outF : Finset (Finset V) := D.factors.filter (fun γ ↦ (β, γ) ∈ D.edges)
  let starF : Finset (Finset V) := insert β (inF ∪ outF)
  have hstarSub : starF ⊆ D.factors := by
    intro δ hδ
    rcases Finset.mem_insert.mp hδ with rfl | hδ'
    · exact hβ
    · rcases Finset.mem_union.mp hδ' with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
  have hβ_not_in : β ∉ inF := by
    intro h
    have hlt := (D.edges_valid (β, β) (Finset.mem_filter.mp h).2).2.2
    exact hlt.ne rfl
  have hβ_not_out : β ∉ outF := by
    intro h
    have hlt := (D.edges_valid (β, β) (Finset.mem_filter.mp h).2).2.2
    exact hlt.ne rfl
  have hdisj : Disjoint inF outF := by
    rw [Finset.disjoint_left]
    intro δ h1 h2
    have hlt1 := (D.edges_valid (δ, β) (Finset.mem_filter.mp h1).2).2.2
    have hlt2 := (D.edges_valid (β, δ) (Finset.mem_filter.mp h2).2).2.2
    exact (hlt1.trans hlt2).ne rfl
  have houtside : ∀ δ ∈ D.factors \ starF, ∀ xδ, θ' δ xδ = θ δ xδ := by
    intro δ hδ xδ
    have hδ' := Finset.mem_sdiff.mp hδ
    have hneβ : δ ≠ β := fun h ↦ hδ'.2 (Finset.mem_insert.mpr (Or.inl h))
    have hnin : (δ, β) ∉ D.edges := fun h ↦
      hδ'.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hδ'.1, h⟩)))))
    have hnout : (β, δ) ∉ D.edges := fun h ↦
      hδ'.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hδ'.1, h⟩)))))
    simp only [θ', reparam_eq_add, reparamDelta_star_outside hstar hneβ hnin hnout xδ, add_zero]
  have houtside_min : ∀ δ ∈ D.factors \ starF, factorMin θ' δ = factorMin θ δ := fun δ hδ ↦
    factorMin_congr (houtside δ hδ)
  have hac' := (isJArcConsistent_iff_restrictSub.mp hac).2
  have hI'_factors : I'.factors = D.factors := hac.1
  have hI'_min : ∀ δ ∈ D.factors, ∀ xδ ∈ I'.rel δ, θ δ xδ = factorMin θ δ := by
    intro δ hδ xδ hxδ
    have hle : θ δ xδ ≤ factorMin θ δ + 0 := hsub.2 δ (hI'_factors ▸ hδ) hxδ
    exact le_antisymm (by linarith) (factorMin_le θ δ xδ)
  have hkey : ∀ (xβ : LocalLabeling X β), xβ ∈ I'.rel β →
      ∀ (xIn : ∀ α ∈ inF, LocalLabeling X α),
        (∀ α (hα : α ∈ inF), xIn α hα ∈ I'.rel α ∧
          restrictSub (D.edges_valid (α, β) (Finset.mem_filter.mp hα).2).2.2.subset (xIn α hα) =
            xβ) →
      θ' β xβ +
        (∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2)) +
        (∑ γ ∈ outF.attach,
          θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
            (Finset.mem_filter.mp γ.2).2).2.2.subset xβ)) =
      factorMin θ β + (∑ α ∈ inF, factorMin θ α) + (∑ γ ∈ outF, factorMin θ γ) := by
    intro xβ hxβ xIn hxIn
    have hβ_eq : θ β xβ = factorMin θ β := hI'_min β hβ xβ hxβ
    have hIn_eq : ∀ α (hα : α ∈ inF), θ α (xIn α hα) = factorMin θ α := fun α hα ↦
      hI'_min α (Finset.mem_filter.mp hα).1 (xIn α hα) (hxIn α hα).1
    have hOut_eq : ∀ γ (hγ : γ ∈ outF),
        θ γ (restrictSub (D.edges_valid (β, γ)
          (Finset.mem_filter.mp hγ).2).2.2.subset xβ) = factorMin θ γ := by
      intro γ hγ
      have hβγ : (β, γ) ∈ D.edges := (Finset.mem_filter.mp hγ).2
      have hmem : restrictSub (D.edges_valid (β, γ) hβγ).2.2.subset xβ ∈ I'.rel γ :=
        (hac' (β, γ) hβγ _).mp ⟨xβ, hxβ, rfl⟩
      exact hI'_min γ (Finset.mem_filter.mp hγ).1 _ hmem
    have hsumIn :
        ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) =
        (∑ α ∈ inF, factorMin θ α) - ∑ α ∈ inF, lam α β xβ := by
      have hterm : ∀ α ∈ inF.attach,
          θ' α.1 (xIn α.1 α.2) = factorMin θ α.1 - lam α.1 β xβ := by
        intro α _
        have hαβ : (α.1, β) ∈ D.edges := (Finset.mem_filter.mp α.2).2
        simp only [θ', reparam_eq_add, reparamDelta_star_in hstar hαβ, (hxIn α.1 α.2).2,
          hIn_eq α.1 α.2]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_attach inF (fun α ↦ factorMin θ α),
        Finset.sum_attach inF (fun α ↦ lam α β xβ)]
    have hsumOut :
        ∑ γ ∈ outF.attach,
          θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
            (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) =
        (∑ γ ∈ outF, factorMin θ γ) +
          ∑ γ ∈ outF.attach, lam β γ.1
            (restrictSub (D.edges_valid (β, γ.1)
              (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) := by
      have hterm : ∀ γ ∈ outF.attach,
          θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
            (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) =
          factorMin θ γ.1 + lam β γ.1
            (restrictSub (D.edges_valid (β, γ.1)
              (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) := by
        intro γ _
        have hβγ : (β, γ.1) ∈ D.edges := (Finset.mem_filter.mp γ.2).2
        simp only [θ', reparam_eq_add, reparamDelta_star_out hstar hβγ, hOut_eq γ.1 γ.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_attach outF (fun γ ↦ factorMin θ γ)]
    have hdeltaβ :
        reparamDelta D lam β xβ =
        (∑ α ∈ inF, lam α β xβ) -
        (∑ γ ∈ outF.attach, lam β γ.1
          (restrictSub (D.edges_valid (β, γ.1)
            (Finset.mem_filter.mp γ.2).2).2.2.subset xβ)) := by
      rw [reparamDelta_eq_sub]
      congr 1
      · refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr
            ⟨(D.edges_valid e he'.1).1, by rw [← he'.2]; exact he'.1⟩
        · intro e₁ he₁ e₂ he₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
        · intro α hα
          have hα' := Finset.mem_filter.mp hα
          exact ⟨(α, β), Finset.mem_filter.mpr ⟨hα'.2, rfl⟩, rfl⟩
        · intro _ _; rfl
      · refine Finset.sum_bij
          (fun e he ↦ ⟨e.2, Finset.mem_filter.mpr
            ⟨(D.edges_valid e (Finset.mem_filter.mp he).1).2.1,
              by rw [← (Finset.mem_filter.mp he).2]; exact (Finset.mem_filter.mp he).1⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro e₁ he₁ e₂ he₂ h2
          exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
            (congrArg Subtype.val h2)
        · intro γ _
          have hγ' := Finset.mem_filter.mp γ.2
          refine ⟨(β, γ.1), Finset.mem_filter.mpr ⟨hγ'.2, rfl⟩, Subtype.ext rfl⟩
        · intro e he
          have he' := Finset.mem_filter.mp he
          have hsub' : e.2 ⊆ β := he'.2 ▸ (D.edges_valid e he'.1).2.2.subset
          simp only [hsub', ↓reduceDIte]
    have hθ'β : θ' β xβ = factorMin θ β + reparamDelta D lam β xβ := by
      simp only [θ', reparam_eq_add, hβ_eq]
    rw [hθ'β, hdeltaβ, hsumIn, hsumOut]
    ring
  have hstar_sum_eq : ∀ f : Finset V → ℝ,
      ∑ δ ∈ starF, f δ = f β + (∑ α ∈ inF, f α) + (∑ γ ∈ outF, f γ) := by
    intro f
    have hβ_not_u : β ∉ inF ∪ outF := by
      simp [hβ_not_in, hβ_not_out]
    rw [Finset.sum_insert hβ_not_u, Finset.sum_union hdisj]
    ring
  have hchoose : ∀ (xβ : LocalLabeling X β), xβ ∈ I'.rel β →
      ∃ xIn : ∀ α ∈ inF, LocalLabeling X α,
        ∀ α (hα : α ∈ inF), xIn α hα ∈ I'.rel α ∧
          restrictSub (D.edges_valid (α, β) (Finset.mem_filter.mp hα).2).2.2.subset (xIn α hα) =
            xβ := by
    intro xβ hxβ
    have hall : ∀ α (hα : α ∈ inF),
        ∃ xα : LocalLabeling X α, xα ∈ I'.rel α ∧
          restrictSub (D.edges_valid (α, β) (Finset.mem_filter.mp hα).2).2.2.subset xα = xβ := by
      intro α hα
      exact (hac' (α, β) (Finset.mem_filter.mp hα).2 xβ).mpr hxβ
    exact ⟨fun α hα ↦ (hall α hα).choose, fun α hα ↦ (hall α hα).choose_spec⟩
  have hle_star :
      factorMin θ' β + (∑ α ∈ inF, factorMin θ' α) + (∑ γ ∈ outF, factorMin θ' γ) ≤
      factorMin θ β + (∑ α ∈ inF, factorMin θ α) + (∑ γ ∈ outF, factorMin θ γ) := by
    obtain ⟨xβ, hxβ⟩ := hne β (hI'_factors ▸ hβ)
    obtain ⟨xIn, hxIn⟩ := hchoose xβ hxβ
    rw [← hkey xβ hxβ xIn hxIn]
    have h1 : factorMin θ' β ≤ θ' β xβ := factorMin_le θ' β xβ
    have h2 : ∑ α ∈ inF, factorMin θ' α ≤ ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) := by
      rw [← Finset.sum_attach inF (fun α ↦ factorMin θ' α)]
      exact Finset.sum_le_sum fun α _ ↦ factorMin_le θ' α.1 (xIn α.1 α.2)
    have h3 : ∑ γ ∈ outF, factorMin θ' γ ≤
        ∑ γ ∈ outF.attach,
          θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
            (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) := by
      rw [← Finset.sum_attach outF (fun γ ↦ factorMin θ' γ)]
      exact Finset.sum_le_sum fun γ _ ↦ factorMin_le θ' γ.1 _
    linarith
  have hdual_le : dualBound D.factors θ' ≤ dualBound D.factors θ := by
    rw [dualBound_eq_sum, dualBound_eq_sum]
    rw [← Finset.sum_sdiff hstarSub, ← Finset.sum_sdiff hstarSub]
    have h1 : ∑ δ ∈ D.factors \ starF, factorMin θ' δ =
        ∑ δ ∈ D.factors \ starF, factorMin θ δ := Finset.sum_congr rfl houtside_min
    rw [h1, hstar_sum_eq (factorMin θ'), hstar_sum_eq (factorMin θ)]
    linarith
  refine ⟨hdual_le, fun hge ↦ ?_⟩
  have heq_star :
      factorMin θ' β + (∑ α ∈ inF, factorMin θ' α) + (∑ γ ∈ outF, factorMin θ' γ) =
      factorMin θ β + (∑ α ∈ inF, factorMin θ α) + (∑ γ ∈ outF, factorMin θ γ) := by
    have hdual_eq : dualBound D.factors θ' = dualBound D.factors θ := le_antisymm hdual_le hge
    rw [dualBound_eq_sum, dualBound_eq_sum] at hdual_eq
    rw [← Finset.sum_sdiff hstarSub, ← Finset.sum_sdiff hstarSub] at hdual_eq
    have h1 : ∑ δ ∈ D.factors \ starF, factorMin θ' δ =
        ∑ δ ∈ D.factors \ starF, factorMin θ δ := Finset.sum_congr rfl houtside_min
    rw [h1, hstar_sum_eq (factorMin θ'), hstar_sum_eq (factorMin θ)] at hdual_eq
    linarith
  refine ⟨hI'_factors, fun δ hδ xδ hxδ ↦ ?_⟩
  have hδD : δ ∈ D.factors := hI'_factors ▸ hδ
  change θ' δ xδ ≤ factorMin θ' δ + 0
  rw [add_zero]
  by_cases hδ_star : δ ∈ starF
  · rcases Finset.mem_insert.mp hδ_star with rfl | hδ'
    · obtain ⟨xIn, hxIn⟩ := hchoose xδ hxδ
      have hk := hkey xδ hxδ xIn hxIn
      have h2 : ∑ α ∈ inF, factorMin θ' α ≤ ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) := by
        rw [← Finset.sum_attach inF (fun α ↦ factorMin θ' α)]
        exact Finset.sum_le_sum fun α _ ↦ factorMin_le θ' α.1 (xIn α.1 α.2)
      have h3 : ∑ γ ∈ outF, factorMin θ' γ ≤
          ∑ γ ∈ outF.attach,
            θ' γ.1 (restrictSub (D.edges_valid (δ, γ.1)
              (Finset.mem_filter.mp γ.2).2).2.2.subset xδ) := by
        rw [← Finset.sum_attach outF (fun γ ↦ factorMin θ' γ)]
        exact Finset.sum_le_sum fun γ _ ↦ factorMin_le θ' γ.1 _
      linarith
    · rcases Finset.mem_union.mp hδ' with hδ_in | hδ_out
      · have hδβ : (δ, β) ∈ D.edges := (Finset.mem_filter.mp hδ_in).2
        let xβ := restrictSub (D.edges_valid (δ, β) hδβ).2.2.subset xδ
        have hxβ : xβ ∈ I'.rel β := (hac' (δ, β) hδβ xβ).mp ⟨xδ, hxδ, rfl⟩
        obtain ⟨xIn₀, hxIn₀⟩ := hchoose xβ hxβ
        let xIn : ∀ α ∈ inF, LocalLabeling X α := fun α hα ↦
          if h : α = δ then h ▸ xδ else xIn₀ α hα
        have hxIn : ∀ α (hα : α ∈ inF), xIn α hα ∈ I'.rel α ∧
            restrictSub (D.edges_valid (α, β) (Finset.mem_filter.mp hα).2).2.2.subset (xIn α hα) =
              xβ := by
          intro α hα
          by_cases h : α = δ
          · subst h
            simpa [xIn] using ⟨hxδ, rfl⟩
          · simp only [xIn, h, ↓reduceDIte]
            exact hxIn₀ α hα
        have hk := hkey xβ hxβ xIn hxIn
        have h1 : factorMin θ' β ≤ θ' β xβ := factorMin_le θ' β xβ
        have h3 : ∑ γ ∈ outF, factorMin θ' γ ≤
            ∑ γ ∈ outF.attach,
              θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
                (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) := by
          rw [← Finset.sum_attach outF (fun γ ↦ factorMin θ' γ)]
          exact Finset.sum_le_sum fun γ _ ↦ factorMin_le θ' γ.1 _
        have h2_le : ∑ α ∈ inF.attach, factorMin θ' α.1 ≤
            ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) :=
          Finset.sum_le_sum fun α _ ↦ factorMin_le θ' α.1 (xIn α.1 α.2)
        have h2_eq : ∑ α ∈ inF.attach, factorMin θ' α.1 =
            ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) := by
          rw [Finset.sum_attach inF (fun α ↦ factorMin θ' α)] at h2_le ⊢
          linarith
        have hterm := (Finset.sum_eq_sum_iff_of_le
          (fun α _ ↦ factorMin_le θ' α.1 (xIn α.1 α.2))).mp h2_eq ⟨δ, hδ_in⟩
          (Finset.mem_attach _ _)
        have hxInδ : xIn δ hδ_in = xδ := by simp [xIn]
        rw [hxInδ] at hterm
        exact hterm.ge
      · have hβδ : (β, δ) ∈ D.edges := (Finset.mem_filter.mp hδ_out).2
        obtain ⟨xβ, hxβ, hxβ_eq⟩ := (hac' (β, δ) hβδ xδ).mpr hxδ
        obtain ⟨xIn, hxIn⟩ := hchoose xβ hxβ
        have hk := hkey xβ hxβ xIn hxIn
        have h1 : factorMin θ' β ≤ θ' β xβ := factorMin_le θ' β xβ
        have h2 : ∑ α ∈ inF, factorMin θ' α ≤ ∑ α ∈ inF.attach, θ' α.1 (xIn α.1 α.2) := by
          rw [← Finset.sum_attach inF (fun α ↦ factorMin θ' α)]
          exact Finset.sum_le_sum fun α _ ↦ factorMin_le θ' α.1 (xIn α.1 α.2)
        have h3_le : ∑ γ ∈ outF.attach, factorMin θ' γ.1 ≤
            ∑ γ ∈ outF.attach,
              θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
                (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) :=
          Finset.sum_le_sum fun γ _ ↦ factorMin_le θ' γ.1 _
        have h3_eq : ∑ γ ∈ outF.attach, factorMin θ' γ.1 =
            ∑ γ ∈ outF.attach,
              θ' γ.1 (restrictSub (D.edges_valid (β, γ.1)
                (Finset.mem_filter.mp γ.2).2).2.2.subset xβ) := by
          rw [Finset.sum_attach outF (fun γ ↦ factorMin θ' γ)] at h3_le ⊢
          linarith
        have hterm := (Finset.sum_eq_sum_iff_of_le
          (fun γ _ ↦ factorMin_le θ' γ.1 _)).mp h3_eq ⟨δ, hδ_out⟩ (Finset.mem_attach _ _)
        rw [hxβ_eq] at hterm
        exact hterm.ge
  · have hmem : δ ∈ D.factors \ starF := Finset.mem_sdiff.mpr ⟨hδD, hδ_star⟩
    rw [houtside δ hmem xδ, houtside_min δ hmem, hI'_min δ hδD xδ hxδ]

private theorem jConsistent_imp_no_blockAscent {D : FactorDAG V} {θ : CostVec X}
    (hcons : IsJConsistent D (cspEps D.factors θ 0)) :
    ∀ θ', Relation.ReflTransGen (BlockAscentStep D) θ θ' →
      dualBound D.factors θ' = dualBound D.factors θ := by
  obtain ⟨I', hsub, hne, hac⟩ := hcons
  suffices h : ∀ θ', Relation.ReflTransGen (BlockAscentStep D) θ θ' →
      dualBound D.factors θ' = dualBound D.factors θ ∧
      SubInstance I' (cspEps D.factors θ' 0) from fun θ' hstep ↦ (h θ' hstep).1
  intro θ' hstep
  induction hstep with
  | refl => exact ⟨rfl, hsub⟩
  | tail _ hlast ih =>
    rcases ih with ⟨heq, hsub'⟩
    rcases hlast with ⟨β, hβ, lam, hstar, rfl, hle⟩
    have hpres := star_step_preserves_jArcConsistent hsub' hne hac hβ hstar
    exact ⟨(le_antisymm hpres.1 hle).trans heq, hpres.2 hle⟩

private theorem not_jConsistent_imp_exists_edgeAscent {D : FactorDAG V} {θ : CostVec X}
    (hncons : ¬ IsJConsistent D (cspEps D.factors θ 0)) :
    ∃ θ', Relation.ReflTransGen (EdgeAscentStep D) θ θ' ∧
      dualBound D.factors θ < dualBound D.factors θ' := by
  classical
  let totalCard (I : CSPInstance X) : ℕ :=
    ∑ α ∈ D.factors, (Finset.univ.filter (fun x : LocalLabeling X α ↦ x ∈ I.rel α)).card
  have hmain : ∀ n : ℕ, ∀ (I : CSPInstance X) (θ' : CostVec X),
      totalCard I = n →
      SubInstance I (cspEps D.factors θ 0) →
      Relation.ReflTransGen (EdgeAscentStep D) θ θ' →
      (∀ α ∈ D.factors, ∀ x ∈ I.rel α, θ' α x = factorMin θ α) →
      (∀ α ∈ D.factors, ∀ x ∉ I.rel α, factorMin θ α < θ' α x) →
      ∃ θ'', Relation.ReflTransGen (EdgeAscentStep D) θ θ'' ∧
        dualBound D.factors θ < dualBound D.factors θ'' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro I θ' hcard hsubI hsteps hIn hOut
      by_cases hne : IsNonemptyCSP I
      · have hmin_eq : ∀ α ∈ D.factors, factorMin θ' α = factorMin θ α := by
          intro α hα
          apply le_antisymm
          · obtain ⟨x, hx⟩ := hne α (hsubI.1.symm ▸ hα)
            rw [← hIn α hα x hx]
            exact factorMin_le θ' α x
          · rw [le_factorMin_iff]
            intro x
            by_cases hx : x ∈ I.rel α
            · exact (hIn α hα x hx).ge
            · exact (hOut α hα x hx).le
        have hdual_eq : dualBound D.factors θ' = dualBound D.factors θ := by
          rw [dualBound_eq_sum, dualBound_eq_sum]
          exact Finset.sum_congr rfl hmin_eq
        by_cases hac : IsJArcConsistent D I
        · exact (hncons ⟨I, hsubI, hne, hac⟩).elim
        · rw [isJArcConsistent_iff_restrictSub] at hac
          push Not at hac
          obtain ⟨⟨α₀, β₀⟩, he, xβ, hbad⟩ := hac hsubI.1
          have hsub_e : β₀ ⊆ α₀ := (D.edges_valid (α₀, β₀) he).2.2.subset
          have he1 : α₀ ∈ D.factors := (D.edges_valid (α₀, β₀) he).1
          have he2 : β₀ ∈ D.factors := (D.edges_valid (α₀, β₀) he).2.1
          have hne_e : α₀ ≠ β₀ := (D.edges_valid (α₀, β₀) he).2.2.ne.symm
          rcases hbad with ⟨⟨xα₀, hxα₀, hxα₀_eq⟩, hnotβ⟩ | ⟨hno_sup, hmemβ⟩
          · -- Case 1: `xβ ∉ I.rel β₀` has `xα₀ ∈ I.rel α₀` restricting to `xβ`.
            have hpos : 0 < θ' β₀ xβ - factorMin θ β₀ := by
              linarith [hOut β₀ he2 xβ hnotβ]
            let η : ℝ := (θ' β₀ xβ - factorMin θ β₀) / 2
            have hη_pos : 0 < η := by positivity
            let f : LocalLabeling X β₀ → ℝ := fun y ↦ if y = xβ then -η else 0
            let lam : MessageVec X := elemMessage α₀ β₀ f
            let θ'' := reparam D θ' lam
            let I' : CSPInstance X :=
              { factors := I.factors
                rel := fun γ ↦
                  if h : γ = α₀ then
                    {x ∈ I.rel γ | restrictSub (h ▸ hsub_e) x ≠ xβ}
                  else I.rel γ }
            have hIn' : ∀ γ ∈ D.factors, ∀ x ∈ I'.rel γ, θ'' γ x = factorMin θ γ := by
              intro γ hγ x hx
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγα : γ = α₀
              · subst hγα
                have hx' : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ := by simpa [I'] using hx
                simp only [θ'', reparam_eq_add, lam, hΔ, hne_e, ↓reduceDIte, f, hx'.2, ↓reduceIte,
                  zero_sub, neg_zero, add_zero]
                exact hIn γ hγ x hx'.1
              · by_cases hγβ : γ = β₀
                · subst hγβ
                  have hx' : x ∈ I.rel γ := by simpa [I', hγα] using hx
                  have hneq : x ≠ xβ := fun heq ↦ hnotβ (heq ▸ hx')
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγα, ↓reduceDIte, f, hneq, ↓reduceIte,
                    sub_zero, add_zero]
                  exact hIn γ hγ x hx'
                · have hx' : x ∈ I.rel γ := by simpa [I', hγα] using hx
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, hγα, ↓reduceDIte, sub_self,
                    add_zero]
                  exact hIn γ hγ x hx'
            have hOut' : ∀ γ ∈ D.factors, ∀ x ∉ I'.rel γ, factorMin θ γ < θ'' γ x := by
              intro γ hγ x hx
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγα : γ = α₀
              · subst hγα
                by_cases hres : restrictSub hsub_e x = xβ
                · simp only [θ'', reparam_eq_add, lam, hΔ, hne_e, ↓reduceDIte, f, hres, ↓reduceIte,
                    zero_sub, neg_neg]
                  have hge : factorMin θ γ ≤ θ' γ x := by
                    by_cases hmem : x ∈ I.rel γ
                    · exact (hIn γ hγ x hmem).ge
                    · exact (hOut γ hγ x hmem).le
                  linarith
                · have hxnot : x ∉ I.rel γ := fun hmem ↦ hx (by simpa [I'] using ⟨hmem, hres⟩)
                  simp only [θ'', reparam_eq_add, lam, hΔ, hne_e, ↓reduceDIte, f, hres, ↓reduceIte,
                    zero_sub, neg_zero, add_zero]
                  exact hOut γ hγ x hxnot
              · by_cases hγβ : γ = β₀
                · subst hγβ
                  have hxnot : x ∉ I.rel γ := by simpa [I', hγα] using hx
                  by_cases hxeq : x = xβ
                  · subst hxeq
                    simp only [θ'', reparam_eq_add, lam, hΔ, hγα, ↓reduceDIte, f, ↓reduceIte,
                      sub_zero]
                    have hη_eq : η = (θ' γ x - factorMin θ γ) / 2 := rfl
                    linarith
                  · simp only [θ'', reparam_eq_add, lam, hΔ, hγα, ↓reduceDIte, f, hxeq, ↓reduceIte,
                      sub_zero, add_zero]
                    exact hOut γ hγ x hxnot
                · have hxnot : x ∉ I.rel γ := by simpa [I', hγα] using hx
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, hγα, ↓reduceDIte, sub_self,
                    add_zero]
                  exact hOut γ hγ x hxnot
            have hle_dual : dualBound D.factors θ' ≤ dualBound D.factors θ'' := by
              rw [hdual_eq]
              rw [dualBound_eq_sum, dualBound_eq_sum]
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              rw [le_factorMin_iff]
              intro x
              by_cases hx : x ∈ I'.rel γ
              · exact (hIn' γ hγ x hx).ge
              · exact (hOut' γ hγ x hx).le
            have hstep' : EdgeAscentStep D θ' θ'' :=
              ⟨(α₀, β₀), he, lam, isSingleEdgeMessage_elemMessage he f, rfl, hle_dual⟩
            have hsubI' : SubInstance I' (cspEps D.factors θ 0) := by
              refine ⟨hsubI.1, fun γ hγ x hx ↦ hsubI.2 γ hγ ?_⟩
              by_cases hγα : γ = α₀
              · subst hγα
                exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ).1
              · simpa [I', hγα] using hx
            have hcard_lt : totalCard I' < totalCard I := by
              apply Finset.sum_lt_sum
              · intro γ _
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                by_cases hγα : γ = α₀
                · subst hγα
                  exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ).1
                · simpa [I', hγα] using hx
              · refine ⟨α₀, he1, Finset.card_lt_card ⟨?_, ?_⟩⟩
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, I', ↓reduceDIte,
                    Set.mem_ofPred_eq] at hx ⊢
                  exact hx.1
                · intro hsubF
                  have hmemF' := hsubF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxα₀⟩)
                  simp [I', hxα₀_eq] at hmemF'
            exact ih (totalCard I') (hcard ▸ hcard_lt) I' θ'' rfl hsubI'
              (hsteps.tail hstep') hIn' hOut'
          · -- Case 2: `xβ ∈ I.rel β₀` has no support in `I.rel α₀`.
            let S : Finset (LocalLabeling X α₀) :=
              Finset.univ.filter (fun xα ↦ restrictSub hsub_e xα = xβ)
            have hSne : S.Nonempty := by
              obtain ⟨xα, hxα⟩ := exists_local_extension hsub_e xβ
              exact ⟨xα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxα⟩⟩
            have hSpos : ∀ xα ∈ S, 0 < θ' α₀ xα - factorMin θ α₀ := by
              intro xα hxα
              have hnot : xα ∉ I.rel α₀ := fun hmem ↦
                hno_sup xα hmem (Finset.mem_filter.mp hxα).2
              linarith [hOut α₀ he1 xα hnot]
            let g : ℝ := S.inf' hSne (fun xα ↦ θ' α₀ xα - factorMin θ α₀)
            have hg_pos : 0 < g := by
              rw [Finset.lt_inf'_iff]
              exact hSpos
            let η : ℝ := g / 2
            have hη_pos : 0 < η := by positivity
            let f : LocalLabeling X β₀ → ℝ := fun y ↦ if y = xβ then η else 0
            let lam : MessageVec X := elemMessage α₀ β₀ f
            let θ'' := reparam D θ' lam
            let I' : CSPInstance X :=
              { factors := I.factors
                rel := fun γ ↦ if h : γ = β₀ then I.rel γ \ {h.symm ▸ xβ} else I.rel γ }
            have hIn' : ∀ γ ∈ D.factors, ∀ x ∈ I'.rel γ, θ'' γ x = factorMin θ γ := by
              intro γ hγ x hx
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγβ : γ = β₀
              · subst hγβ
                have hx' : x ∈ I.rel γ ∧ x ≠ xβ := by simpa [I'] using hx
                simp only [θ'', reparam_eq_add, lam, hΔ, ↓reduceDIte, hne_e.symm, f, hx'.2,
                  ↓reduceIte, sub_zero, add_zero]
                exact hIn γ hγ x hx'.1
              · by_cases hγα : γ = α₀
                · subst hγα
                  have hx' : x ∈ I.rel γ := by simpa [I', hγβ] using hx
                  have hneq : restrictSub hsub_e x ≠ xβ := hno_sup x hx'
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, ↓reduceDIte, f, hneq, ↓reduceIte,
                    zero_sub, neg_zero, add_zero]
                  exact hIn γ hγ x hx'
                · have hx' : x ∈ I.rel γ := by simpa [I', hγβ] using hx
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, hγα, ↓reduceDIte, sub_self,
                    add_zero]
                  exact hIn γ hγ x hx'
            have hOut' : ∀ γ ∈ D.factors, ∀ x ∉ I'.rel γ, factorMin θ γ < θ'' γ x := by
              intro γ hγ x hx
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγβ : γ = β₀
              · subst hγβ
                by_cases hxeq : x = xβ
                · subst hxeq
                  simp only [θ'', reparam_eq_add, lam, hΔ, ↓reduceDIte, hne_e.symm, f, ↓reduceIte,
                    sub_zero]
                  rw [hIn γ hγ x hmemβ]
                  linarith
                · have hxnot : x ∉ I.rel γ := fun hmem ↦ hx (by simpa [I'] using ⟨hmem, hxeq⟩)
                  simp only [θ'', reparam_eq_add, lam, hΔ, ↓reduceDIte, hne_e.symm, f, hxeq,
                    ↓reduceIte, sub_zero, add_zero]
                  exact hOut γ hγ x hxnot
              · by_cases hγα : γ = α₀
                · subst hγα
                  have hxnot : x ∉ I.rel γ := by simpa [I', hγβ] using hx
                  by_cases hres : restrictSub hsub_e x = xβ
                  · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres⟩
                    have hgle : g ≤ θ' γ x - factorMin θ γ := Finset.inf'_le _ hxS
                    simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, ↓reduceDIte, f, hres, ↓reduceIte,
                      zero_sub]
                    have hη_eq : η = g / 2 := rfl
                    linarith
                  · simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, ↓reduceDIte, f, hres, ↓reduceIte,
                      zero_sub, neg_zero, add_zero]
                    exact hOut γ hγ x hxnot
                · have hxnot : x ∉ I.rel γ := by simpa [I', hγβ] using hx
                  simp only [θ'', reparam_eq_add, lam, hΔ, hγβ, hγα, ↓reduceDIte, sub_self,
                    add_zero]
                  exact hOut γ hγ x hxnot
            have hle_dual : dualBound D.factors θ' ≤ dualBound D.factors θ'' := by
              rw [hdual_eq]
              rw [dualBound_eq_sum, dualBound_eq_sum]
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              rw [le_factorMin_iff]
              intro x
              by_cases hx : x ∈ I'.rel γ
              · exact (hIn' γ hγ x hx).ge
              · exact (hOut' γ hγ x hx).le
            have hstep' : EdgeAscentStep D θ' θ'' :=
              ⟨(α₀, β₀), he, lam, isSingleEdgeMessage_elemMessage he f, rfl, hle_dual⟩
            have hsubI' : SubInstance I' (cspEps D.factors θ 0) := by
              refine ⟨hsubI.1, fun γ hγ x hx ↦ hsubI.2 γ hγ ?_⟩
              by_cases hγβ : γ = β₀
              · subst hγβ
                exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ x ≠ xβ).1
              · simpa [I', hγβ] using hx
            have hcard_lt : totalCard I' < totalCard I := by
              apply Finset.sum_lt_sum
              · intro γ _
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                by_cases hγβ : γ = β₀
                · subst hγβ
                  exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ x ≠ xβ).1
                · simpa [I', hγβ] using hx
              · refine ⟨β₀, he2, Finset.card_lt_card ⟨?_, ?_⟩⟩
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, I', ↓reduceDIte,
                    Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
                  exact hx.1
                · intro hsubF
                  have hmemF' := hsubF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemβ⟩)
                  simp [I'] at hmemF'
            exact ih (totalCard I') (hcard ▸ hcard_lt) I' θ'' rfl hsubI'
              (hsteps.tail hstep') hIn' hOut'
      · -- Some `I.rel γ` is empty: `Φ(θ') > Φ(θ)` already!
        rw [isNonemptyCSP_iff] at hne
        push Not at hne
        obtain ⟨γ, hγI, hγempty⟩ := hne
        have hγ : γ ∈ D.factors := by rwa [hsubI.1, cspEps_factors] at hγI
        refine ⟨θ', hsteps, ?_⟩
        rw [dualBound_eq_sum, dualBound_eq_sum]
        apply Finset.sum_lt_sum
        · intro α hα
          rw [le_factorMin_iff]
          intro x
          by_cases hx : x ∈ I.rel α
          · exact (hIn α hα x hx).ge
          · exact (hOut α hα x hx).le
        · refine ⟨γ, hγ, ?_⟩
          rw [lt_factorMin_iff]
          intro x
          apply hOut γ hγ x
          simp [hγempty]
  refine hmain (totalCard (cspEps D.factors θ 0)) (cspEps D.factors θ 0) θ rfl
    ⟨rfl, fun _ _ _ h ↦ h⟩ Relation.ReflTransGen.refl ?_ ?_
  · intro α _ x hx
    exact le_antisymm (by linarith [show θ α x ≤ factorMin θ α + 0 from hx]) (factorMin_le θ α x)
  · intro α _ x hx
    have hnot : ¬ θ α x ≤ factorMin θ α + 0 := hx
    linarith

/-- Proposition 2(b) (`main.tex:347-349`): `CSP_0(θ)` is `J`-consistent if and only if `θ` is a
local maximum of block-coordinate ascent (no finite sequence of non-decreasing single-factor star
reparameterizations strictly increases `Φ(θ)`). -/
theorem prop_cspZero_jConsistent_iff_localMax (D : FactorDAG V) (θ : CostVec X) :
    IsJConsistent D (cspEps D.factors θ 0) ↔
    ∀ θ', Relation.ReflTransGen (BlockAscentStep D) θ θ' →
      dualBound D.factors θ' ≤ dualBound D.factors θ := by
  constructor
  · intro hcons θ' hsteps
    exact (jConsistent_imp_no_blockAscent hcons θ' hsteps).le
  · intro hmax
    by_contra hncons
    obtain ⟨θ', hsteps, hlt⟩ := not_jConsistent_imp_exists_edgeAscent hncons
    have hblock : Relation.ReflTransGen (BlockAscentStep D) θ θ' :=
      Relation.ReflTransGen.mono (fun _ _ h ↦ blockAscentStep_of_edgeAscentStep h) _ _ hsteps
    exact (not_lt_of_ge (hmax θ' hblock)) hlt

/-- Single-edge equivalent of Proposition 2(b): `CSP_0(θ)` is `J`-consistent if and only if no
finite sequence of non-decreasing single-edge reparameterizations strictly increases `Φ(θ)`. -/
theorem prop_cspZero_jConsistent_iff_edgeLocalMax (D : FactorDAG V) (θ : CostVec X) :
    IsJConsistent D (cspEps D.factors θ 0) ↔
    ∀ θ', Relation.ReflTransGen (EdgeAscentStep D) θ θ' →
      dualBound D.factors θ' ≤ dualBound D.factors θ := by
  constructor
  · intro hcons θ' hsteps
    have hblock : Relation.ReflTransGen (BlockAscentStep D) θ θ' :=
      Relation.ReflTransGen.mono (fun _ _ h ↦ blockAscentStep_of_edgeAscentStep h) _ _ hsteps
    exact ((prop_cspZero_jConsistent_iff_localMax D θ).mp hcons) θ' hblock
  · intro hmax
    by_contra hncons
    obtain ⟨θ', hsteps, hlt⟩ := not_jConsistent_imp_exists_edgeAscent hncons
    exact (not_lt_of_ge (hmax θ' hsteps)) hlt

end Proposition2b

section ArcConsistencyClosure

variable {V : Type*} {X : V → Type*}

/-- The maximal `J`-arc-consistent sub-instance of `I`, defined as the pointwise union of all
`J`-arc-consistent sub-instances of `I` (`main.tex:362-363`). -/
@[expose] public def jacClosure (D : FactorDAG V) (I : CSPInstance X) : CSPInstance X where
  factors := D.factors
  rel α := {xα | ∃ I' : CSPInstance X, SubInstance I' I ∧ IsJArcConsistent D I' ∧ xα ∈ I'.rel α}

theorem jacClosure_subInstance {D : FactorDAG V} {I : CSPInstance X} (hF : I.factors = D.factors) :
    SubInstance (jacClosure D I) I := by
  refine ⟨hF.symm, fun α hα x hx ↦ ?_⟩
  rcases hx with ⟨I', hsub, hac, hx'⟩
  exact hsub.2 α (hac.1.symm ▸ hα) hx'

theorem jacClosure_isJArcConsistent (D : FactorDAG V) (I : CSPInstance X) :
    IsJArcConsistent D (jacClosure D I) := by
  refine ⟨rfl, fun e he ↦ ?_⟩
  ext xβ
  constructor
  · rintro ⟨xα, ⟨I', hsub, hac, hxα⟩, hagree⟩
    have hxβ : xβ ∈ I'.rel e.2 := by
      rw [← hac.2 e he]
      exact ⟨xα, hxα, hagree⟩
    exact ⟨I', hsub, hac, hxβ⟩
  · rintro ⟨I', hsub, hac, hxβ⟩
    have hxβ' := hxβ
    rw [← hac.2 e he] at hxβ'
    rcases hxβ' with ⟨xα, hxα, hagree⟩
    exact ⟨xα, ⟨I', hsub, hac, hxα⟩, hagree⟩

theorem subInstance_jacClosure {D : FactorDAG V} {I I' : CSPInstance X}
    (hsub : SubInstance I' I) (hac : IsJArcConsistent D I') :
    SubInstance I' (jacClosure D I) :=
  ⟨hac.1, fun _ _ _ hx ↦ ⟨I', hsub, hac, hx⟩⟩

theorem isJConsistent_iff_jacClosure_nonempty {D : FactorDAG V} {I : CSPInstance X}
    (hF : I.factors = D.factors) :
    IsJConsistent D I ↔ IsNonemptyCSP (jacClosure D I) := by
  constructor
  · rintro ⟨I', hsub, hne, hac⟩ α hα
    obtain ⟨x, hx⟩ := hne α (hac.1.symm ▸ hα)
    exact ⟨x, ⟨I', hsub, hac, hx⟩⟩
  · intro hne
    exact ⟨jacClosure D I, jacClosure_subInstance hF, hne, jacClosure_isJArcConsistent D I⟩

theorem jacClosure_mono {D : FactorDAG V} {I₁ I₂ : CSPInstance X}
    (hsub : SubInstance I₁ I₂) :
    SubInstance (jacClosure D I₁) (jacClosure D I₂) := by
  refine ⟨rfl, fun α _ x hx ↦ ?_⟩
  rcases hx with ⟨I', hsub', hac', hx'⟩
  refine ⟨I', ⟨hsub'.1.trans hsub.1, fun β hβ y hy ↦ ?_⟩, hac', hx'⟩
  exact hsub.2 β (hsub'.1 ▸ hβ) (hsub'.2 β hβ hy)

/-- The 2-CSP arc consistency closure on graph `G` (`main.tex:361-370`). -/
@[expose] public def acClosure [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : CSPInstance X) : CSPInstance X :=
  jacClosure (graphDAG G) I

/-- Characterization of 2-CSP arc consistency in terms of unary and pairwise domains
(`main.tex:357-358, 365-370`). -/
theorem isArcConsistent_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : CSPInstance X}
    (hI_congr : ∀ {α β : Finset V}, α = β → ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
      (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) → (x ∈ I.rel α ↔ y ∈ I.rel β)) :
    IsArcConsistent G I ↔
      I.factors = graphFactors G ∧
      ∀ (u v : V) (hadj : G.Adj u v),
        (∀ a b, (a, b) ∈ pairDomain I hadj.ne → a ∈ unaryDomain I u) ∧
        (∀ a ∈ unaryDomain I u, ∃ b : X v, (a, b) ∈ pairDomain I hadj.ne) := by
  rw [isArcConsistent_eq, isJArcConsistent_iff_restrictSub]
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun u v hadj ↦ ?_⟩
    have huv : u ≠ v := hadj.ne
    have he : ({u, v}, {u}) ∈ (graphDAG G).edges := by
      rw [graphDAG_edges, mem_hasseEdges]
      refine ⟨pair_mem_graphFactors G hadj, singleton_mem_graphFactors G u, ?_, ?_⟩
      · rw [Finset.ssubset_iff_of_subset (by simp)]
        exact ⟨v, by simp, by simp [huv.symm]⟩
      · rw [Finset.card_pair huv, Finset.card_singleton]
    have hsub_u : ({u} : Finset V) ⊆ {u, v} := by simp
    constructor
    · intro a b hab
      have hres : restrictSub hsub_u (mkPair huv a b) = mkSingleton u a := by
        funext ⟨w, hw⟩
        rcases Finset.mem_singleton.mp hw with rfl
        rw [restrictSub_apply, mkPair_apply_left, mkSingleton_apply]
      exact (h ({u, v}, {u}) he (mkSingleton u a)).mp ⟨mkPair huv a b, hab, hres⟩
    · intro a ha
      obtain ⟨xα, hxα, hres⟩ := (h ({u, v}, {u}) he (mkSingleton u a)).mpr ha
      refine ⟨evalPairRight xα, ?_⟩
      have hleft : evalPairLeft xα = a := by
        have := congrFun hres ⟨u, Finset.mem_singleton_self u⟩
        simpa only [restrictSub_apply, evalPairLeft_eq, mkSingleton_apply] using this
      change mkPair huv a (evalPairRight xα) ∈ I.rel {u, v}
      rw [← hleft, mkPair_evalPair]
      exact hxα
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun e he xβ ↦ ?_⟩
    have he' := mem_hasseEdges.mp he
    have hcard1 : e.1.card ≤ 2 := card_le_two_of_mem_graphFactors he'.1
    have hne2 : e.2.Nonempty := nonempty_of_mem_graphFactors he'.2.1
    have hcard2_pos : 1 ≤ e.2.card := Finset.card_pos.mpr hne2
    have hcard2_eq : e.2.card = 1 := by omega
    have hcard1_eq : e.1.card = 2 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard2_eq
    obtain ⟨a, b, hab, he1⟩ := Finset.card_eq_two.mp hcard1_eq
    have hu_in : u ∈ ({a, b} : Finset V) := by
      have := he'.2.2.1.subset
      rw [hu, he1] at this
      exact this (Finset.mem_singleton_self u)
    have hex_v : ∃ v : V, u ≠ v ∧ e.1 = {u, v} := by
      rcases Finset.mem_insert.mp hu_in with rfl | hu'
      · exact ⟨b, hab, he1⟩
      · rcases Finset.mem_singleton.mp hu' with rfl
        exact ⟨a, hab.symm, by rw [he1, Finset.pair_comm]⟩
    obtain ⟨v, huv, he1'⟩ := hex_v
    have hadj : G.Adj u v := (pair_mem_graphFactors_iff huv).mp (he1' ▸ he'.1)
    have hpair := h u v hadj
    rcases e with ⟨α, β⟩
    dsimp only at hu he1' xβ ⊢
    subst hu
    have hsub_e : ({u} : Finset V) ⊆ α := ((graphDAG G).edges_valid (α, {u}) he).2.2.subset
    constructor
    · rintro ⟨xα, hxα, hres⟩
      let a₀ := evalSingleton xβ
      have hαeq : α = {u, v} := he1'
      let xuv : LocalLabeling X {u, v} := hαeq ▸ xα
      have hxuv : xuv ∈ I.rel {u, v} := by
        apply (hI_congr hαeq (x := xα) (y := xuv) ?_).mp hxα
        intro w h1 h2
        subst hαeq
        rfl
      have hleft : evalPairLeft xuv = a₀ := by
        have h1 := congrFun hres ⟨u, Finset.mem_singleton_self u⟩
        have h2 : xuv ⟨u, Finset.mem_insert_self u {v}⟩ =
            xα ⟨u, hsub_e (Finset.mem_singleton_self u)⟩ := by
          subst hαeq
          rfl
        simpa only [a₀, evalPairLeft_eq, evalSingleton_eq, restrictSub_apply, h2] using h1
      have hmemPair : (a₀, evalPairRight xuv) ∈ pairDomain I hadj.ne := by
        change mkPair hadj.ne a₀ (evalPairRight xuv) ∈ I.rel {u, v}
        rw [← hleft, mkPair_evalPair]
        exact hxuv
      have ha₀ : a₀ ∈ unaryDomain I u := hpair.1 a₀ (evalPairRight xuv) hmemPair
      rw [mem_unaryDomain_iff, mkSingleton_evalSingleton] at ha₀
      exact ha₀
    · intro hxβ
      have ha₀ : evalSingleton xβ ∈ unaryDomain I u := by
        rw [mem_unaryDomain_iff, mkSingleton_evalSingleton]
        exact hxβ
      obtain ⟨b₀, hb₀⟩ := hpair.2 (evalSingleton xβ) ha₀
      have hαeq : α = {u, v} := he1'
      let xα : LocalLabeling X α := hαeq.symm ▸ mkPair hadj.ne (evalSingleton xβ) b₀
      refine ⟨xα, ?_, ?_⟩
      · apply (hI_congr hαeq.symm
          (x := mkPair hadj.ne (evalSingleton xβ) b₀) (y := xα) ?_).mp hb₀
        intro w h1 h2
        subst hαeq
        rfl
      · funext ⟨w, hw⟩
        have hw' : w = u := Finset.mem_singleton.mp hw
        subst hw'
        have h1 : xα ⟨w, hsub_e (Finset.mem_singleton_self w)⟩ =
            mkPair hadj.ne (evalSingleton xβ) b₀ ⟨w, Finset.mem_insert_self w {v}⟩ := by
          subst hαeq
          rfl
        rw [restrictSub_apply, h1, mkPair_apply_left, evalSingleton_eq]

/-- Positive-margin reparameterization simulation of `J`-AC (used for Algorithm 1 Line 2):
for any `ε > 0`, there is a reparameterization `lam` on `D` and `ε₁ > 0` keeping every factor
minimum non-decreased and raising every local labeling outside `jacClosure D (cspEps D.factors θ ε)`
to at least `factorMin θ α + ε₁`. -/
theorem jac_reparam_eps [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (D : FactorDAG V) (θ : CostVec X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : MessageVec X) (ε₁ : ℝ), 0 < ε₁ ∧
      (∀ α ∈ D.factors, factorMin θ α ≤ factorMin (reparam D θ lam) α) ∧
      (∀ α ∈ D.factors, ∀ x ∉ (jacClosure D (cspEps D.factors θ ε)).rel α,
        factorMin θ α + ε₁ ≤ reparam D θ lam α x) := by
  classical
  let totalCard (I : CSPInstance X) : ℕ :=
    ∑ α ∈ D.factors, (Finset.univ.filter (fun x : LocalLabeling X α ↦ x ∈ I.rel α)).card
  have hmain : ∀ n : ℕ, ∀ (I : CSPInstance X) (lam : MessageVec X) (δ : ℝ),
      totalCard I = n →
      SubInstance I (cspEps D.factors θ ε) →
      SubInstance (jacClosure D (cspEps D.factors θ ε)) I →
      0 < δ →
      (∀ α ∈ D.factors, factorMin θ α ≤ factorMin (reparam D θ lam) α) →
      (∀ α ∈ D.factors, ∀ x ∉ I.rel α, factorMin θ α + δ ≤ reparam D θ lam α x) →
      ∃ (lam' : MessageVec X) (ε₁ : ℝ), 0 < ε₁ ∧
        (∀ α ∈ D.factors, factorMin θ α ≤ factorMin (reparam D θ lam') α) ∧
        (∀ α ∈ D.factors, ∀ x ∉ (jacClosure D (cspEps D.factors θ ε)).rel α,
          factorMin θ α + ε₁ ≤ reparam D θ lam' α x) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro I lam δ hcard hsubI hclosSub hδ hmin hOut
      by_cases hac : IsJArcConsistent D I
      · have hIsub : SubInstance I (jacClosure D (cspEps D.factors θ ε)) :=
          subInstance_jacClosure hsubI hac
        refine ⟨lam, δ, hδ, hmin, fun α hα x hx ↦ hOut α hα x ?_⟩
        exact fun hmem ↦ hx (hIsub.2 α (hac.1.symm ▸ hα) hmem)
      · rw [isJArcConsistent_iff_restrictSub] at hac
        push Not at hac
        obtain ⟨⟨α₀, β₀⟩, he, xβ, hbad⟩ := hac hsubI.1
        have hsub_e : β₀ ⊆ α₀ := (D.edges_valid (α₀, β₀) he).2.2.subset
        have he1 : α₀ ∈ D.factors := (D.edges_valid (α₀, β₀) he).1
        have he2 : β₀ ∈ D.factors := (D.edges_valid (α₀, β₀) he).2.1
        have hne_e : α₀ ≠ β₀ := (D.edges_valid (α₀, β₀) he).2.2.ne.symm
        let θ' := reparam D θ lam
        have hge_all : ∀ α ∈ D.factors, ∀ x, factorMin θ α ≤ θ' α x := fun α hα x ↦
          (hmin α hα).trans (factorMin_le θ' α x)
        rcases hbad with ⟨⟨xα₀, hxα₀, hxα₀_eq⟩, hnotβ⟩ | ⟨hno_sup, hmemβ⟩
        · let η : ℝ := δ / 2
          have hη : 0 < η := by positivity
          have hη_eq : η = δ / 2 := rfl
          let f : LocalLabeling X β₀ → ℝ := fun y ↦ if y = xβ then -η else 0
          let lamStep := elemMessage α₀ β₀ f
          let lam' := lam + lamStep
          have hreparam : reparam D θ lam' = reparam D θ' lamStep :=
            (reparam_reparam D θ lam lamStep).symm
          let I' : CSPInstance X :=
            { factors := I.factors
              rel := fun γ ↦
                if h : γ = α₀ then
                  {x ∈ I.rel γ | restrictSub (h ▸ hsub_e) x ≠ xβ}
                else I.rel γ }
          have hOut' : ∀ γ ∈ D.factors, ∀ x ∉ I'.rel γ,
              factorMin θ γ + η ≤ reparam D θ lam' γ x := by
            intro γ hγ x hx
            rw [hreparam]
            have hΔ := reparamDelta_elemMessage D he f γ x
            by_cases hγα : γ = α₀
            · subst hγα
              by_cases hres : restrictSub hsub_e x = xβ
              · simp only [reparam_eq_add, lamStep, hΔ, hne_e, ↓reduceDIte, f, hres, ↓reduceIte,
                  zero_sub, neg_neg]
                linarith [hge_all γ hγ x]
              · have hxnot : x ∉ I.rel γ := fun hmem ↦ hx (by simpa [I'] using ⟨hmem, hres⟩)
                simp only [reparam_eq_add, lamStep, hΔ, hne_e, ↓reduceDIte, f, hres, ↓reduceIte,
                  zero_sub, neg_zero, add_zero]
                linarith [hOut γ hγ x hxnot]
            · by_cases hγβ : γ = β₀
              · subst hγβ
                have hxnot : x ∉ I.rel γ := by simpa [I', hγα] using hx
                by_cases hxeq : x = xβ
                · subst hxeq
                  simp only [reparam_eq_add, lamStep, hΔ, hγα, ↓reduceDIte, f, ↓reduceIte, sub_zero]
                  linarith [hOut γ hγ x hxnot]
                · simp only [reparam_eq_add, lamStep, hΔ, hγα, ↓reduceDIte, f, hxeq, ↓reduceIte,
                    sub_zero, add_zero]
                  linarith [hOut γ hγ x hxnot]
              · have hxnot : x ∉ I.rel γ := by simpa [I', hγα] using hx
                simp only [reparam_eq_add, lamStep, hΔ, hγβ, hγα, ↓reduceDIte, sub_self, add_zero]
                linarith [hOut γ hγ x hxnot]
          have hmin' : ∀ γ ∈ D.factors, factorMin θ γ ≤ factorMin (reparam D θ lam') γ := by
            intro γ hγ
            rw [le_factorMin_iff]
            intro x
            by_cases hx : x ∈ I'.rel γ
            · rw [hreparam]
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγα : γ = α₀
              · subst hγα
                have hx' : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ := by simpa [I'] using hx
                simp only [reparam_eq_add, lamStep, hΔ, hne_e, ↓reduceDIte, f, hx'.2, ↓reduceIte,
                  zero_sub, neg_zero, add_zero]
                exact hge_all γ hγ x
              · by_cases hγβ : γ = β₀
                · subst hγβ
                  have hx' : x ∈ I.rel γ := by simpa [I', hγα] using hx
                  have hneq : x ≠ xβ := fun heq ↦ hnotβ (heq ▸ hx')
                  simp only [reparam_eq_add, lamStep, hΔ, hγα, ↓reduceDIte, f, hneq, ↓reduceIte,
                    sub_zero, add_zero]
                  exact hge_all γ hγ x
                · simp only [reparam_eq_add, lamStep, hΔ, hγβ, hγα, ↓reduceDIte, sub_self, add_zero]
                  exact hge_all γ hγ x
            · linarith [hOut' γ hγ x hx]
          have hclosSub' : SubInstance (jacClosure D (cspEps D.factors θ ε)) I' := by
            refine ⟨hsubI.1.symm, fun γ hγ x hx ↦ ?_⟩
            have hxI : x ∈ I.rel γ := hclosSub.2 γ hγ hx
            by_cases hγα : γ = α₀
            · subst hγα
              simp only [I', ↓reduceDIte, Set.mem_ofPred_eq]
              refine ⟨hxI, fun hres ↦ ?_⟩
              have hacC := (isJArcConsistent_iff_restrictSub.mp
                (jacClosure_isJArcConsistent D (cspEps D.factors θ ε))).2
              have hxβC : xβ ∈ (jacClosure D (cspEps D.factors θ ε)).rel β₀ :=
                (hacC (γ, β₀) he xβ).mp ⟨x, hx, hres⟩
              exact hnotβ (hclosSub.2 β₀ he2 hxβC)
            · simpa [I', hγα] using hxI
          have hsubI' : SubInstance I' (cspEps D.factors θ ε) := by
            refine ⟨hsubI.1, fun γ hγ x hx ↦ hsubI.2 γ hγ ?_⟩
            by_cases hγα : γ = α₀
            · subst hγα
              exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ).1
            · simpa [I', hγα] using hx
          have hcard_lt : totalCard I' < totalCard I := by
            apply Finset.sum_lt_sum
            · intro γ _
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases hγα : γ = α₀
              · subst hγα
                exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ restrictSub hsub_e x ≠ xβ).1
              · simpa [I', hγα] using hx
            · refine ⟨α₀, he1, Finset.card_lt_card ⟨?_, ?_⟩⟩
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, I', ↓reduceDIte,
                  Set.mem_ofPred_eq] at hx ⊢
                exact hx.1
              · intro hsubF
                have hmemF' := hsubF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxα₀⟩)
                simp [I', hxα₀_eq] at hmemF'
          exact ih (totalCard I') (hcard ▸ hcard_lt) I' lam' η rfl hsubI' hclosSub' hη hmin' hOut'
        · let η : ℝ := δ / 2
          have hη : 0 < η := by positivity
          have hη_eq : η = δ / 2 := rfl
          let f : LocalLabeling X β₀ → ℝ := fun y ↦ if y = xβ then η else 0
          let lamStep := elemMessage α₀ β₀ f
          let lam' := lam + lamStep
          have hreparam : reparam D θ lam' = reparam D θ' lamStep :=
            (reparam_reparam D θ lam lamStep).symm
          let I' : CSPInstance X :=
            { factors := I.factors
              rel := fun γ ↦ if h : γ = β₀ then I.rel γ \ {h.symm ▸ xβ} else I.rel γ }
          have hOut' : ∀ γ ∈ D.factors, ∀ x ∉ I'.rel γ,
              factorMin θ γ + η ≤ reparam D θ lam' γ x := by
            intro γ hγ x hx
            rw [hreparam]
            have hΔ := reparamDelta_elemMessage D he f γ x
            by_cases hγβ : γ = β₀
            · subst hγβ
              by_cases hxeq : x = xβ
              · subst hxeq
                simp only [reparam_eq_add, lamStep, hΔ, ↓reduceDIte, hne_e.symm, f, ↓reduceIte,
                  sub_zero]
                linarith [hge_all γ hγ x]
              · have hxnot : x ∉ I.rel γ := fun hmem ↦ hx (by simpa [I'] using ⟨hmem, hxeq⟩)
                simp only [reparam_eq_add, lamStep, hΔ, ↓reduceDIte, hne_e.symm, f, hxeq,
                  ↓reduceIte, sub_zero, add_zero]
                linarith [hOut γ hγ x hxnot]
            · by_cases hγα : γ = α₀
              · subst hγα
                have hxnot : x ∉ I.rel γ := by simpa [I', hγβ] using hx
                by_cases hres : restrictSub hsub_e x = xβ
                · simp only [reparam_eq_add, lamStep, hΔ, hγβ, ↓reduceDIte, f, hres, ↓reduceIte,
                    zero_sub]
                  linarith [hOut γ hγ x hxnot]
                · simp only [reparam_eq_add, lamStep, hΔ, hγβ, ↓reduceDIte, f, hres, ↓reduceIte,
                    zero_sub, neg_zero, add_zero]
                  linarith [hOut γ hγ x hxnot]
              · have hxnot : x ∉ I.rel γ := by simpa [I', hγβ] using hx
                simp only [reparam_eq_add, lamStep, hΔ, hγβ, hγα, ↓reduceDIte, sub_self, add_zero]
                linarith [hOut γ hγ x hxnot]
          have hmin' : ∀ γ ∈ D.factors, factorMin θ γ ≤ factorMin (reparam D θ lam') γ := by
            intro γ hγ
            rw [le_factorMin_iff]
            intro x
            by_cases hx : x ∈ I'.rel γ
            · rw [hreparam]
              have hΔ := reparamDelta_elemMessage D he f γ x
              by_cases hγβ : γ = β₀
              · subst hγβ
                have hx' : x ∈ I.rel γ ∧ x ≠ xβ := by simpa [I'] using hx
                simp only [reparam_eq_add, lamStep, hΔ, ↓reduceDIte, hne_e.symm, f, hx'.2,
                  ↓reduceIte, sub_zero, add_zero]
                exact hge_all γ hγ x
              · by_cases hγα : γ = α₀
                · subst hγα
                  have hx' : x ∈ I.rel γ := by simpa [I', hγβ] using hx
                  have hneq : restrictSub hsub_e x ≠ xβ := hno_sup x hx'
                  simp only [reparam_eq_add, lamStep, hΔ, hγβ, ↓reduceDIte, f, hneq, ↓reduceIte,
                    zero_sub, neg_zero, add_zero]
                  exact hge_all γ hγ x
                · simp only [reparam_eq_add, lamStep, hΔ, hγβ, hγα, ↓reduceDIte, sub_self, add_zero]
                  exact hge_all γ hγ x
            · linarith [hOut' γ hγ x hx]
          have hclosSub' : SubInstance (jacClosure D (cspEps D.factors θ ε)) I' := by
            refine ⟨hsubI.1.symm, fun γ hγ x hx ↦ ?_⟩
            have hxI : x ∈ I.rel γ := hclosSub.2 γ hγ hx
            by_cases hγβ : γ = β₀
            · subst hγβ
              simp only [I', ↓reduceDIte, Set.mem_sdiff, Set.mem_singleton_iff]
              refine ⟨hxI, fun hxeq ↦ ?_⟩
              subst hxeq
              have hacC := (isJArcConsistent_iff_restrictSub.mp
                (jacClosure_isJArcConsistent D (cspEps D.factors θ ε))).2
              obtain ⟨xα, hxα, hres⟩ := (hacC (α₀, γ) he x).mpr hx
              exact hno_sup xα (hclosSub.2 α₀ he1 hxα) hres
            · simpa [I', hγβ] using hxI
          have hsubI' : SubInstance I' (cspEps D.factors θ ε) := by
            refine ⟨hsubI.1, fun γ hγ x hx ↦ hsubI.2 γ hγ ?_⟩
            by_cases hγβ : γ = β₀
            · subst hγβ
              exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ x ≠ xβ).1
            · simpa [I', hγβ] using hx
          have hcard_lt : totalCard I' < totalCard I := by
            apply Finset.sum_lt_sum
            · intro γ _
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases hγβ : γ = β₀
              · subst hγβ
                exact (by simpa [I'] using hx : x ∈ I.rel γ ∧ x ≠ xβ).1
              · simpa [I', hγβ] using hx
            · refine ⟨β₀, he2, Finset.card_lt_card ⟨?_, ?_⟩⟩
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, I', ↓reduceDIte,
                  Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
                exact hx.1
              · intro hsubF
                have hmemF' := hsubF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemβ⟩)
                simp [I'] at hmemF'
          exact ih (totalCard I') (hcard ▸ hcard_lt) I' lam' η rfl hsubI' hclosSub' hη hmin' hOut'
  refine hmain (totalCard (cspEps D.factors θ ε)) (cspEps D.factors θ ε) 0 ε rfl
    ⟨rfl, fun _ _ _ h ↦ h⟩ (jacClosure_subInstance rfl) hε ?_ ?_
  · intro α _
    simp [reparam_zero]
  · intro α _ x hx
    rw [reparam_zero]
    have hnot : ¬ θ α x ≤ factorMin θ α + ε := hx
    linarith

end ArcConsistencyClosure

end Papers.arxiv_2605_13392

end
