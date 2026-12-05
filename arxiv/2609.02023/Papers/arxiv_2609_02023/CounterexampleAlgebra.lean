module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing He, Panyue Zhou, "A negative answer to
   a question on tilting objects and two-term complexes", arXiv:2609.02023,
   https://arxiv.org/abs/2609.02023v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SiltingMutation.MinimalApproximation
public import PaperLib.RingTheory.DerivedMorita.AdditiveEnvelope
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# The Bound Quiver Counterexample Algebra $\Lambda$, Its Projectives, and Simple Module $S_1$

This module formalizes the bound quiver $k$-algebra
$\Lambda = k(1 \xrightarrow{\alpha} 2 \xrightarrow{\beta} 3 \xrightarrow{\gamma} 4) /
(\alpha\beta\gamma)$ over a field $k$, its indecomposable projective right $\Lambda$-modules
$P_1, P_2, P_3, P_4$, their Hom spaces, and the minimal projective resolution and projective
dimension of the simple right $\Lambda$-module $S_1$.

## Main declarations

* `Papers.arxiv_2609_02023.PathAlgLR`, `Papers.arxiv_2609_02023.relIdeal`,
  `Papers.arxiv_2609_02023.CounterexampleAlg`, `Papers.arxiv_2609_02023.idem`,
  `Papers.arxiv_2609_02023.alpha`, `Papers.arxiv_2609_02023.beta`,
  `Papers.arxiv_2609_02023.gamma`, `Papers.arxiv_2609_02023.counterexampleAlgBasis`,
  `Papers.arxiv_2609_02023.finrank_counterexampleAlg`: algebra $\Lambda$, 9-element $k$-basis,
  $\dim_k \Lambda = 9$, and $\alpha\beta \neq 0$, $\beta\gamma \neq 0$, $\alpha\beta\gamma = 0$.
* `Papers.arxiv_2609_02023.ProjCat`, `Papers.arxiv_2609_02023.projSubmodule`,
  `Papers.arxiv_2609_02023.projMod`, `Papers.arxiv_2609_02023.P1`,
  `Papers.arxiv_2609_02023.P2`, `Papers.arxiv_2609_02023.P3`,
  `Papers.arxiv_2609_02023.P4`, `Papers.arxiv_2609_02023.regularIsoBiprod`,
  `Papers.arxiv_2609_02023.cornerSubspace`, `Papers.arxiv_2609_02023.projHomOfCorner`,
  `Papers.arxiv_2609_02023.projHomEquivCorner`: projectives $P_i = e_i\Lambda$, regular
  biproduct decomposition, corner equivalence, path morphisms, Hom spaces, and indecomposability.
* `Papers.arxiv_2609_02023.simpleOne`, `Papers.arxiv_2609_02023.piSimpleOne`,
  `Papers.arxiv_2609_02023.range_betaGammaHom_eq_ker_alphaHom`,
  `Papers.arxiv_2609_02023.exact_betaGammaHom_alphaHom`,
  `Papers.arxiv_2609_02023.exact_alphaHom_piSimpleOne`,
  `Papers.arxiv_2609_02023.projectiveDimension_simpleOne`,
  `Papers.arxiv_2609_02023.projectiveDimension_simpleOne_biprod_P3_P3`: simple module $S_1$,
  minimal projective resolution, and $\mathrm{pd}\, S_1 = \mathrm{pd}(S_1 \oplus P_3^{\oplus 2}) =
  2$.

## Source correspondence

* Section 3.1 (`tilting-silting.tex`, lines 269–311): `\label{eq:path-relations}`
  (`counterexampleAlgBasis`, `finrank_counterexampleAlg`, `alpha_mul_beta_ne_zero`,
  `beta_mul_gamma_ne_zero`, `alpha_mul_beta_mul_gamma_eq_zero`), corner isomorphism
  (`projHomEquivCorner`, `projHomOfCorner_comp`, `regularIsoBiprod`), and
  `\label{eq:homspaces-projectives}` (`homP2P1LinearEquiv`..`endProjModLinearEquiv`,
  `hom_P4_P1_eq_zero`, `hom_projMod_eq_zero_of_lt`, `indecomposable_projMod`).
* Section 5 (`tilting-silting.tex`, lines 709–725): `simpleOne`, `piSimpleOne`,
  `range_betaGammaHom_eq_ker_alphaHom`, `exact_betaGammaHom_alphaHom`, `exact_alphaHom_piSimpleOne`,
  `projectiveDimension_simpleOne`, `projectiveDimension_simpleOne_biprod_P3_P3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02023

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped ModuleCat

universe u

/-! ### 1. The 4-Vertex Linear Quiver and Left-to-Right Path Algebra -/

/-- Vertex $i + 1$ ($i \in \mathrm{Fin}\, 4$) of `TauCeti.LineQuiver 4`. -/
def lineVertex (i : Fin 4) : TauCeti.LineQuiver 4 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertex (SimpleGraph.pathGraph 4)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) i

private lemma lineVertex_injective : Function.Injective lineVertex := fun i j h ↦ by
  let vEq := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 4)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  refine vEq.injective ?_
  rw [TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_apply,
    TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_apply]; exact h

/-- Successor arrow $i \to j$ in `TauCeti.LineQuiver 4` when `i.val + 1 = j.val`. -/
def lineArrow (i j : Fin 4) (h : i.val + 1 = j.val) : lineVertex i ⟶ lineVertex j :=
  TauCeti.DoubledQuiver.OrientedQuiver.arrow (SimpleGraph.pathGraph 4)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) (SimpleGraph.pathGraph_adj.mpr (Or.inl h))
    ((TauCeti.DoubledQuiver.Orientation.mem_ofLinearOrder_iff _ _).mpr
      (by change i.val < j.val; omega))

/-- Enumeration of all 10 directed paths in `TauCeti.LineQuiver 4`. -/
def lineTotalPath : Fin 10 → TauCeti.Quiver.TotalPath (TauCeti.LineQuiver 4)
  | 0 => ⟨lineVertex 0, lineVertex 0, .nil⟩ | 1 => ⟨lineVertex 1, lineVertex 1, .nil⟩
  | 2 => ⟨lineVertex 2, lineVertex 2, .nil⟩ | 3 => ⟨lineVertex 3, lineVertex 3, .nil⟩
  | 4 => ⟨lineVertex 0, lineVertex 1, (lineArrow 0 1 rfl).toPath⟩
  | 5 => ⟨lineVertex 1, lineVertex 2, (lineArrow 1 2 rfl).toPath⟩
  | 6 => ⟨lineVertex 2, lineVertex 3, (lineArrow 2 3 rfl).toPath⟩
  | 7 => ⟨lineVertex 0, lineVertex 2, (lineArrow 0 1 rfl).toPath.comp (lineArrow 1 2 rfl).toPath⟩
  | 8 => ⟨lineVertex 1, lineVertex 3, (lineArrow 1 2 rfl).toPath.comp (lineArrow 2 3 rfl).toPath⟩
  | 9 => ⟨lineVertex 0, lineVertex 3,
      ((lineArrow 0 1 rfl).toPath.comp (lineArrow 1 2 rfl).toPath).comp (lineArrow 2 3 rfl).toPath⟩

/-- Index map sending an ordered pair `(s, t)` in `Fin 4` to its path index in `Fin 10`. -/
def linePairIndex (s t : Fin 4) : Fin 10 :=
  match s.val, t.val with
  | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2 | 3, 3 => 3 | 0, 1 => 4
  | 1, 2 => 5 | 2, 3 => 6 | 0, 2 => 7 | 1, 3 => 8 | _, _ => 9

/-- Equivalence between `Fin 10` and all total paths of `TauCeti.LineQuiver 4`. -/
def lineTotalPathEquiv : Fin 10 ≃ TauCeti.Quiver.TotalPath (TauCeti.LineQuiver 4) where
  toFun := lineTotalPath
  invFun p :=
    let vEq := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 4)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
    linePairIndex (vEq.symm p.1) (vEq.symm p.2.1)
  left_inv m := by fin_cases m <;> simp [lineTotalPath, lineVertex, linePairIndex]
  right_inv p := by
    rcases p with ⟨x, y, q⟩
    let vEq := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 4)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
    have hle := TauCeti.DoubledQuiver.OrientedQuiver.le_of_path_ofLinearOrder _ q
    obtain ⟨s, hs⟩ := vEq.surjective x; obtain ⟨t, ht⟩ := vEq.surjective y
    rw [TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_apply] at hs ht; subst hs ht
    rw [TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex,
      TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex] at hle
    have hv (i : Fin 4) : vEq.symm (lineVertex i) = i :=
      TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex _ _ i
    change lineTotalPath (linePairIndex (vEq.symm (lineVertex s)) (vEq.symm (lineVertex t))) =
      ⟨lineVertex s, lineVertex t, q⟩
    rw [hv s, hv t]
    fin_cases s <;> fin_cases t <;>
      first | exact absurd hle (by decide)
            | exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))

section AlgebraSetup
variable (k : Type u) [Field k]

/-- Left-to-right path algebra of the 4-vertex linear quiver `1 → 2 → 3 → 4`. -/
abbrev PathAlgLR := (TauCeti.pathAlgebra k (TauCeti.LineQuiver 4))ᵐᵒᵖ

/-- Basis path element in `PathAlgLR k` corresponding to an indexed quiver path. -/
noncomputable def ofPathLR (x : TauCeti.Quiver.TotalPath (TauCeti.LineQuiver 4)) : PathAlgLR k :=
  MulOpposite.op (TauCeti.PathAlgebra.ofPath x)

private lemma ofPathLR_mul_of_comp {a b c : TauCeti.LineQuiver 4}
    (q : Quiver.Path c a) (p : Quiver.Path a b) :
    ofPathLR k ⟨c, a, q⟩ * ofPathLR k ⟨a, b, p⟩ = ofPathLR k ⟨c, b, q.comp p⟩ := by
  change MulOpposite.op (TauCeti.PathAlgebra.ofPath ⟨a, b, p⟩ *
    TauCeti.PathAlgebra.ofPath ⟨c, a, q⟩) = _
  rw [TauCeti.PathAlgebra.ofPath_mul_ofPath_of_comp]; rfl
private lemma ofPathLR_mul_of_ne
    {x y : TauCeti.Quiver.TotalPath (TauCeti.LineQuiver 4)} (h : x.2.1 ≠ y.1) :
    ofPathLR k x * ofPathLR k y = 0 := by
  change MulOpposite.op (TauCeti.PathAlgebra.ofPath y * TauCeti.PathAlgebra.ofPath x) = 0
  rw [TauCeti.PathAlgebra.ofPath_mul_ofPath_of_not_composable h, MulOpposite.op_zero]
/-- Vertex idempotent $e_{i+1}$ in `PathAlgLR k`. -/
noncomputable def idemRaw (i : Fin 4) : PathAlgLR k :=
  MulOpposite.op (TauCeti.PathAlgebra.vertexIdempotent k (lineVertex i))
/-- Arrow $\alpha : 1 \to 2$ in `PathAlgLR k`. -/
noncomputable def alphaRaw : PathAlgLR k := ofPathLR k (lineTotalPath 4)
/-- Arrow $\beta : 2 \to 3$ in `PathAlgLR k`. -/
noncomputable def betaRaw : PathAlgLR k := ofPathLR k (lineTotalPath 5)
/-- Arrow $\gamma : 3 \to 4$ in `PathAlgLR k`. -/
noncomputable def gammaRaw : PathAlgLR k := ofPathLR k (lineTotalPath 6)
private lemma alphaRaw_mul_betaRaw : alphaRaw k * betaRaw k = ofPathLR k (lineTotalPath 7) :=
  ofPathLR_mul_of_comp k (lineArrow 0 1 rfl).toPath (lineArrow 1 2 rfl).toPath
private lemma betaRaw_mul_gammaRaw : betaRaw k * gammaRaw k = ofPathLR k (lineTotalPath 8) :=
  ofPathLR_mul_of_comp k (lineArrow 1 2 rfl).toPath (lineArrow 2 3 rfl).toPath
private lemma alphaRaw_mul_betaRaw_mul_gammaRaw :
    alphaRaw k * betaRaw k * gammaRaw k = ofPathLR k (lineTotalPath 9) := by
  rw [alphaRaw_mul_betaRaw]; exact ofPathLR_mul_of_comp k _ (lineArrow 2 3 rfl).toPath
/-- The two-sided relation ideal $(\alpha\beta\gamma)$ in `PathAlgLR k`. -/
noncomputable def relIdeal : Ideal (PathAlgLR k) :=
  (TwoSidedIdeal.span {alphaRaw k * betaRaw k * gammaRaw k}).asIdeal
/-- Unfolding lemma for `relIdeal`. -/
lemma relIdeal_def :
    relIdeal k = (TwoSidedIdeal.span {alphaRaw k * betaRaw k * gammaRaw k}).asIdeal := rfl
/-- `relIdeal k` is a two-sided ideal of `PathAlgLR k`. -/
instance instIsTwoSidedRelIdeal : (relIdeal k).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.span {alphaRaw k * betaRaw k * gammaRaw k}).asIdeal.IsTwoSided
/-- Bound quiver $k$-algebra $\Lambda = k(1 \to 2 \to 3 \to 4) / (\alpha\beta\gamma)$. -/
abbrev CounterexampleAlg := PathAlgLR k ⧸ relIdeal k

/-! ### 2. Generators, Endpoint Identities, and Explicit 9-Element $k$-Basis of $\Lambda$ -/

/-- Canonical $k$-algebra quotient map `PathAlgLR k →ₐ[k] CounterexampleAlg k`. -/
noncomputable def mkCounterexampleAlg : PathAlgLR k →ₐ[k] CounterexampleAlg k :=
  Ideal.Quotient.mkₐ k (relIdeal k)
/-- Vertex idempotent $e_{i+1} \in \Lambda$ for $i \in \{0, 1, 2, 3\}$. -/
noncomputable def idem (i : Fin 4) : CounterexampleAlg k := mkCounterexampleAlg k (idemRaw k i)
/-- Unfolding lemma for `idem`. -/
lemma idem_def (i : Fin 4) : idem k i = mkCounterexampleAlg k (idemRaw k i) := rfl
/-- Residue class $\alpha \in \Lambda$ of the arrow $1 \to 2$. -/
noncomputable def alpha : CounterexampleAlg k := mkCounterexampleAlg k (alphaRaw k)
/-- Unfolding lemma for `alpha`. -/
lemma alpha_def : alpha k = mkCounterexampleAlg k (alphaRaw k) := rfl
/-- Residue class $\beta \in \Lambda$ of the arrow $2 \to 3$. -/
noncomputable def beta : CounterexampleAlg k := mkCounterexampleAlg k (betaRaw k)
/-- Unfolding lemma for `beta`. -/
lemma beta_def : beta k = mkCounterexampleAlg k (betaRaw k) := rfl
/-- Residue class $\gamma \in \Lambda$ of the arrow $3 \to 4$. -/
noncomputable def gamma : CounterexampleAlg k := mkCounterexampleAlg k (gammaRaw k)
/-- Unfolding lemma for `gamma`. -/
lemma gamma_def : gamma k = mkCounterexampleAlg k (gammaRaw k) := rfl
/-- Each vertex idempotent $e_{i+1} \in \Lambda$ is idempotent. -/
@[simp, grind =] theorem idem_mul_self (i : Fin 4) : idem k i * idem k i = idem k i := by
  rw [idem_def, ← map_mul, idemRaw, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_self]
/-- Bundled `IsIdempotentElem` witness for `idem k i`. -/
theorem isIdempotentElem_idem (i : Fin 4) : IsIdempotentElem (idem k i) := idem_mul_self k i

end AlgebraSetup

section EndpointIdentities
variable {k : Type u} [Field k]

/-- Distinct vertex idempotents in $\Lambda$ are orthogonal. -/
@[simp, grind =] theorem idem_mul_idem_of_ne {i j : Fin 4} (h : i ≠ j) :
    idem k i * idem k j = 0 := by
  rw [idem_def, idem_def, ← map_mul, idemRaw, idemRaw, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne
      (fun hv ↦ h.symm (lineVertex_injective hv)), MulOpposite.op_zero, map_zero]
private lemma idem_mul_ne_aux {i s t : Fin 4} (p : Quiver.Path (lineVertex s) (lineVertex t))
    (hi : i ≠ s) : mkCounterexampleAlg k (idemRaw k i) *
      mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) = 0 := by
  rw [← map_mul, idemRaw, ofPathLR, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent_of_ne _ (fun hv ↦ hi (lineVertex_injective hv)),
    MulOpposite.op_zero, map_zero]
private lemma mul_idem_ne_aux {s t i : Fin 4} (p : Quiver.Path (lineVertex s) (lineVertex t))
    (hi : i ≠ t) : mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) *
      mkCounterexampleAlg k (idemRaw k i) = 0 := by
  rw [← map_mul, ofPathLR, idemRaw, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath_of_ne _ (fun hv ↦ hi (lineVertex_injective hv)),
    MulOpposite.op_zero, map_zero]
@[simp, grind =] theorem idem_mul_alpha_of_ne {i : Fin 4} (hi : i ≠ 0) : idem k i * alpha k = 0 :=
  idem_mul_ne_aux _ hi
@[simp, grind =] theorem alpha_mul_idem_of_ne {i : Fin 4} (hi : i ≠ 1) : alpha k * idem k i = 0 :=
  mul_idem_ne_aux _ hi
@[simp, grind =] theorem idem_mul_beta_of_ne {i : Fin 4} (hi : i ≠ 1) : idem k i * beta k = 0 :=
  idem_mul_ne_aux _ hi
@[simp, grind =] theorem beta_mul_idem_of_ne {i : Fin 4} (hi : i ≠ 2) : beta k * idem k i = 0 :=
  mul_idem_ne_aux _ hi
@[simp, grind =] theorem idem_mul_gamma_of_ne {i : Fin 4} (hi : i ≠ 2) : idem k i * gamma k = 0 :=
  idem_mul_ne_aux _ hi
@[simp, grind =] theorem gamma_mul_idem_of_ne {i : Fin 4} (hi : i ≠ 3) : gamma k * idem k i = 0 :=
  mul_idem_ne_aux _ hi
end EndpointIdentities
section BasisAndRelations
variable (k : Type u) [Field k]

/-- The four vertex idempotents $e_1, e_2, e_3, e_4$ sum to $1$ in $\Lambda$. -/
theorem sum_idem : ∑ i : Fin 4, idem k i = 1 := by
  let vEq := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 4)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  have hsum : ∑ i : Fin 4, idemRaw k i = 1 := by
    have h1 := congrArg MulOpposite.op
      (TauCeti.PathAlgebra.one_def (k := k) (Q := TauCeti.LineQuiver 4))
    rw [MulOpposite.op_one, Finset.op_sum] at h1
    refine (Fintype.sum_equiv vEq _ _ (fun i ↦ ?_)).trans h1.symm
    rw [TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_apply]; rfl
  rw [show (∑ i : Fin 4, idem k i) = mkCounterexampleAlg k (∑ i : Fin 4, idemRaw k i) from
    (map_sum (mkCounterexampleAlg k) _ _).symm, hsum, map_one]

/-- The vertex idempotents `idem k` form a complete orthogonal family in $\Lambda$. -/
theorem completeOrthogonalIdempotents_idem : CompleteOrthogonalIdempotents (idem k) :=
  ⟨⟨idem_mul_self k, fun _ _ h ↦ idem_mul_idem_of_ne h⟩, sum_idem k⟩
private lemma idem_mul_self_aux {s t : Fin 4} (p : Quiver.Path (lineVertex s) (lineVertex t)) :
    mkCounterexampleAlg k (idemRaw k s) *
      mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) =
      mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) := by
  rw [← map_mul, idemRaw, ofPathLR, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent]
private lemma mul_idem_self_aux {s t : Fin 4} (p : Quiver.Path (lineVertex s) (lineVertex t)) :
    mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) *
      mkCounterexampleAlg k (idemRaw k t) =
      mkCounterexampleAlg k (ofPathLR k ⟨lineVertex s, lineVertex t, p⟩) := by
  rw [← map_mul, ofPathLR, idemRaw, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath]
@[simp, grind =] theorem idem_zero_mul_alpha : idem k 0 * alpha k = alpha k := idem_mul_self_aux k _
@[simp, grind =] theorem alpha_mul_idem_one : alpha k * idem k 1 = alpha k := mul_idem_self_aux k _
@[simp, grind =] theorem idem_one_mul_beta : idem k 1 * beta k = beta k := idem_mul_self_aux k _
@[simp, grind =] theorem beta_mul_idem_two : beta k * idem k 2 = beta k := mul_idem_self_aux k _
@[simp, grind =] theorem idem_two_mul_gamma : idem k 2 * gamma k = gamma k := idem_mul_self_aux k _
@[simp, grind =] theorem gamma_mul_idem_three : gamma k * idem k 3 = gamma k :=
  mul_idem_self_aux k _

@[simp, grind =] theorem alpha_mul_alpha : alpha k * alpha k = 0 := by
  nth_rw 1 [← alpha_mul_idem_one k]; rw [mul_assoc, idem_mul_alpha_of_ne (by decide), mul_zero]
@[simp, grind =] theorem alpha_mul_gamma : alpha k * gamma k = 0 := by
  rw [← alpha_mul_idem_one k, mul_assoc, idem_mul_gamma_of_ne (by decide), mul_zero]
@[simp, grind =] theorem beta_mul_alpha : beta k * alpha k = 0 := by
  rw [← beta_mul_idem_two k, mul_assoc, idem_mul_alpha_of_ne (by decide), mul_zero]
@[simp, grind =] theorem beta_mul_beta : beta k * beta k = 0 := by
  nth_rw 1 [← beta_mul_idem_two k]; rw [mul_assoc, idem_mul_beta_of_ne (by decide), mul_zero]
@[simp, grind =] theorem gamma_mul_alpha : gamma k * alpha k = 0 := by
  rw [← gamma_mul_idem_three k, mul_assoc, idem_mul_alpha_of_ne (by decide), mul_zero]
@[simp, grind =] theorem gamma_mul_beta : gamma k * beta k = 0 := by
  rw [← gamma_mul_idem_three k, mul_assoc, idem_mul_beta_of_ne (by decide), mul_zero]
@[simp, grind =] theorem gamma_mul_gamma : gamma k * gamma k = 0 := by
  nth_rw 1 [← gamma_mul_idem_three k]; rw [mul_assoc, idem_mul_gamma_of_ne (by decide), mul_zero]

/-- Defining path relation $\alpha\beta\gamma = 0$ in $\Lambda$. -/
@[simp, grind =] theorem alpha_mul_beta_mul_gamma_eq_zero : alpha k * beta k * gamma k = 0 := by
  rw [alpha_def, beta_def, gamma_def, ← map_mul, ← map_mul, mkCounterexampleAlg,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, relIdeal_def,
    TwoSidedIdeal.mem_asIdeal]; exact TwoSidedIdeal.subset_span rfl
@[simp, grind =] theorem alpha_mul_beta_mul_gamma_assoc_eq_zero :
    alpha k * (beta k * gamma k) = 0 := by rw [← mul_assoc, alpha_mul_beta_mul_gamma_eq_zero]
/-- 10-element path $k$-basis of `PathAlgLR k`. -/
noncomputable def pathAlgLRBasis : Module.Basis (Fin 10) k (PathAlgLR k) :=
  ((TauCeti.pathAlgebraBasis k (TauCeti.LineQuiver 4)).map (MulOpposite.opLinearEquiv k)).reindex
    lineTotalPathEquiv.symm
private lemma pathAlgLRBasis_apply (m : Fin 10) :
    pathAlgLRBasis k m = ofPathLR k (lineTotalPath m) := by
  simp [pathAlgLRBasis, ofPathLR, lineTotalPathEquiv]
private lemma basis_mul_relElem_mem : ∀ m : Fin 10,
    ofPathLR k (lineTotalPath m) * ofPathLR k (lineTotalPath 9) ∈
      Submodule.span k {ofPathLR k (lineTotalPath 9)}
  | 0 => by
    simp only [lineTotalPath]; rw [ofPathLR_mul_of_comp, Quiver.Path.nil_comp]
    exact Submodule.subset_span rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => by
    simp only [lineTotalPath]
    rw [ofPathLR_mul_of_ne k (fun hv ↦ absurd (lineVertex_injective hv) (by decide))]
    exact Submodule.zero_mem _
private lemma relElem_mul_basis_mem : ∀ m : Fin 10,
    ofPathLR k (lineTotalPath 9) * ofPathLR k (lineTotalPath m) ∈
      Submodule.span k {ofPathLR k (lineTotalPath 9)}
  | 3 => by
    simp only [lineTotalPath]; rw [ofPathLR_mul_of_comp, Quiver.Path.comp_nil]
    exact Submodule.subset_span rfl
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 => by
    simp only [lineTotalPath]
    rw [ofPathLR_mul_of_ne k (fun hv ↦ absurd (lineVertex_injective hv) (by decide))]
    exact Submodule.zero_mem _
private lemma relIdeal_restrictScalars_eq_span :
    (relIdeal k).restrictScalars k = Submodule.span k {alphaRaw k * betaRaw k * gammaRaw k} := by
  let r0 := alphaRaw k * betaRaw k * gammaRaw k
  have hr0 : r0 = ofPathLR k (lineTotalPath 9) := alphaRaw_mul_betaRaw_mul_gammaRaw k
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · rw [Submodule.restrictScalars_mem, relIdeal_def, TwoSidedIdeal.mem_asIdeal] at hz
    have hsub : (TwoSidedIdeal.span {r0} : Set (PathAlgLR k)) ⊆
        (Submodule.span k {r0}).toAddSubgroup :=
      TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff.mpr fun a _ hx b ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl; rw [hr0]
        have ha : a * ofPathLR k (lineTotalPath 9) ∈
            Submodule.span k {ofPathLR k (lineTotalPath 9)} := by
          rw [← (pathAlgLRBasis k).sum_repr a, Finset.sum_mul]
          exact Submodule.sum_mem _ fun m _ ↦ by
            rw [smul_mul_assoc, pathAlgLRBasis_apply]
            exact Submodule.smul_mem _ _ (basis_mul_relElem_mem k m)
        have hb : ofPathLR k (lineTotalPath 9) * b ∈
            Submodule.span k {ofPathLR k (lineTotalPath 9)} := by
          rw [← (pathAlgLRBasis k).sum_repr b, Finset.mul_sum]
          exact Submodule.sum_mem _ fun m _ ↦ by
            rw [mul_smul_comm, pathAlgLRBasis_apply]
            exact Submodule.smul_mem _ _ (relElem_mul_basis_mem k m)
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, hc⟩
        rw [← hc, smul_mul_assoc]; exact Submodule.smul_mem _ c hb
    exact hsub hz
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.restrictScalars_mem, relIdeal_def,
      TwoSidedIdeal.mem_asIdeal]; exact TwoSidedIdeal.subset_span rfl

/-- The 9 standard basis elements of `CounterexampleAlg k`. -/
noncomputable def counterexampleBasisElem : Fin 9 → CounterexampleAlg k
  | 0 => idem k 0 | 1 => idem k 1 | 2 => idem k 2 | 3 => idem k 3 | 4 => alpha k
  | 5 => beta k | 6 => gamma k | 7 => alpha k * beta k | 8 => beta k * gamma k
private lemma mk_pathAlgLRBasis_castSucc (i : Fin 9) :
    mkCounterexampleAlg k (pathAlgLRBasis k i.castSucc) = counterexampleBasisElem k i := by
  have hid (j : Fin 4) (m : Fin 10) (hm : lineTotalPath m = ⟨lineVertex j, lineVertex j, .nil⟩) :
      mkCounterexampleAlg k (pathAlgLRBasis k m) = idem k j := by
    rw [pathAlgLRBasis_apply, ofPathLR, hm, idem_def, idemRaw,
      TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
  fin_cases i <;>
    first
    | exact hid _ _ rfl
    | (dsimp [counterexampleBasisElem]; rw [pathAlgLRBasis_apply]; rfl)
    | (dsimp [counterexampleBasisElem]; rw [pathAlgLRBasis_apply, ← alphaRaw_mul_betaRaw, map_mul]
       rfl)
    | (dsimp [counterexampleBasisElem]; rw [pathAlgLRBasis_apply, ← betaRaw_mul_gammaRaw, map_mul]
       rfl)
/-- Linear map reading the first 9 path coordinates of an element of `PathAlgLR k`. -/
noncomputable def rawTruncCoord : PathAlgLR k →ₗ[k] (Fin 9 →₀ k) :=
  (Finsupp.linearEquivFunOnFinite k k (Fin 9)).symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin 9 ↦ (pathAlgLRBasis k).coord i.castSucc)
private lemma relIdeal_le_ker_rawTruncCoord :
    (relIdeal k).restrictScalars k ≤ LinearMap.ker (rawTruncCoord k) := by
  rw [relIdeal_restrictScalars_eq_span, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    alphaRaw_mul_betaRaw_mul_gammaRaw, ← pathAlgLRBasis_apply]
  ext i; change (pathAlgLRBasis k).repr (pathAlgLRBasis k 9) i.castSucc = 0
  have hne : (9 : Fin 10) ≠ i.castSucc := fun h ↦ by
    have hi := i.isLt; have hv : 9 = i.val := congrArg Fin.val h; omega
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
/-- Quotient coordinate map `CounterexampleAlg k →ₗ[k] (Fin 9 →₀ k)`. -/
noncomputable def counterexampleCoordMap : CounterexampleAlg k →ₗ[k] (Fin 9 →₀ k) :=
  (((relIdeal k).restrictScalars k).liftQ (rawTruncCoord k)
    (by exact relIdeal_le_ker_rawTruncCoord k)).comp
    (Submodule.Quotient.restrictScalarsEquiv k (relIdeal k)).symm.toLinearMap
private lemma counterexampleRepr_left_inv (q : CounterexampleAlg k) :
    Finsupp.linearCombination k (counterexampleBasisElem k) (counterexampleCoordMap k q) = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [counterexampleCoordMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  change Finsupp.linearCombination k (counterexampleBasisElem k) (rawTruncCoord k x) =
    mkCounterexampleAlg k x
  rw [rawTruncCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply,
    Finset.sum_congr rfl fun i _ ↦ by rw [← mk_pathAlgLRBasis_castSucc]]
  simp only [LinearMap.pi_apply, Module.Basis.coord_apply, ← map_smul, ← map_sum]
  have hx := (pathAlgLRBasis k).sum_repr x; rw [Fin.sum_univ_castSucc] at hx
  have h9 : mkCounterexampleAlg k (pathAlgLRBasis k (Fin.last 9)) = 0 := by
    rw [pathAlgLRBasis_apply, show Fin.last 9 = (9 : Fin 10) from rfl,
      ← alphaRaw_mul_betaRaw_mul_gammaRaw, map_mul, map_mul]
    exact alpha_mul_beta_mul_gamma_eq_zero k
  rw [← add_zero (mkCounterexampleAlg k _), ← smul_zero ((pathAlgLRBasis k).repr x (Fin.last 9)),
    ← h9, ← map_smul, ← map_add, hx]

private lemma counterexampleRepr_right_inv (v : Fin 9 →₀ k) :
    counterexampleCoordMap k (Finsupp.linearCombination k (counterexampleBasisElem k) v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i c =>
    rw [Finsupp.linearCombination_single, map_smul, ← mk_pathAlgLRBasis_castSucc]
    have h1 : counterexampleCoordMap k (mkCounterexampleAlg k (pathAlgLRBasis k i.castSucc)) =
        Finsupp.single i 1 := by
      change counterexampleCoordMap k (Submodule.Quotient.mk (pathAlgLRBasis k i.castSucc)) = _
      rw [counterexampleCoordMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
      ext j; change (pathAlgLRBasis k).repr (pathAlgLRBasis k i.castSucc) j.castSucc =
        Finsupp.single i 1 j; simp [Fin.castSucc_inj, Finsupp.single_apply]
    rw [h1, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Coordinate $k$-linear equivalence `CounterexampleAlg k ≃ₗ[k] (Fin 9 →₀ k)`. -/
noncomputable def counterexampleReprEquiv : CounterexampleAlg k ≃ₗ[k] (Fin 9 →₀ k) where
  toLinearMap := counterexampleCoordMap k
  invFun := Finsupp.linearCombination k (counterexampleBasisElem k)
  left_inv q := by exact counterexampleRepr_left_inv k q
  right_inv v := by exact counterexampleRepr_right_inv k v
/-- Explicit 9-element $k$-basis $[e_1, e_2, e_3, e_4, \alpha, \beta, \gamma, \alpha\beta,
\beta\gamma]$ of $\Lambda$ (`CounterexampleAlg k`). -/
noncomputable def counterexampleAlgBasis : Module.Basis (Fin 9) k (CounterexampleAlg k) :=
  Module.Basis.ofRepr (counterexampleReprEquiv k)
/-- Unfolding lemma for `counterexampleAlgBasis`. -/
theorem counterexampleAlgBasis_def :
    counterexampleAlgBasis k = Module.Basis.ofRepr (counterexampleReprEquiv k) := rfl
private lemma b_eq (i : Fin 9) : counterexampleAlgBasis k i = counterexampleBasisElem k i := by
  rw [counterexampleAlgBasis_def, Module.Basis.coe_ofRepr]
  change Finsupp.linearCombination k (counterexampleBasisElem k) (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
@[simp, grind =] theorem counterexampleAlgBasis_zero : counterexampleAlgBasis k 0 = idem k 0 :=
  b_eq k 0
@[simp, grind =] theorem counterexampleAlgBasis_one : counterexampleAlgBasis k 1 = idem k 1 :=
  b_eq k 1
@[simp, grind =] theorem counterexampleAlgBasis_two : counterexampleAlgBasis k 2 = idem k 2 :=
  b_eq k 2
@[simp, grind =] theorem counterexampleAlgBasis_three : counterexampleAlgBasis k 3 = idem k 3 :=
  b_eq k 3
@[simp, grind =] theorem counterexampleAlgBasis_four : counterexampleAlgBasis k 4 = alpha k :=
  b_eq k 4
@[simp, grind =] theorem counterexampleAlgBasis_five : counterexampleAlgBasis k 5 = beta k :=
  b_eq k 5
@[simp, grind =] theorem counterexampleAlgBasis_six : counterexampleAlgBasis k 6 = gamma k :=
  b_eq k 6
@[simp, grind =] theorem counterexampleAlgBasis_seven :
    counterexampleAlgBasis k 7 = alpha k * beta k := b_eq k 7
@[simp, grind =] theorem counterexampleAlgBasis_eight :
    counterexampleAlgBasis k 8 = beta k * gamma k := b_eq k 8

@[simp] private lemma repr_idem_zero : (counterexampleAlgBasis k).repr (idem k 0) = .single 0 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 0
@[simp] private lemma repr_idem_one : (counterexampleAlgBasis k).repr (idem k 1) = .single 1 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 1
@[simp] private lemma repr_idem_two : (counterexampleAlgBasis k).repr (idem k 2) = .single 2 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 2
@[simp] private lemma repr_idem_three : (counterexampleAlgBasis k).repr (idem k 3) = .single 3 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 3
@[simp] private lemma repr_alpha : (counterexampleAlgBasis k).repr (alpha k) = .single 4 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 4
@[simp] private lemma repr_beta : (counterexampleAlgBasis k).repr (beta k) = .single 5 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 5
@[simp] private lemma repr_gamma : (counterexampleAlgBasis k).repr (gamma k) = .single 6 1 :=
  by simpa using (counterexampleAlgBasis k).repr_self 6
@[simp] private lemma repr_alpha_mul_beta :
    (counterexampleAlgBasis k).repr (alpha k * beta k) = .single 7 1 := by
  simpa using (counterexampleAlgBasis k).repr_self 7
@[simp] private lemma repr_beta_mul_gamma :
    (counterexampleAlgBasis k).repr (beta k * gamma k) = .single 8 1 := by
  simpa using (counterexampleAlgBasis k).repr_self 8

/-- `CounterexampleAlg k` is finite-dimensional over $k$. -/
instance instFiniteDimensionalCounterexampleAlg : FiniteDimensional k (CounterexampleAlg k) :=
  Module.Finite.of_basis (counterexampleAlgBasis k)
/-- The $k$-dimension of $\Lambda$ (`CounterexampleAlg k`) is $9$. -/
theorem finrank_counterexampleAlg : Module.finrank k (CounterexampleAlg k) = 9 := by
  rw [Module.finrank_eq_card_basis (counterexampleAlgBasis k), Fintype.card_fin]
/-- Every vertex idempotent $e_{i+1} \in \Lambda$ is nonzero. -/
theorem idem_ne_zero (i : Fin 4) : idem k i ≠ 0 := by
  have h := (counterexampleAlgBasis k).ne_zero ⟨i.val, by omega⟩
  fin_cases i <;> simpa using h
/-- `CounterexampleAlg k` is a nontrivial ring. -/
instance instNontrivialCounterexampleAlg : Nontrivial (CounterexampleAlg k) :=
  ⟨⟨idem k 0, 0, idem_ne_zero k 0⟩⟩
/-- The arrow $\alpha \in \Lambda$ is nonzero. -/
theorem alpha_ne_zero : alpha k ≠ 0 := by simpa using (counterexampleAlgBasis k).ne_zero 4
/-- The arrow $\beta \in \Lambda$ is nonzero. -/
theorem beta_ne_zero : beta k ≠ 0 := by simpa using (counterexampleAlgBasis k).ne_zero 5
/-- The arrow $\gamma \in \Lambda$ is nonzero. -/
theorem gamma_ne_zero : gamma k ≠ 0 := by simpa using (counterexampleAlgBasis k).ne_zero 6
/-- Nonvanishing length-two path relation $\alpha\beta \neq 0$ in $\Lambda$. -/
theorem alpha_mul_beta_ne_zero : alpha k * beta k ≠ 0 := by
  simpa using (counterexampleAlgBasis k).ne_zero 7
/-- Nonvanishing length-two path relation $\beta\gamma \neq 0$ in $\Lambda$. -/
theorem beta_mul_gamma_ne_zero : beta k * gamma k ≠ 0 := by
  simpa using (counterexampleAlgBasis k).ne_zero 8

/-! ### 3. Projective Right $\Lambda$-Modules $P_1, P_2, P_3, P_4$ and Regular Decomposition -/

/-- Category $\mathrm{proj}\,\Lambda$ of finitely generated projective right $\Lambda$-modules. -/
abbrev ProjCat := (TauCeti.finiteProjectiveModules (CounterexampleAlg k)ᵐᵒᵖ).FullSubcategory
/-- Right-$\Lambda$-linear equivalence between $\Lambda_\Lambda$ and $\Lambda^{\mathrm{op}}$. -/
def opModLinearEquiv : CounterexampleAlg k ≃ₗ[(CounterexampleAlg k)ᵐᵒᵖ] (CounterexampleAlg k)ᵐᵒᵖ
    where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  map_add' := MulOpposite.op_add
  map_smul' r x := (MulOpposite.op_mul x r.unop).trans (by rw [MulOpposite.op_unop]; rfl)
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
/-- Right ideal $P_{i+1} = e_{i+1}\Lambda$ as a right-$\Lambda$-submodule of $\Lambda$. -/
noncomputable def projSubmodule (i : Fin 4) :
    Submodule (CounterexampleAlg k)ᵐᵒᵖ (CounterexampleAlg k) :=
  Submodule.span (CounterexampleAlg k)ᵐᵒᵖ {idem k i}
/-- Unfolding lemma for `projSubmodule`. -/
lemma projSubmodule_def (i : Fin 4) :
    projSubmodule k i = Submodule.span (CounterexampleAlg k)ᵐᵒᵖ {idem k i} := rfl
end BasisAndRelations

section ProjSubmoduleMem
variable {k : Type u} [Field k]

/-- Membership in $P_{i+1} = e_{i+1}\Lambda$ is equivalent to $e_{i+1} x = x$. -/
@[simp, grind =] theorem mem_projSubmodule_iff {i : Fin 4} {x : CounterexampleAlg k} :
    x ∈ projSubmodule k i ↔ idem k i * x = x := by
  rw [projSubmodule_def, Submodule.mem_span_singleton]
  refine ⟨?_, fun hx ↦ ⟨MulOpposite.op x, hx⟩⟩; rintro ⟨r, rfl⟩
  change idem k i * (idem k i * r.unop) = idem k i * r.unop; rw [← mul_assoc, idem_mul_self]

private lemma opAlgebraMap_smul_eq_smul (c : k) (x : CounterexampleAlg k) :
    (algebraMap k (CounterexampleAlg k)ᵐᵒᵖ c) • x = c • x := by
  change x * algebraMap k (CounterexampleAlg k) c = c • x; rw [← Algebra.commutes, Algebra.smul_def]

end ProjSubmoduleMem

section ProjModules
variable (k : Type u) [Field k]

/-- The generator $e_{i+1}$ belongs to `projSubmodule k i`. -/
theorem idem_mem_projSubmodule (i : Fin 4) : idem k i ∈ projSubmodule k i :=
  mem_projSubmodule_iff.mpr (idem_mul_self k i)
/-- Canonical right-$\Lambda$-linear inclusion `projSubmodule k i →ₗ Λ`. -/
noncomputable def projInclLinearMap (i : Fin 4) :
    projSubmodule k i →ₗ[(CounterexampleAlg k)ᵐᵒᵖ] CounterexampleAlg k :=
  (projSubmodule k i).subtype
@[simp, grind =] theorem projInclLinearMap_apply (i : Fin 4) (x : projSubmodule k i) :
    projInclLinearMap k i x = x.1 := rfl
/-- Canonical right-$\Lambda$-linear retraction `x ↦ e_{i+1} * x : Λ →ₗ projSubmodule k i`. -/
noncomputable def projRetractLinearMap (i : Fin 4) :
    CounterexampleAlg k →ₗ[(CounterexampleAlg k)ᵐᵒᵖ] projSubmodule k i where
  toFun x := ⟨idem k i * x, mem_projSubmodule_iff.mpr (by rw [← mul_assoc, idem_mul_self])⟩
  map_add' x y := Subtype.ext (mul_add (idem k i) x y)
  map_smul' r x := Subtype.ext (mul_assoc (idem k i) x r.unop).symm
@[simp, grind =] theorem projRetractLinearMap_apply_coe (i : Fin 4) (x : CounterexampleAlg k) :
    (projRetractLinearMap k i x : CounterexampleAlg k) = idem k i * x := rfl
@[simp, grind =] theorem projRetractLinearMap_comp_incl (i : Fin 4) :
    (projRetractLinearMap k i).comp (projInclLinearMap k i) = LinearMap.id := by
  ext x; exact mem_projSubmodule_iff.mp x.2

/-- `projSubmodule k i` is finitely generated as a right $\Lambda$-module. -/
instance instModuleFiniteProjSubmodule (i : Fin 4) :
    Module.Finite (CounterexampleAlg k)ᵐᵒᵖ (projSubmodule k i) :=
  have : Module.Finite (CounterexampleAlg k)ᵐᵒᵖ (CounterexampleAlg k) :=
    Module.Finite.equiv (opModLinearEquiv k).symm
  Module.Finite.of_surjective (projRetractLinearMap k i) fun y ↦
    ⟨projInclLinearMap k i y, LinearMap.congr_fun (projRetractLinearMap_comp_incl k i) y⟩
/-- `projSubmodule k i` is projective as a right $\Lambda$-module. -/
instance instModuleProjectiveProjSubmodule (i : Fin 4) :
    Module.Projective (CounterexampleAlg k)ᵐᵒᵖ (projSubmodule k i) :=
  have : Module.Projective (CounterexampleAlg k)ᵐᵒᵖ (CounterexampleAlg k) :=
    Module.Projective.of_equiv (opModLinearEquiv k).symm
  Module.Projective.of_split (projInclLinearMap k i) (projRetractLinearMap k i)
    (projRetractLinearMap_comp_incl k i)

/-- The projective right $\Lambda$-module $P_{i+1} = e_{i+1}\Lambda$ as an object of `ProjCat k`. -/
noncomputable def projMod (i : Fin 4) : ProjCat k :=
  ⟨ModuleCat.of (CounterexampleAlg k)ᵐᵒᵖ (projSubmodule k i),
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
/-- Unfolding lemma for `projMod`. -/
lemma projMod_def (i : Fin 4) :
    projMod k i = ⟨ModuleCat.of (CounterexampleAlg k)ᵐᵒᵖ (projSubmodule k i),
      TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ := rfl
/-- Underlying `ModuleCat` object of `projMod k i`. -/
@[grind =] theorem projMod_obj (i : Fin 4) :
    (projMod k i).obj = ModuleCat.of (CounterexampleAlg k)ᵐᵒᵖ (projSubmodule k i) := rfl
/-- Projective right $\Lambda$-module $P_1 = e_1 \Lambda$. -/
noncomputable abbrev P1 : ProjCat k := projMod k 0
/-- Projective right $\Lambda$-module $P_2 = e_2 \Lambda$. -/
noncomputable abbrev P2 : ProjCat k := projMod k 1
/-- Projective right $\Lambda$-module $P_3 = e_3 \Lambda$. -/
noncomputable abbrev P3 : ProjCat k := projMod k 2
/-- Projective right $\Lambda$-module $P_4 = e_4 \Lambda$. -/
noncomputable abbrev P4 : ProjCat k := projMod k 3
private lemma projMod_smul_val {i : Fin 4} (c : k) (x : (projMod k i).obj) :
    (c • x).1 = c • x.1 := by
  have h : ((algebraMap k (CounterexampleAlg k)ᵐᵒᵖ c) • (x : projSubmodule k i)).1 =
      (algebraMap k (CounterexampleAlg k)ᵐᵒᵖ c) • x.1 := rfl
  exact h.trans (opAlgebraMap_smul_eq_smul c x.1)
private def idemKeep (i : Fin 4) (m : Fin 9) : Bool :=
  match i.val, m.val with
  | 0, 0 | 0, 4 | 0, 7 | 1, 1 | 1, 5 | 1, 8 | 2, 2 | 2, 6 | 3, 3 => true | _, _ => false
private lemma idem_mul_basis (i : Fin 4) (m : Fin 9) :
    idem k i * counterexampleAlgBasis k m =
      if idemKeep i m then counterexampleAlgBasis k m else 0 := by
  fin_cases i <;> fin_cases m <;> dsimp only [idemKeep] <;>
    first | (simp; done) | simp [← mul_assoc]
private lemma basis_mul_idem (m : Fin 9) (i : Fin 4) :
    counterexampleAlgBasis k m * idem k i =
      if (match m.val, i.val with
          | 0, 0 | 1, 1 | 4, 1 | 2, 2 | 5, 2 | 7, 2 | 3, 3 | 6, 3 | 8, 3 => true
          | _, _ => false) then counterexampleAlgBasis k m else 0 := by
  fin_cases m <;> fin_cases i <;> first | (simp; done) | simp [mul_assoc]
private lemma idem_mul_basis_mul_idem (j : Fin 4) (m : Fin 9) (i : Fin 4) :
    idem k j * counterexampleAlgBasis k m * idem k i =
      if (match j.val, m.val, i.val with
          | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 | 3, 3, 3 => true
          | 0, 4, 1 | 1, 5, 2 | 2, 6, 3 | 0, 7, 2 | 1, 8, 3 => true
          | _, _, _ => false) then counterexampleAlgBasis k m else 0 := by
  rw [idem_mul_basis]; fin_cases j <;> fin_cases m
  all_goals
    first
    | (change 0 * idem k i = _; rw [zero_mul]; fin_cases i <;> rfl)
    | (change counterexampleAlgBasis k _ * idem k i = _; rw [basis_mul_idem]; fin_cases i <;> rfl)
/-- $m$-th basis coordinate functional on `(projMod k i).obj`. -/
noncomputable def projCoord (i : Fin 4) (m : Fin 9) : (projMod k i).obj →ₗ[k] k where
  toFun x := (counterexampleAlgBasis k).repr x.1 m
  map_add' x y := by change (counterexampleAlgBasis k).repr (x.1 + y.1) m = _; simp
  map_smul' c x := by
    have h := projMod_smul_val k c x
    change (counterexampleAlgBasis k).repr (c • x).1 m = _; rw [h]; simp
@[simp] private lemma projCoord_apply (i : Fin 4) (m : Fin 9) (x : (projMod k i).obj) :
    projCoord k i m x = (counterexampleAlgBasis k).repr x.1 m := rfl
private lemma rz {i : Fin 4} (x : (projMod k i).obj) (m : Fin 9) (hm : idemKeep i m = false) :
    (counterexampleAlgBasis k).repr x.1 m = 0 := by
  have h1 : x.1 = ∑ n : Fin 9, (counterexampleAlgBasis k).repr x.1 n •
      (idem k i * counterexampleAlgBasis k n) := by
    conv_lhs => rw [← mem_projSubmodule_iff.mp x.2, ← (counterexampleAlgBasis k).sum_repr x.1]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _
  have hc := congrArg (fun z ↦ (counterexampleAlgBasis k).repr z m) h1
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hc
  rw [hc]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hnm : n = m
  · subst hnm; rw [idem_mul_basis, hm]; simp
  · rw [idem_mul_basis]; split_ifs <;> simp [Finsupp.single_eq_of_ne' hnm]

private lemma fin9_sum {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ m : Fin 9, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
private lemma p1_decompose (x : (P1 k).obj) :
    x.1 = (counterexampleAlgBasis k).repr x.1 0 • idem k 0 +
      (counterexampleAlgBasis k).repr x.1 4 • alpha k +
      (counterexampleAlgBasis k).repr x.1 7 • (alpha k * beta k) := by
  have hexp := ((counterexampleAlgBasis k).sum_repr x.1).symm; rw [fin9_sum] at hexp
  rw [rz k x 1 rfl, rz k x 2 rfl, rz k x 3 rfl, rz k x 5 rfl, rz k x 6 rfl, rz k x 8 rfl] at hexp
  simpa [add_assoc] using hexp
private lemma p2_decompose (y : (P2 k).obj) :
    y.1 = (counterexampleAlgBasis k).repr y.1 1 • idem k 1 +
      (counterexampleAlgBasis k).repr y.1 5 • beta k +
      (counterexampleAlgBasis k).repr y.1 8 • (beta k * gamma k) := by
  have hexp := ((counterexampleAlgBasis k).sum_repr y.1).symm; rw [fin9_sum] at hexp
  rw [rz k y 0 rfl, rz k y 2 rfl, rz k y 3 rfl, rz k y 4 rfl, rz k y 6 rfl, rz k y 7 rfl] at hexp
  simpa [add_assoc] using hexp
private lemma p3_decompose (z : (P3 k).obj) :
    z.1 = (counterexampleAlgBasis k).repr z.1 2 • idem k 2 +
      (counterexampleAlgBasis k).repr z.1 6 • gamma k := by
  have hexp := ((counterexampleAlgBasis k).sum_repr z.1).symm; rw [fin9_sum] at hexp
  rw [rz k z 0 rfl, rz k z 1 rfl, rz k z 3 rfl, rz k z 4 rfl, rz k z 5 rfl, rz k z 7 rfl,
    rz k z 8 rfl] at hexp
  simpa [add_assoc] using hexp
private lemma p4_decompose (w : (P4 k).obj) :
    w.1 = (counterexampleAlgBasis k).repr w.1 3 • idem k 3 := by
  have hexp := ((counterexampleAlgBasis k).sum_repr w.1).symm; rw [fin9_sum] at hexp
  rw [rz k w 0 rfl, rz k w 1 rfl, rz k w 2 rfl, rz k w 4 rfl, rz k w 5 rfl, rz k w 6 rfl,
    rz k w 7 rfl, rz k w 8 rfl] at hexp
  simpa using hexp
private noncomputable def p1BasisEquiv : (P1 k).obj ≃ₗ[k] (Fin 3 → k) where
  toLinearMap := LinearMap.pi ![projCoord k 0 0, projCoord k 0 4, projCoord k 0 7]
  invFun v := ⟨v 0 • idem k 0 + v 1 • alpha k + v 2 • (alpha k * beta k),
    mem_projSubmodule_iff.mpr (by rw [mul_add, mul_add]; simp [← mul_assoc])⟩
  left_inv x := Subtype.ext (p1_decompose k x).symm
  right_inv v := by
    ext r; fin_cases r <;>
      change (counterexampleAlgBasis k).repr
        (v 0 • idem k 0 + v 1 • alpha k + v 2 • (alpha k * beta k)) _ = _ <;> simp
private noncomputable def p2BasisEquiv : (P2 k).obj ≃ₗ[k] (Fin 3 → k) where
  toLinearMap := LinearMap.pi ![projCoord k 1 1, projCoord k 1 5, projCoord k 1 8]
  invFun v := ⟨v 0 • idem k 1 + v 1 • beta k + v 2 • (beta k * gamma k),
    mem_projSubmodule_iff.mpr (by rw [mul_add, mul_add]; simp [← mul_assoc])⟩
  left_inv y := Subtype.ext (p2_decompose k y).symm
  right_inv v := by
    ext r; fin_cases r <;>
      change (counterexampleAlgBasis k).repr
        (v 0 • idem k 1 + v 1 • beta k + v 2 • (beta k * gamma k)) _ = _ <;> simp
private noncomputable def p3BasisEquiv : (P3 k).obj ≃ₗ[k] (Fin 2 → k) where
  toLinearMap := LinearMap.pi ![projCoord k 2 2, projCoord k 2 6]
  invFun v := ⟨v 0 • idem k 2 + v 1 • gamma k, mem_projSubmodule_iff.mpr (by rw [mul_add]; simp)⟩
  left_inv z := Subtype.ext (p3_decompose k z).symm
  right_inv v := by
    ext r; fin_cases r <;>
      change (counterexampleAlgBasis k).repr (v 0 • idem k 2 + v 1 • gamma k) _ = _ <;> simp
private noncomputable def p4BasisEquiv : (P4 k).obj ≃ₗ[k] k where
  toLinearMap := projCoord k 3 3
  invFun c := ⟨c • idem k 3, mem_projSubmodule_iff.mpr (by rw [mul_smul_comm, idem_mul_self])⟩
  left_inv w := Subtype.ext (p4_decompose k w).symm
  right_inv c := by change (counterexampleAlgBasis k).repr (c • idem k 3) 3 = c; simp

/-- `(projMod k i).obj` is finite-dimensional over $k$ for every $i \in \mathrm{Fin}\, 4$. -/
instance instFiniteDimensionalProjModObj (i : Fin 4) : FiniteDimensional k (projMod k i).obj := by
  fin_cases i
  exacts [(p1BasisEquiv k).symm.finiteDimensional, (p2BasisEquiv k).symm.finiteDimensional,
    (p3BasisEquiv k).symm.finiteDimensional, (p4BasisEquiv k).symm.finiteDimensional]
/-- The projective module $P_1 = e_1\Lambda$ has $k$-dimension $3$. -/
theorem finrank_P1 : Module.finrank k (P1 k).obj = 3 := by
  rw [(p1BasisEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- The projective module $P_2 = e_2\Lambda$ has $k$-dimension $3$. -/
theorem finrank_P2 : Module.finrank k (P2 k).obj = 3 := by
  rw [(p2BasisEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- The projective module $P_3 = e_3\Lambda$ has $k$-dimension $2$. -/
theorem finrank_P3 : Module.finrank k (P3 k).obj = 2 := by
  rw [(p3BasisEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- The projective module $P_4 = e_4\Lambda$ has $k$-dimension $1$. -/
theorem finrank_P4 : Module.finrank k (P4 k).obj = 1 :=
  (p4BasisEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- Inclusion morphism `projMod k i ⟶ regularObj` in `ProjCat k`. -/
noncomputable def projInclHom (i : Fin 4) :
    projMod k i ⟶ TauCeti.finiteProjectiveRegularObj (CounterexampleAlg k)ᵐᵒᵖ :=
  ObjectProperty.homMk
    (ModuleCat.ofHom ((opModLinearEquiv k).toLinearMap.comp (projInclLinearMap k i)))
/-- Retraction morphism `regularObj ⟶ projMod k i` (`x ↦ e_{i+1} * x.unop`) in `ProjCat k`. -/
noncomputable def projRetractHom (i : Fin 4) :
    TauCeti.finiteProjectiveRegularObj (CounterexampleAlg k)ᵐᵒᵖ ⟶ projMod k i :=
  ObjectProperty.homMk
    (ModuleCat.ofHom ((projRetractLinearMap k i).comp (opModLinearEquiv k).symm.toLinearMap))
@[simp, grind =] theorem projInclHom_comp_projRetractHom_self (i : Fin 4) :
    projInclHom k i ≫ projRetractHom k i = 𝟙 (projMod k i) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Subtype.ext (mem_projSubmodule_iff.mp x.2)

end ProjModules

section ProjOrthogonal
variable {k : Type u} [Field k]

@[simp, grind =] theorem projInclHom_comp_projRetractHom_of_ne {i j : Fin 4} (h : i ≠ j) :
    projInclHom k i ≫ projRetractHom k j = 0 :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change idem k j * x.1 = 0
    rw [← mem_projSubmodule_iff.mp x.2, ← mul_assoc, idem_mul_idem_of_ne h.symm, zero_mul]

end ProjOrthogonal

section RegularBiprodAndCorners
variable (k : Type u) [Field k]

/-- Direct-sum decomposition of the regular right $\Lambda$-module in `ProjCat k`:
$\Lambda_\Lambda \cong (P_1 \oplus P_2) \oplus (P_3 \oplus P_4)$. -/
noncomputable def regularIsoBiprod :
    TauCeti.finiteProjectiveRegularObj (CounterexampleAlg k)ᵐᵒᵖ ≅
      (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k) where
  hom := biprod.lift (biprod.lift (projRetractHom k 0) (projRetractHom k 1))
    (biprod.lift (projRetractHom k 2) (projRetractHom k 3))
  inv := biprod.desc (biprod.desc (projInclHom k 0) (projInclHom k 1))
    (biprod.desc (projInclHom k 2) (projInclHom k 3))
  hom_inv_id := by
    simp only [biprod.lift_desc]
    refine ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
    apply MulOpposite.unop_injective
    change (idem k 0 * y.unop + idem k 1 * y.unop) + (idem k 2 * y.unop + idem k 3 * y.unop) =
      y.unop
    have h1 := congrArg (· * y.unop) (sum_idem k)
    rw [Fin.sum_univ_four, add_mul, add_mul, add_mul, one_mul] at h1; simpa [add_assoc] using h1
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
      apply biprod.hom_ext <;> apply biprod.hom_ext <;>
      simp [projInclHom_comp_projRetractHom_of_ne]
/-- Unfolding lemma for `(regularIsoBiprod k).hom`. -/
lemma regularIsoBiprod_hom_def :
    (regularIsoBiprod k).hom = biprod.lift (biprod.lift (projRetractHom k 0) (projRetractHom k 1))
      (biprod.lift (projRetractHom k 2) (projRetractHom k 3)) := rfl
/-- Unfolding lemma for `(regularIsoBiprod k).inv`. -/
lemma regularIsoBiprod_inv_def :
    (regularIsoBiprod k).inv = biprod.desc (biprod.desc (projInclHom k 0) (projInclHom k 1))
      (biprod.desc (projInclHom k 2) (projInclHom k 3)) := rfl
@[simp, grind =] theorem regularIsoBiprod_hom_fst_fst :
    (regularIsoBiprod k).hom ≫ biprod.fst ≫ biprod.fst = projRetractHom k 0 := by
  simp [regularIsoBiprod_hom_def]
@[simp, grind =] theorem regularIsoBiprod_hom_fst_snd :
    (regularIsoBiprod k).hom ≫ biprod.fst ≫ biprod.snd = projRetractHom k 1 := by
  simp [regularIsoBiprod_hom_def]
@[simp, grind =] theorem regularIsoBiprod_hom_snd_fst :
    (regularIsoBiprod k).hom ≫ biprod.snd ≫ biprod.fst = projRetractHom k 2 := by
  simp [regularIsoBiprod_hom_def]
@[simp, grind =] theorem regularIsoBiprod_hom_snd_snd :
    (regularIsoBiprod k).hom ≫ biprod.snd ≫ biprod.snd = projRetractHom k 3 := by
  simp [regularIsoBiprod_hom_def]
@[simp, grind =] theorem inl_inl_regularIsoBiprod_inv :
    biprod.inl ≫ biprod.inl ≫ (regularIsoBiprod k).inv = projInclHom k 0 := by
  simp [regularIsoBiprod_inv_def]
@[simp, grind =] theorem inr_inl_regularIsoBiprod_inv :
    biprod.inr ≫ biprod.inl ≫ (regularIsoBiprod k).inv = projInclHom k 1 := by
  simp [regularIsoBiprod_inv_def]
@[simp, grind =] theorem inl_inr_regularIsoBiprod_inv :
    biprod.inl ≫ biprod.inr ≫ (regularIsoBiprod k).inv = projInclHom k 2 := by
  simp [regularIsoBiprod_inv_def]
@[simp, grind =] theorem inr_inr_regularIsoBiprod_inv :
    biprod.inr ≫ biprod.inr ≫ (regularIsoBiprod k).inv = projInclHom k 3 := by
  simp [regularIsoBiprod_inv_def]

/-! ### 4. Corner $k$-Linear Equivalence -/

/-- Corner $k$-subspace $e_{j+1}\Lambda e_{i+1}$ of $\Lambda$. -/
noncomputable def cornerSubspace (j i : Fin 4) : Submodule k (CounterexampleAlg k) where
  carrier := {a : CounterexampleAlg k | idem k j * a = a ∧ a * idem k i = a}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' {a b} ha hb := ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  smul_mem' c {a} ha := ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩
/-- Carrier set of `cornerSubspace k j i`. -/
lemma cornerSubspace_def (j i : Fin 4) :
    (cornerSubspace k j i : Set (CounterexampleAlg k)) =
      {a : CounterexampleAlg k | idem k j * a = a ∧ a * idem k i = a} := rfl
end RegularBiprodAndCorners

section CornerOps
variable {k : Type u} [Field k]

@[simp, grind =] theorem mem_cornerSubspace_iff {j i : Fin 4} {a : CounterexampleAlg k} :
    a ∈ cornerSubspace k j i ↔ idem k j * a = a ∧ a * idem k i = a := Iff.rfl
/-- Multiplication of corner elements `b ∈ e_l Λ e_j` and `a ∈ e_j Λ e_i` lands in `e_l Λ e_i`. -/
theorem mul_mem_cornerSubspace {l j i : Fin 4} {b a : CounterexampleAlg k}
    (hb : b ∈ cornerSubspace k l j) (ha : a ∈ cornerSubspace k j i) :
    b * a ∈ cornerSubspace k l i := ⟨by rw [← mul_assoc, hb.1], by rw [mul_assoc, ha.2]⟩
/-- Morphism `P_i ⟶ P_j` in `ProjCat k` given by left multiplication by `a ∈ e_j Λ e_i`. -/
noncomputable def projHomOfCorner {i j : Fin 4} (a : CounterexampleAlg k)
    (ha : a ∈ cornerSubspace k j i) : projMod k i ⟶ projMod k j :=
  ObjectProperty.homMk <| ModuleCat.ofHom
    { toFun := fun x ↦ ⟨a * x.1, mem_projSubmodule_iff.mpr (by rw [← mul_assoc, ha.1])⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc a x.1 r.unop).symm }
/-- Underlying action of `projHomOfCorner a ha` on `(projMod k i).obj`. -/
lemma projHomOfCorner_def {i j : Fin 4} (a : CounterexampleAlg k) (ha : a ∈ cornerSubspace k j i)
    (x : (projMod k i).obj) : ((projHomOfCorner a ha).hom.hom x).1 = a * x.1 := rfl
@[simp, grind =] theorem projHomOfCorner_apply_val {i j : Fin 4} (a : CounterexampleAlg k)
    (ha : a ∈ cornerSubspace k j i) (x : (projMod k i).obj) :
    ((projHomOfCorner a ha).hom.hom x).1 = a * x.1 := rfl
/-- Functoriality of `projHomOfCorner` under categorical composition. -/
@[simp, grind =] theorem projHomOfCorner_comp {i j l : Fin 4} (a : CounterexampleAlg k)
    (ha : a ∈ cornerSubspace k j i) (b : CounterexampleAlg k) (hb : b ∈ cornerSubspace k l j) :
    projHomOfCorner a ha ≫ projHomOfCorner b hb =
      projHomOfCorner (b * a) (mul_mem_cornerSubspace hb ha) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Subtype.ext (mul_assoc b a x.1).symm

end CornerOps

section HomSpaces
variable (k : Type u) [Field k]

@[simp, grind =] theorem projHomOfCorner_zero (i j : Fin 4) :
    projHomOfCorner (0 : CounterexampleAlg k) (cornerSubspace k j i).zero_mem = 0 :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext (zero_mul x.1)
/-- Each vertex idempotent $e_{i+1}$ lies in the diagonal corner $e_{i+1}\Lambda e_{i+1}$. -/
theorem idem_mem_cornerSubspace (i : Fin 4) : idem k i ∈ cornerSubspace k i i :=
  ⟨idem_mul_self k i, idem_mul_self k i⟩
@[simp, grind =] theorem projHomOfCorner_idem (i : Fin 4) :
    projHomOfCorner (idem k i) (idem_mem_cornerSubspace k i) = 𝟙 (projMod k i) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Subtype.ext (mem_projSubmodule_iff.mp x.2)
private lemma eval_idem_mem_cornerSubspace (i j : Fin 4) (φ : projMod k i ⟶ projMod k j) :
    (φ.hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩).1 ∈ cornerSubspace k j i := by
  let e : (projMod k i).obj := ⟨idem k i, idem_mem_projSubmodule k i⟩
  refine ⟨mem_projSubmodule_iff.mp (φ.hom.hom e).2, ?_⟩
  have hsm := congrArg Subtype.val (φ.hom.hom.map_smul (MulOpposite.op (idem k i)) e)
  have hid : MulOpposite.op (idem k i) • e = e := Subtype.ext (idem_mul_self k i)
  rw [hid] at hsm; exact hsm.symm
private lemma projHomEquivCorner_left_inv (i j : Fin 4) (φ : projMod k i ⟶ projMod k j) :
    projHomOfCorner (φ.hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩).1
      (eval_idem_mem_cornerSubspace k i j φ) = φ :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let e : (projMod k i).obj := ⟨idem k i, idem_mem_projSubmodule k i⟩
    have hx : x = MulOpposite.op x.1 • e := Subtype.ext (mem_projSubmodule_iff.mp x.2).symm
    have hsm := congrArg Subtype.val (φ.hom.hom.map_smul (MulOpposite.op x.1) e)
    rw [← hx] at hsm; exact Subtype.ext hsm.symm
/-- Natural $k$-linear equivalence $\mathrm{Hom}_\Lambda(P_i, P_j) \simeq_k e_j \Lambda e_i$. -/
noncomputable def projHomEquivCorner (i j : Fin 4) :
    (projMod k i ⟶ projMod k j) ≃ₗ[k] cornerSubspace k j i where
  toFun φ := ⟨(φ.hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩).1,
    by exact eval_idem_mem_cornerSubspace k i j φ⟩
  map_add' _ _ := rfl
  map_smul' c φ := by
    refine Subtype.ext ?_
    have h : ((c • φ).hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩).1 =
        (c • (φ.hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩)).1 := rfl
    exact h.trans (projMod_smul_val k c _)
  invFun a := projHomOfCorner a.1 a.2
  left_inv φ := by exact projHomEquivCorner_left_inv k i j φ
  right_inv a := Subtype.ext a.2.2
/-- Underlying algebra element of `projHomEquivCorner k i j φ`. -/
lemma projHomEquivCorner_apply_coe (i j : Fin 4) (φ : projMod k i ⟶ projMod k j) :
    (projHomEquivCorner k i j φ : CounterexampleAlg k) =
      (φ.hom.hom ⟨idem k i, idem_mem_projSubmodule k i⟩).1 := rfl
@[simp, grind =] theorem projHomEquivCorner_symm_apply (i j : Fin 4) (a : cornerSubspace k j i) :
    (projHomEquivCorner k i j).symm a = projHomOfCorner a.1 a.2 := rfl
@[simp, grind =] theorem projHomEquivCorner_projHomOfCorner {i j : Fin 4} (a : CounterexampleAlg k)
    (ha : a ∈ cornerSubspace k j i) :
    projHomEquivCorner k i j (projHomOfCorner a ha) = ⟨a, ha⟩ :=
  (projHomEquivCorner k i j).apply_symm_apply ⟨a, ha⟩
/-- Every Hom space `projMod k i ⟶ projMod k j` in `ProjCat k` is finite-dimensional over $k$. -/
instance instFiniteDimensionalHomProjMod (i j : Fin 4) :
    FiniteDimensional k (projMod k i ⟶ projMod k j) :=
  (projHomEquivCorner k i j).symm.finiteDimensional

/-! ### 5. Path Morphisms and Hom-Space Formulas -/

/-- The arrow $\alpha$ belongs to the corner subspace $e_1\Lambda e_2$. -/
theorem alpha_mem_cornerSubspace : alpha k ∈ cornerSubspace k 0 1 :=
  ⟨idem_zero_mul_alpha k, alpha_mul_idem_one k⟩
/-- The arrow $\beta$ belongs to the corner subspace $e_2\Lambda e_3$. -/
theorem beta_mem_cornerSubspace : beta k ∈ cornerSubspace k 1 2 :=
  ⟨idem_one_mul_beta k, beta_mul_idem_two k⟩
/-- The arrow $\gamma$ belongs to the corner subspace $e_3\Lambda e_4$. -/
theorem gamma_mem_cornerSubspace : gamma k ∈ cornerSubspace k 2 3 :=
  ⟨idem_two_mul_gamma k, gamma_mul_idem_three k⟩
/-- The length-two path $\alpha\beta$ belongs to the corner subspace $e_1\Lambda e_3$. -/
theorem alpha_mul_beta_mem_cornerSubspace : alpha k * beta k ∈ cornerSubspace k 0 2 :=
  mul_mem_cornerSubspace (alpha_mem_cornerSubspace k) (beta_mem_cornerSubspace k)
/-- The length-two path $\beta\gamma$ belongs to the corner subspace $e_2\Lambda e_4$. -/
theorem beta_mul_gamma_mem_cornerSubspace : beta k * gamma k ∈ cornerSubspace k 1 3 :=
  mul_mem_cornerSubspace (beta_mem_cornerSubspace k) (gamma_mem_cornerSubspace k)
/-- Morphism $\alpha : P_2 \to P_1$ in `ProjCat k` given by left multiplication by $\alpha$. -/
noncomputable def alphaHom : P2 k ⟶ P1 k :=
  projHomOfCorner (alpha k) (alpha_mem_cornerSubspace k)
/-- Unfolding lemma for `alphaHom`. -/
lemma alphaHom_def : alphaHom k = projHomOfCorner (alpha k) (alpha_mem_cornerSubspace k) := rfl
/-- Morphism $\beta : P_3 \to P_2$ in `ProjCat k` given by left multiplication by $\beta$. -/
noncomputable def betaHom : P3 k ⟶ P2 k :=
  projHomOfCorner (beta k) (beta_mem_cornerSubspace k)
/-- Unfolding lemma for `betaHom`. -/
lemma betaHom_def : betaHom k = projHomOfCorner (beta k) (beta_mem_cornerSubspace k) := rfl
/-- Morphism $\gamma : P_4 \to P_3$ in `ProjCat k` given by left multiplication by $\gamma$. -/
noncomputable def gammaHom : P4 k ⟶ P3 k :=
  projHomOfCorner (gamma k) (gamma_mem_cornerSubspace k)
/-- Unfolding lemma for `gammaHom`. -/
lemma gammaHom_def : gammaHom k = projHomOfCorner (gamma k) (gamma_mem_cornerSubspace k) := rfl
/-- Morphism $\alpha\beta : P_3 \to P_1$ in `ProjCat k` given by left multiplication. -/
noncomputable def alphaBetaHom : P3 k ⟶ P1 k :=
  projHomOfCorner (alpha k * beta k) (alpha_mul_beta_mem_cornerSubspace k)
/-- Unfolding lemma for `alphaBetaHom`. -/
lemma alphaBetaHom_def :
    alphaBetaHom k = projHomOfCorner (alpha k * beta k) (alpha_mul_beta_mem_cornerSubspace k) := rfl
/-- Morphism $\beta\gamma : P_4 \to P_2$ in `ProjCat k` given by left multiplication. -/
noncomputable def betaGammaHom : P4 k ⟶ P2 k :=
  projHomOfCorner (beta k * gamma k) (beta_mul_gamma_mem_cornerSubspace k)
/-- Unfolding lemma for `betaGammaHom`. -/
lemma betaGammaHom_def :
    betaGammaHom k = projHomOfCorner (beta k * gamma k) (beta_mul_gamma_mem_cornerSubspace k) := rfl
@[simp, grind =] theorem betaHom_comp_alphaHom : betaHom k ≫ alphaHom k = alphaBetaHom k := by
  rw [betaHom_def, alphaHom_def, projHomOfCorner_comp, alphaBetaHom_def]
@[simp, grind =] theorem gammaHom_comp_betaHom : gammaHom k ≫ betaHom k = betaGammaHom k := by
  rw [gammaHom_def, betaHom_def, projHomOfCorner_comp, betaGammaHom_def]
@[simp, grind =] theorem betaGammaHom_comp_alphaHom : betaGammaHom k ≫ alphaHom k = 0 :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change alpha k * (beta k * gamma k * x.1) = 0
    rw [← mul_assoc, alpha_mul_beta_mul_gamma_assoc_eq_zero, zero_mul]
@[simp, grind =] theorem gammaHom_comp_alphaBetaHom : gammaHom k ≫ alphaBetaHom k = 0 := by
  rw [← betaHom_comp_alphaHom, ← Category.assoc, gammaHom_comp_betaHom, betaGammaHom_comp_alphaHom]
/-- The composite `gammaHom k ≫ betaHom k ≫ alphaHom k` vanishes in `ProjCat k`. -/
@[grind =] theorem gammaHom_comp_betaHom_comp_alphaHom :
    gammaHom k ≫ betaHom k ≫ alphaHom k = 0 := by
  rw [betaHom_comp_alphaHom, gammaHom_comp_alphaBetaHom]
private lemma projHomOfCorner_ne_zero {i j : Fin 4} {a : CounterexampleAlg k}
    (ha : a ∈ cornerSubspace k j i) (hne : a ≠ 0) : projHomOfCorner a ha ≠ 0 := fun h ↦
  hne <| congrArg Subtype.val <|
    (projHomEquivCorner_projHomOfCorner k a ha).symm.trans (by rw [h, map_zero])
/-- $\alpha : P_2 \to P_1$ is nonzero. -/
theorem alphaHom_ne_zero : alphaHom k ≠ 0 := projHomOfCorner_ne_zero k _ (alpha_ne_zero k)
/-- $\beta : P_3 \to P_2$ is nonzero. -/
theorem betaHom_ne_zero : betaHom k ≠ 0 := projHomOfCorner_ne_zero k _ (beta_ne_zero k)
/-- $\gamma : P_4 \to P_3$ is nonzero. -/
theorem gammaHom_ne_zero : gammaHom k ≠ 0 := projHomOfCorner_ne_zero k _ (gamma_ne_zero k)
/-- $\alpha\beta : P_3 \to P_1$ is nonzero. -/
theorem alphaBetaHom_ne_zero : alphaBetaHom k ≠ 0 :=
  projHomOfCorner_ne_zero k _ (alpha_mul_beta_ne_zero k)
/-- $\beta\gamma : P_4 \to P_2$ is nonzero. -/
theorem betaGammaHom_ne_zero : betaGammaHom k ≠ 0 :=
  projHomOfCorner_ne_zero k _ (beta_mul_gamma_ne_zero k)

private lemma corner_eq_basis_smul (j i : Fin 4) (a : CounterexampleAlg k)
    (ha : a ∈ cornerSubspace k j i) :
    a = ∑ m : Fin 9, (counterexampleAlgBasis k).repr a m •
      (idem k j * counterexampleAlgBasis k m * idem k i) := by
  conv_lhs => rw [← ha.2, ← ha.1, ← (counterexampleAlgBasis k).sum_repr a]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- Helper constructing `cornerSubspace k j i ≃ₗ[k] k` from a single surviving basis index `m`. -/
noncomputable def cornerOneDimEquiv {j i : Fin 4} (m : Fin 9)
    (hmem : counterexampleAlgBasis k m ∈ cornerSubspace k j i)
    (hkill : ∀ n : Fin 9, n ≠ m → idem k j * counterexampleAlgBasis k n * idem k i = 0) :
    cornerSubspace k j i ≃ₗ[k] k where
  toFun x := (counterexampleAlgBasis k).repr x.1 m
  map_add' x y := by simp
  map_smul' c x := by simp
  invFun c := ⟨c • counterexampleAlgBasis k m, (cornerSubspace k j i).smul_mem c hmem⟩
  left_inv x := by
    refine Subtype.ext ?_; conv_rhs => rw [corner_eq_basis_smul k j i x.1 x.2]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by rw [hkill n hnm, smul_zero])
      (fun hm ↦ absurd (Finset.mem_univ m) hm), hmem.1, hmem.2]
  right_inv c := by simp

/-- Helper constructing `(projMod k i ⟶ projMod k j) ≃ₗ[k] k` from a single basis index `m`. -/
noncomputable def homOneDimEquiv {i j : Fin 4} (m : Fin 9)
    (hmem : counterexampleAlgBasis k m ∈ cornerSubspace k j i)
    (hkill : ∀ n : Fin 9, n ≠ m → idem k j * counterexampleAlgBasis k n * idem k i = 0) :
    (projMod k i ⟶ projMod k j) ≃ₗ[k] k :=
  (projHomEquivCorner k i j).trans (cornerOneDimEquiv k m hmem hkill)

private lemma homOneDimEquiv_symm_eq {i j : Fin 4} (m : Fin 9)
    (hmem : counterexampleAlgBasis k m ∈ cornerSubspace k j i)
    (hkill : ∀ n : Fin 9, n ≠ m → idem k j * counterexampleAlgBasis k n * idem k i = 0)
    (g : projMod k i ⟶ projMod k j)
    (hg : projHomOfCorner (counterexampleAlgBasis k m) hmem = g) (c : k) :
    (homOneDimEquiv k m hmem hkill).symm c = c • g := by
  rw [← hg]; exact (projHomEquivCorner k i j).symm.map_smul c ⟨counterexampleAlgBasis k m, hmem⟩
private lemma existsUnique_of_linearEquiv {V : Type*} [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] k) (g : V) (hsym : ∀ c : k, e.symm c = c • g) (f : V) : ∃! c : k, f = c • g :=
  ⟨e f, ((hsym (e f)).symm.trans (e.symm_apply_apply f)).symm,
    fun c hc ↦ by rw [hc, ← hsym c, e.apply_symm_apply]⟩
private lemma finrank_one_of_equiv {V : Type*} [AddCommGroup V] [Module k V] (e : V ≃ₗ[k] k) :
    Module.finrank k V = 1 := e.finrank_eq.trans (Module.finrank_self k)
private lemma kill_other (j i : Fin 4) (m : Fin 9)
    (h : ∀ n : Fin 9, n ≠ m → (match j.val, n.val, i.val with
      | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 | 3, 3, 3 => true
      | 0, 4, 1 | 1, 5, 2 | 2, 6, 3 | 0, 7, 2 | 1, 8, 3 => true | _, _, _ => false) = false)
    (n : Fin 9) (hn : n ≠ m) : idem k j * counterexampleAlgBasis k n * idem k i = 0 := by
  rw [idem_mul_basis_mul_idem, h n hn]; rfl
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_2, P_1) \simeq_k k$. -/
noncomputable def homP2P1LinearEquiv : (P2 k ⟶ P1 k) ≃ₗ[k] k :=
  homOneDimEquiv k 4 (by simp)
    (by exact kill_other k 0 1 4 fun n hn ↦ by fin_cases n <;> first | exact absurd rfl hn | rfl)
@[simp, grind =] theorem homP2P1LinearEquiv_symm_apply (c : k) :
    (homP2P1LinearEquiv k).symm c = c • alphaHom k :=
  homOneDimEquiv_symm_eq k 4 _ _ (alphaHom k) (by simp [alphaHom_def]) c
@[simp, grind =] theorem homP2P1LinearEquiv_alphaHom : homP2P1LinearEquiv k (alphaHom k) = 1 := by
  simpa using (homP2P1LinearEquiv k).apply_symm_apply 1
/-- Every morphism $f : P_2 \to P_1$ is a unique scalar multiple of $\alpha$. -/
theorem existsUnique_smul_alphaHom (f : P2 k ⟶ P1 k) : ∃! c : k, f = c • alphaHom k :=
  existsUnique_of_linearEquiv k (homP2P1LinearEquiv k) _ (homP2P1LinearEquiv_symm_apply k) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_2, P_1) = 1$. -/
theorem finrank_hom_P2_P1 : Module.finrank k (P2 k ⟶ P1 k) = 1 :=
  finrank_one_of_equiv k (homP2P1LinearEquiv k)
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_3, P_2) \simeq_k k$. -/
noncomputable def homP3P2LinearEquiv : (P3 k ⟶ P2 k) ≃ₗ[k] k :=
  homOneDimEquiv k 5 (by simp)
    (by exact kill_other k 1 2 5 fun n hn ↦ by fin_cases n <;> first | exact absurd rfl hn | rfl)
@[simp, grind =] theorem homP3P2LinearEquiv_symm_apply (c : k) :
    (homP3P2LinearEquiv k).symm c = c • betaHom k :=
  homOneDimEquiv_symm_eq k 5 _ _ (betaHom k) (by simp [betaHom_def]) c
@[simp, grind =] theorem homP3P2LinearEquiv_betaHom : homP3P2LinearEquiv k (betaHom k) = 1 := by
  simpa using (homP3P2LinearEquiv k).apply_symm_apply 1
/-- Every morphism $f : P_3 \to P_2$ is a unique scalar multiple of $\beta$. -/
theorem existsUnique_smul_betaHom (f : P3 k ⟶ P2 k) : ∃! c : k, f = c • betaHom k :=
  existsUnique_of_linearEquiv k (homP3P2LinearEquiv k) _ (homP3P2LinearEquiv_symm_apply k) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_3, P_2) = 1$. -/
theorem finrank_hom_P3_P2 : Module.finrank k (P3 k ⟶ P2 k) = 1 :=
  finrank_one_of_equiv k (homP3P2LinearEquiv k)
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_4, P_3) \simeq_k k$. -/
noncomputable def homP4P3LinearEquiv : (P4 k ⟶ P3 k) ≃ₗ[k] k :=
  homOneDimEquiv k 6 (by simp)
    (by exact kill_other k 2 3 6 fun n hn ↦ by fin_cases n <;> first | exact absurd rfl hn | rfl)
@[simp, grind =] theorem homP4P3LinearEquiv_symm_apply (c : k) :
    (homP4P3LinearEquiv k).symm c = c • gammaHom k :=
  homOneDimEquiv_symm_eq k 6 _ _ (gammaHom k) (by simp [gammaHom_def]) c
@[simp, grind =] theorem homP4P3LinearEquiv_gammaHom : homP4P3LinearEquiv k (gammaHom k) = 1 := by
  simpa using (homP4P3LinearEquiv k).apply_symm_apply 1
/-- Every morphism $f : P_4 \to P_3$ is a unique scalar multiple of $\gamma$. -/
theorem existsUnique_smul_gammaHom (f : P4 k ⟶ P3 k) : ∃! c : k, f = c • gammaHom k :=
  existsUnique_of_linearEquiv k (homP4P3LinearEquiv k) _ (homP4P3LinearEquiv_symm_apply k) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_4, P_3) = 1$. -/
theorem finrank_hom_P4_P3 : Module.finrank k (P4 k ⟶ P3 k) = 1 :=
  finrank_one_of_equiv k (homP4P3LinearEquiv k)
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_3, P_1) \simeq_k k$. -/
noncomputable def homP3P1LinearEquiv : (P3 k ⟶ P1 k) ≃ₗ[k] k :=
  homOneDimEquiv k 7 (by simpa using alpha_mul_beta_mem_cornerSubspace k)
    (by exact kill_other k 0 2 7 fun n hn ↦ by fin_cases n <;> first | exact absurd rfl hn | rfl)
@[simp, grind =] theorem homP3P1LinearEquiv_symm_apply (c : k) :
    (homP3P1LinearEquiv k).symm c = c • alphaBetaHom k :=
  homOneDimEquiv_symm_eq k 7 _ _ (alphaBetaHom k) (by simp [alphaBetaHom_def]) c
@[simp, grind =] theorem homP3P1LinearEquiv_alphaBetaHom :
    homP3P1LinearEquiv k (alphaBetaHom k) = 1 := by
  simpa using (homP3P1LinearEquiv k).apply_symm_apply 1
/-- Every morphism $f : P_3 \to P_1$ is a unique scalar multiple of $\alpha\beta$. -/
theorem existsUnique_smul_alphaBetaHom (f : P3 k ⟶ P1 k) : ∃! c : k, f = c • alphaBetaHom k :=
  existsUnique_of_linearEquiv k (homP3P1LinearEquiv k) _ (homP3P1LinearEquiv_symm_apply k) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_3, P_1) = 1$. -/
theorem finrank_hom_P3_P1 : Module.finrank k (P3 k ⟶ P1 k) = 1 :=
  finrank_one_of_equiv k (homP3P1LinearEquiv k)
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_4, P_2) \simeq_k k$. -/
noncomputable def homP4P2LinearEquiv : (P4 k ⟶ P2 k) ≃ₗ[k] k :=
  homOneDimEquiv k 8 (by simpa using beta_mul_gamma_mem_cornerSubspace k)
    (by exact kill_other k 1 3 8 fun n hn ↦ by fin_cases n <;> first | exact absurd rfl hn | rfl)
@[simp, grind =] theorem homP4P2LinearEquiv_symm_apply (c : k) :
    (homP4P2LinearEquiv k).symm c = c • betaGammaHom k :=
  homOneDimEquiv_symm_eq k 8 _ _ (betaGammaHom k) (by simp [betaGammaHom_def]) c
@[simp, grind =] theorem homP4P2LinearEquiv_betaGammaHom :
    homP4P2LinearEquiv k (betaGammaHom k) = 1 := by
  simpa using (homP4P2LinearEquiv k).apply_symm_apply 1
/-- Every morphism $f : P_4 \to P_2$ is a unique scalar multiple of $\beta\gamma$. -/
theorem existsUnique_smul_betaGammaHom (f : P4 k ⟶ P2 k) : ∃! c : k, f = c • betaGammaHom k :=
  existsUnique_of_linearEquiv k (homP4P2LinearEquiv k) _ (homP4P2LinearEquiv_symm_apply k) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_4, P_2) = 1$. -/
theorem finrank_hom_P4_P2 : Module.finrank k (P4 k ⟶ P2 k) = 1 :=
  finrank_one_of_equiv k (homP4P2LinearEquiv k)
private lemma basis_cast_eq_idem (i : Fin 4) :
    counterexampleAlgBasis k ⟨i.val, by omega⟩ = idem k i := by fin_cases i <;> simp
/-- $k$-linear isomorphism $\mathrm{Hom}_\Lambda(P_i, P_i) \simeq_k k$. -/
noncomputable def endProjModLinearEquiv (i : Fin 4) : (projMod k i ⟶ projMod k i) ≃ₗ[k] k :=
  homOneDimEquiv k ⟨i.val, by omega⟩
    (by rw [basis_cast_eq_idem]; exact idem_mem_cornerSubspace k i)
    (by intro n hn; rw [idem_mul_basis_mul_idem]; fin_cases i <;> fin_cases n <;> simp at hn ⊢)
@[simp, grind =] theorem endProjModLinearEquiv_symm_apply (i : Fin 4) (c : k) :
    (endProjModLinearEquiv k i).symm c = c • 𝟙 (projMod k i) := by
  fin_cases i <;> exact homOneDimEquiv_symm_eq k _ _ _ _ (by simp) c
@[simp, grind =] theorem endProjModLinearEquiv_id (i : Fin 4) :
    endProjModLinearEquiv k i (𝟙 (projMod k i)) = 1 := by
  simpa using (endProjModLinearEquiv k i).apply_symm_apply 1
/-- Every endomorphism $f : P_i \to P_i$ is a unique scalar multiple of $\mathrm{id}_{P_i}$. -/
theorem existsUnique_smul_id_projMod (i : Fin 4) (f : projMod k i ⟶ projMod k i) :
    ∃! c : k, f = c • 𝟙 (projMod k i) :=
  existsUnique_of_linearEquiv k _ _ (endProjModLinearEquiv_symm_apply k i) f
/-- $\dim_k \mathrm{Hom}_\Lambda(P_i, P_i) = 1$ for every $i \in \mathrm{Fin}\, 4$. -/
theorem finrank_hom_projMod_self (i : Fin 4) :
    Module.finrank k (projMod k i ⟶ projMod k i) = 1 :=
  finrank_one_of_equiv k (endProjModLinearEquiv k i)
/-- Ring isomorphism $\mathrm{End}_\Lambda(P_i) \simeq+* k$ for every $i \in \mathrm{Fin}\, 4$. -/
noncomputable def endProjModRingEquiv (i : Fin 4) : End (projMod k i) ≃+* k where
  toFun f := endProjModLinearEquiv k i f.asHom
  invFun c := End.of ((endProjModLinearEquiv k i).symm c)
  left_inv f := End.ext ((endProjModLinearEquiv k i).symm_apply_apply f.asHom)
  right_inv c := (endProjModLinearEquiv k i).apply_symm_apply c
  map_mul' f g := by
    obtain ⟨cf, hcf⟩ := (existsUnique_smul_id_projMod k i f.asHom).exists
    obtain ⟨cg, hcg⟩ := (existsUnique_smul_id_projMod k i g.asHom).exists
    change endProjModLinearEquiv k i (g.asHom ≫ f.asHom) =
      endProjModLinearEquiv k i f.asHom * endProjModLinearEquiv k i g.asHom
    rw [hcf, hcg, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm cg cf,
      map_smul, map_smul, map_smul, endProjModLinearEquiv_id]; simp
  map_add' f g := (endProjModLinearEquiv k i).map_add f.asHom g.asHom
/-- Unfolding lemma for `endProjModRingEquiv`. -/
lemma endProjModRingEquiv_def (i : Fin 4) (f : End (projMod k i)) :
    endProjModRingEquiv k i f = endProjModLinearEquiv k i f.asHom := rfl
/-- $\mathrm{End}_\Lambda(P_i)$ is a local ring for every $i \in \mathrm{Fin}\, 4$. -/
instance instIsLocalRingEndProjMod (i : Fin 4) : IsLocalRing (End (projMod k i)) :=
  have : Nontrivial (End (projMod k i)) := (endProjModRingEquiv k i).toEquiv.nontrivial
  IsLocalRing.of_surjective' (endProjModRingEquiv k i).symm.toRingHom
    (endProjModRingEquiv k i).symm.surjective
/-- Each projective module $P_{i+1}$ (`projMod k i`) is indecomposable in `ProjCat k`. -/
theorem indecomposable_projMod (i : Fin 4) : Indecomposable (projMod k i) :=
  (CategoryTheory.isLocalRing_end_iff_indecomposable k (projMod k i)).mp inferInstance
end HomSpaces

section HomVanishing
variable {k : Type u} [Field k]

/-- Vanishing $\mathrm{Hom}_\Lambda(P_4, P_1) = 0$ caused by $\alpha\beta\gamma = 0$. -/
theorem hom_P4_P1_eq_zero (f : P4 k ⟶ P1 k) : f = 0 := by
  apply (projHomEquivCorner k 3 0).injective; rw [map_zero]; apply Subtype.ext
  rw [corner_eq_basis_smul k 0 3 _ (projHomEquivCorner k 3 0 f).2]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [idem_mul_basis_mul_idem]; fin_cases m <;> simp

/-- Strict upward Hom vanishing: $\mathrm{Hom}_\Lambda(P_i, P_j) = 0$ whenever $i < j$. -/
theorem hom_projMod_eq_zero_of_lt {i j : Fin 4} (hij : i < j) (f : projMod k i ⟶ projMod k j) :
    f = 0 := by
  apply (projHomEquivCorner k i j).injective; rw [map_zero]; apply Subtype.ext
  rw [corner_eq_basis_smul k j i _ (projHomEquivCorner k i j f).2]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [idem_mul_basis_mul_idem]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (fin_cases m <;> simp)

end HomVanishing

section SimpleOneResolution
variable (k : Type u) [Field k]

/-- `P4 k ⟶ P1 k` is a subsingleton. -/
instance instSubsingletonHomP4P1 : Subsingleton (P4 k ⟶ P1 k) :=
  subsingleton_of_forall_eq 0 hom_P4_P1_eq_zero
/-- $\dim_k \mathrm{Hom}_\Lambda(P_4, P_1) = 0$. -/
theorem finrank_hom_P4_P1 : Module.finrank k (P4 k ⟶ P1 k) = 0 :=
  Module.finrank_zero_of_subsingleton
/-- Whenever $i < j$, `projMod k i ⟶ projMod k j` is a subsingleton. -/
theorem subsingleton_hom_projMod_of_lt {i j : Fin 4} (hij : i < j) :
    Subsingleton (projMod k i ⟶ projMod k j) :=
  subsingleton_of_forall_eq 0 (hom_projMod_eq_zero_of_lt hij)
/-- Whenever $i < j$, $\dim_k \mathrm{Hom}_\Lambda(P_i, P_j) = 0$. -/
theorem finrank_hom_projMod_of_lt {i j : Fin 4} (hij : i < j) :
    Module.finrank k (projMod k i ⟶ projMod k j) = 0 :=
  have := subsingleton_hom_projMod_of_lt k hij
  Module.finrank_zero_of_subsingleton

/-! ### 6. Simple Module $S_1$, Minimal Projective Resolution, and $\mathrm{pd}\, S_1$ -/

/-- Simple right $\Lambda$-module $S_1 = P_1 / \mathrm{im}(\alpha : P_2 \to P_1)$. -/
noncomputable def simpleOne : ModuleCat (CounterexampleAlg k)ᵐᵒᵖ :=
  ModuleCat.of (CounterexampleAlg k)ᵐᵒᵖ ((P1 k).obj ⧸ LinearMap.range (alphaHom k).hom.hom)
/-- Unfolding lemma for `simpleOne`. -/
lemma simpleOne_def : simpleOne k = ModuleCat.of (CounterexampleAlg k)ᵐᵒᵖ
    ((P1 k).obj ⧸ LinearMap.range (alphaHom k).hom.hom) := rfl
/-- Canonical quotient epimorphism $\pi : P_1 \to S_1$ in `ModuleCat (CounterexampleAlg k)ᵐᵒᵖ`. -/
noncomputable def piSimpleOne : (P1 k).obj ⟶ simpleOne k :=
  ModuleCat.ofHom (LinearMap.range (alphaHom k).hom.hom).mkQ
/-- Unfolding lemma for `piSimpleOne`. -/
lemma piSimpleOne_def :
    piSimpleOne k = ModuleCat.ofHom (LinearMap.range (alphaHom k).hom.hom).mkQ := rfl
/-- `piSimpleOne k : (P1 k).obj ⟶ simpleOne k` is an epimorphism. -/
instance instEpiPiSimpleOne : Epi (piSimpleOne k) :=
  (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
private lemma alpha_mul_p2_val (y : (P2 k).obj) :
    alpha k * y.1 = (counterexampleAlgBasis k).repr y.1 1 • alpha k +
      (counterexampleAlgBasis k).repr y.1 5 • (alpha k * beta k) := by
  conv_lhs => rw [p2_decompose k y]
  rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    alpha_mul_idem_one, alpha_mul_beta_mul_gamma_assoc_eq_zero, smul_zero, add_zero]
private lemma mem_range_alphaHom_iff (x : (P1 k).obj) :
    x ∈ LinearMap.range (alphaHom k).hom.hom ↔ (counterexampleAlgBasis k).repr x.1 0 = 0 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx0 ↦ ?_⟩
  · subst hy; change (counterexampleAlgBasis k).repr (alpha k * y.1) 0 = 0
    rw [alpha_mul_p2_val k y]; simp
  · have hxval := p1_decompose k x; rw [hx0, zero_smul, zero_add] at hxval
    refine ⟨⟨(counterexampleAlgBasis k).repr x.1 4 • idem k 1 +
        (counterexampleAlgBasis k).repr x.1 7 • beta k,
      mem_projSubmodule_iff.mpr (by rw [mul_add]; simp)⟩, Subtype.ext ?_⟩
    change alpha k * (_ + _) = x.1
    rw [mul_add, mul_smul_comm, mul_smul_comm, alpha_mul_idem_one, ← hxval]
/-- Generator $e_1 \in P_1$ typed directly in `(P1 k).obj`. -/
noncomputable def p1Gen : (P1 k).obj := ⟨idem k 0, idem_mem_projSubmodule k 0⟩
/-- Coordinate functional on `(P1 k).obj ⧸ LinearMap.range (alphaHom k).hom.hom`. -/
noncomputable def simpleOneQuotCoord :
    ((P1 k).obj ⧸ LinearMap.range (alphaHom k).hom.hom) →ₗ[k] k :=
  (((LinearMap.range (alphaHom k).hom.hom).restrictScalars k).liftQ (projCoord k 0 0)
    (by exact fun x hx ↦ (mem_range_alphaHom_iff k x).mp hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap
private lemma simpleOneQuot_left_inv (z : (P1 k).obj ⧸ LinearMap.range (alphaHom k).hom.hom) :
    Submodule.Quotient.mk (simpleOneQuotCoord k z • p1Gen k) = z := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [simpleOneQuotCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply,
    Submodule.Quotient.eq, mem_range_alphaHom_iff]
  have hsm := projMod_smul_val k (projCoord k 0 0 x) (p1Gen k)
  change (counterexampleAlgBasis k).repr ((projCoord k 0 0 x • p1Gen k).1 - x.1) 0 = 0
  rw [hsm, projCoord_apply]; simp [p1Gen]
private lemma simpleOneQuot_right_inv (c : k) :
    simpleOneQuotCoord k (Submodule.Quotient.mk (c • p1Gen k)) = c := by
  rw [simpleOneQuotCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply,
    (projCoord k 0 0).map_smul c (p1Gen k), projCoord_apply]; simp [p1Gen]
/-- $k$-linear isomorphism $S_1 \simeq_k k$ sending $\pi(e_1) \mapsto 1$. -/
noncomputable def simpleOneLinearEquiv : simpleOne k ≃ₗ[k] k where
  toLinearMap := simpleOneQuotCoord k
  invFun c := Submodule.Quotient.mk (c • p1Gen k)
  left_inv z := by exact simpleOneQuot_left_inv k z
  right_inv c := by exact simpleOneQuot_right_inv k c
/-- The simple module $S_1$ is finite-dimensional over $k$. -/
instance instFiniteDimensionalSimpleOne : FiniteDimensional k (simpleOne k) :=
  (simpleOneLinearEquiv k).symm.finiteDimensional
/-- The $k$-dimension of $S_1$ is $1$. -/
theorem finrank_simpleOne : Module.finrank k (simpleOne k) = 1 :=
  finrank_one_of_equiv k (simpleOneLinearEquiv k)
/-- $S_1$ is a simple right $\Lambda$-module. -/
instance instIsSimpleModuleSimpleOne : IsSimpleModule (CounterexampleAlg k)ᵐᵒᵖ (simpleOne k) := by
  have : Nontrivial (simpleOne k) := (simpleOneLinearEquiv k).toEquiv.nontrivial
  refine (isSimpleModule_iff (CounterexampleAlg k)ᵐᵒᵖ (simpleOne k)).mpr
    { eq_bot_or_eq_top := fun N ↦ ?_ }
  by_cases hN : ∀ x ∈ N, x = 0
  · exact Or.inl (eq_bot_iff.mpr fun x hx ↦ hN x hx)
  · push Not at hN; rcases hN with ⟨x₀, hx₀, hx₀ne⟩
    refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
    have hc0 : simpleOneLinearEquiv k x₀ ≠ 0 :=
      fun h0 ↦ hx₀ne ((simpleOneLinearEquiv k).injective (h0.trans (map_zero _).symm))
    let c : k := simpleOneLinearEquiv k y * (simpleOneLinearEquiv k x₀)⁻¹
    have hy : y = (algebraMap k (CounterexampleAlg k)ᵐᵒᵖ c) • x₀ :=
      (simpleOneLinearEquiv k).injective (by
        change simpleOneLinearEquiv k y = simpleOneLinearEquiv k (c • x₀)
        rw [(simpleOneLinearEquiv k).map_smul, smul_eq_mul, inv_mul_cancel_right₀ hc0])
    rw [hy]; exact N.smul_mem _ hx₀
/-- $\beta\gamma : P_4 \to P_2$ is injective (`Mono` in `ModuleCat (CounterexampleAlg k)ᵐᵒᵖ`). -/
instance instMonoBetaGammaHom : Mono (betaGammaHom k).hom := by
  rw [ModuleCat.mono_iff_injective]; intro x y hxy
  have hval : beta k * gamma k * x.1 = beta k * gamma k * y.1 := congrArg Subtype.val hxy
  rw [p4_decompose k x, p4_decompose k y, mul_smul_comm, mul_smul_comm, mul_assoc,
    gamma_mul_idem_three] at hval
  have hc : (counterexampleAlgBasis k).repr x.1 3 = (counterexampleAlgBasis k).repr y.1 3 := by
    simpa using congrArg (fun z ↦ (counterexampleAlgBasis k).repr z 8) hval
  apply Subtype.ext; rw [p4_decompose k x, p4_decompose k y, hc]
/-- Exactness at $P_2$: $\ker(\alpha : P_2 \to P_1) = \mathrm{im}(\beta\gamma : P_4 \to P_2)$. -/
theorem range_betaGammaHom_eq_ker_alphaHom :
    LinearMap.range (betaGammaHom k).hom.hom = LinearMap.ker (alphaHom k).hom.hom := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.mp (congrArg InducedCategory.Hom.hom (betaGammaHom_comp_alphaHom k))) x
  · rw [LinearMap.mem_ker] at hx; have hxval := p2_decompose k x
    have hax : alpha k * x.1 = 0 := congrArg Subtype.val hx; rw [alpha_mul_p2_val k x] at hax
    have hc0 : (counterexampleAlgBasis k).repr x.1 1 = 0 := by
      simpa using congrArg (fun z ↦ (counterexampleAlgBasis k).repr z 4) hax
    have hc1 : (counterexampleAlgBasis k).repr x.1 5 = 0 := by
      simpa using congrArg (fun z ↦ (counterexampleAlgBasis k).repr z 7) hax
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at hxval
    refine ⟨⟨(counterexampleAlgBasis k).repr x.1 8 • idem k 3,
      mem_projSubmodule_iff.mpr (by rw [mul_smul_comm, idem_mul_self])⟩, Subtype.ext ?_⟩
    change beta k * gamma k * ((counterexampleAlgBasis k).repr x.1 8 • idem k 3) = x.1
    rw [mul_smul_comm, mul_assoc, gamma_mul_idem_three, ← hxval]
/-- The composite $P_2 \xrightarrow{\alpha} P_1 \xrightarrow{\pi} S_1$ vanishes. -/
@[simp, grind =] theorem alphaHom_comp_piSimpleOne : (alphaHom k).hom ≫ piSimpleOne k = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
/-- Exactness of $P_4 \xrightarrow{\beta\gamma} P_2 \xrightarrow{\alpha} P_1$. -/
theorem exact_betaGammaHom_alphaHom :
    (ShortComplex.mk (betaGammaHom k).hom (alphaHom k).hom
      (congrArg InducedCategory.Hom.hom (betaGammaHom_comp_alphaHom k))).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (range_betaGammaHom_eq_ker_alphaHom k)
/-- Exactness of $P_2 \xrightarrow{\alpha} P_1 \xrightarrow{\pi} S_1$. -/
theorem exact_alphaHom_piSimpleOne :
    (ShortComplex.mk (alphaHom k).hom (piSimpleOne k) (alphaHom_comp_piSimpleOne k)).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    (Submodule.ker_mkQ (LinearMap.range (alphaHom k).hom.hom)).symm
/-- $\mathrm{im}(\alpha : P_2 \to P_1)$ is not projective as a right $\Lambda$-module. -/
theorem not_projective_range_alphaHom :
    ¬ Module.Projective (CounterexampleAlg k)ᵐᵒᵖ (LinearMap.range (alphaHom k).hom.hom) := by
  intro _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (alphaHom k).hom.hom.rangeRestrict
    LinearMap.id (LinearMap.surjective_rangeRestrict (alphaHom k).hom.hom)
  let aElem : LinearMap.range (alphaHom k).hom.hom :=
    ⟨⟨alpha k, mem_projSubmodule_iff.mpr (idem_zero_mul_alpha k)⟩,
      ⟨⟨idem k 1, idem_mem_projSubmodule k 1⟩, Subtype.ext (alpha_mul_idem_one k)⟩⟩
  have haKill : MulOpposite.op (beta k * gamma k) • aElem = 0 :=
    Subtype.ext <| Subtype.ext (alpha_mul_beta_mul_gamma_assoc_eq_zero k)
  let z : (P2 k).obj := s aElem
  have haz : alpha k * z.1 = alpha k :=
    congrArg Subtype.val (congrArg Subtype.val (LinearMap.congr_fun hs aElem))
  rw [alpha_mul_p2_val k z] at haz
  have hc0 : (counterexampleAlgBasis k).repr z.1 1 = 1 := by
    simpa using congrArg (fun w ↦ (counterexampleAlgBasis k).repr w 4) haz
  have hc1 : (counterexampleAlgBasis k).repr z.1 5 = 0 := by
    simpa using congrArg (fun w ↦ (counterexampleAlgBasis k).repr w 7) haz
  have hzmul : z.1 * (beta k * gamma k) = 0 := congrArg Subtype.val <| by
    change MulOpposite.op (beta k * gamma k) • s aElem = 0; rw [← s.map_smul, haKill, map_zero]
  have hzval := p2_decompose k z
  rw [hzval, hc0, hc1, one_smul, zero_smul, add_zero, add_mul, ← mul_assoc, idem_one_mul_beta,
    smul_mul_assoc, mul_assoc (beta k) (gamma k), ← mul_assoc (gamma k), gamma_mul_beta,
    zero_mul, mul_zero, smul_zero, add_zero] at hzmul
  exact beta_mul_gamma_ne_zero k hzmul
/-- The simple right $\Lambda$-module $S_1$ is not projective as a module. -/
theorem not_moduleProjective_simpleOne :
    ¬ Module.Projective (CounterexampleAlg k)ᵐᵒᵖ (simpleOne k) := by
  intro _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (piSimpleOne k).hom LinearMap.id
    (Submodule.mkQ_surjective (LinearMap.range (alphaHom k).hom.hom))
  let e1 : (P1 k).obj := p1Gen k; let s1 : simpleOne k := (piSimpleOne k).hom e1
  have hs1Kill : MulOpposite.op (alpha k) • s1 = 0 := by
    change (piSimpleOne k).hom (MulOpposite.op (alpha k) • e1) = 0
    refine (Submodule.Quotient.mk_eq_zero _).mpr ((mem_range_alphaHom_iff k _).mpr ?_)
    change (counterexampleAlgBasis k).repr (idem k 0 * alpha k) 0 = 0
    rw [idem_zero_mul_alpha]; simp
  let z : (P1 k).obj := s s1
  have hzmem : z - e1 ∈ LinearMap.range (alphaHom k).hom.hom :=
    (Submodule.Quotient.eq _).mp (LinearMap.congr_fun hs s1)
  have hz0 : (counterexampleAlgBasis k).repr z.1 0 = 1 := by
    have hsub := (mem_range_alphaHom_iff k (z - e1)).mp hzmem
    change (counterexampleAlgBasis k).repr (z.1 - idem k 0) 0 = 0 at hsub
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at hsub; simpa using hsub
  have hzval := p1_decompose k z; rw [hz0, one_smul] at hzval
  have hzmul : z.1 * alpha k = 0 := congrArg Subtype.val <| by
    change MulOpposite.op (alpha k) • s s1 = 0; rw [← s.map_smul, hs1Kill, map_zero]
  rw [hzval, add_mul, add_mul, idem_zero_mul_alpha, smul_mul_assoc, alpha_mul_alpha, smul_zero,
    add_zero, smul_mul_assoc, mul_assoc, beta_mul_alpha, mul_zero, smul_zero, add_zero] at hzmul
  exact alpha_ne_zero k hzmul
/-- The simple module $S_1$ is not a projective object of `ModuleCat (CounterexampleAlg k)ᵐᵒᵖ`. -/
theorem not_projective_simpleOne : ¬ CategoryTheory.Projective (simpleOne k) := fun hP ↦
  not_moduleProjective_simpleOne k (@ModuleCat.projective_of_module_projective _ _ _ _ hP)
/-- The projective dimension of the simple module $S_1$ is $2$. -/
theorem projectiveDimension_simpleOne : projectiveDimension (simpleOne k) = 2 := by
  let R := (CounterexampleAlg k)ᵐᵒᵖ
  have hstep1 := LinearMap.projectiveDimension_ker_add_one (R := R)
    (Submodule.mkQ_surjective (LinearMap.range (alphaHom k).hom.hom))
    (not_moduleProjective_simpleOne k)
  have hstep2 := LinearMap.projectiveDimension_ker_add_one (R := R)
    (LinearMap.surjective_rangeRestrict (alphaHom k).hom.hom) (not_projective_range_alphaHom k)
  have hker1 :=
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range (alphaHom k).hom.hom))).toModuleIso
  have hker2 :=
    (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict (alphaHom k).hom.hom)).toModuleIso
  have hinj := (ModuleCat.mono_iff_injective (betaGammaHom k).hom).mp inferInstance
  have hp4Iso : (P4 k).obj ≅ ModuleCat.of R (LinearMap.ker (alphaHom k).hom.hom) :=
    ((LinearEquiv.ofInjective (betaGammaHom k).hom.hom hinj).trans
      (LinearEquiv.ofEq _ _ (range_betaGammaHom_eq_ker_alphaHom k))).toModuleIso
  have hp4nz : ¬ IsZero (P4 k).obj := fun h0 ↦ idem_ne_zero k 3 <| congrArg Subtype.val
    ((ModuleCat.isZero_of_iff_subsingleton.mp h0).elim ⟨idem k 3, idem_mem_projSubmodule k 3⟩ 0)
  have hp4pd : projectiveDimension (P4 k).obj = 0 :=
    (projectiveDimension_eq_zero_iff (P4 k).obj).mpr ⟨inferInstance, hp4nz⟩
  rw [simpleOne_def, ← hstep1, projectiveDimension_eq_of_iso hker1, ← hstep2,
    projectiveDimension_eq_of_iso hker2, ← projectiveDimension_eq_of_iso hp4Iso, hp4pd]; rfl
/-- The projective dimension of $H^0(E) \cong S_1 \oplus P_3 \oplus P_3$ is $2$. -/
theorem projectiveDimension_simpleOne_biprod_P3_P3 :
    projectiveDimension (simpleOne k ⊞ (P3 k).obj ⊞ (P3 k).obj) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : WithBot ℕ∞) = (2 : ℕ) from rfl, projectiveDimension_le_iff]
    have hS : HasProjectiveDimensionLT (simpleOne k) 3 :=
      (projectiveDimension_le_iff (simpleOne k) 2).mp (by rw [projectiveDimension_simpleOne]; rfl)
    have hP := hasProjectiveDimensionLT_of_ge (P3 k).obj 1 3 (by omega)
    infer_instance
  · have hret : Retract (simpleOne k) (simpleOne k ⊞ (P3 k).obj ⊞ (P3 k).obj) :=
      ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
    exact (projectiveDimension_simpleOne k).symm.trans_le hret.projectiveDimension_le
end SimpleOneResolution

end Papers.arxiv_2609_02023
