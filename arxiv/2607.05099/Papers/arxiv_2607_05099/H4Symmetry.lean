module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2607_05099.H4Config

/-!
# The $H_4$ Line Graph $\Gamma$, Inner-Product Strata, and Weyl Symmetries

Formalizes the absolute inner product $|\langle L, M \rangle|$ (`lineAbsInner`), the five
inner-product strata `H4Stratum`, the $60$-vertex adjacency graph $\Gamma$ (`h4Graph` on `Fin 60`
and `h4LineGraph` on `h4Lines`), and an explicit computable action of the $H_4$ and $H_3$
coordinate/reflection symmetries (`H4Symm`) for Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic
density of zero-sum-free spherical sets* (`arXiv:2607.05099v2`).

## Main declarations

* `Papers.arxiv_2607_05099.lineAbsInner`, `Papers.arxiv_2607_05099.H4Stratum`,
  `Papers.arxiv_2607_05099.H4Stratum.val`,
  `Papers.arxiv_2607_05099.H4Stratum.val_injective`,
  `Papers.arxiv_2607_05099.stratum`, `Papers.arxiv_2607_05099.stratumRep`,
  `Papers.arxiv_2607_05099.lineAbsInner_eq_stratum_val`: exact five-stratum classification of
  absolute inner products among the `60` antipodal lines in $\mathcal{L}$.
* `Papers.arxiv_2607_05099.h4Graph`, `Papers.arxiv_2607_05099.h4LineGraph`,
  `Papers.arxiv_2607_05099.h4GraphIsoLineGraph`,
  `Papers.arxiv_2607_05099.h4Graph_adj_iff`: the `60`-vertex line graph $\Gamma$ joining
  distinct lines with $|\langle L, M \rangle| = 1 / 2$.
* `Papers.arxiv_2607_05099.H4Symm`, `Papers.arxiv_2607_05099.H4Symm.h4GraphIso`,
  `Papers.arxiv_2607_05099.H3Gen`, `Papers.arxiv_2607_05099.H4Gen`,
  `Papers.arxiv_2607_05099.exists_h4Symm_apply_zero`,
  `Papers.arxiv_2607_05099.exists_h4Symm_eq_zero`,
  `Papers.arxiv_2607_05099.exists_h4Symm_fix_zero_apply`,
  `Papers.arxiv_2607_05099.exists_h4Symm_pair`: orthogonal symmetries of $\mathcal{L}$ yielding
  transitivity on lines, $L_0$-stabilizer transitivity on each stratum, and pair transitivity on
  equal-stratum pairs.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 3 ($\Gamma$ and $|\langle L, M \rangle|$) and Appendix A (coordinate symmetries and
    line-stratum reductions): `lineAbsInner`, `H4Stratum`, `stratum`, `h4Graph`, `h4LineGraph`,
    `h4GraphIsoLineGraph`, `H4Symm`, `exists_h4Symm_apply_zero`, `exists_h4Symm_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Equiv Metric Set
open scoped InnerProductSpace

/-! ### 1. Absolute Inner Products, Five Strata, and the Line Graph $\Gamma$ -/

section StrataAndGraph

/-- Absolute inner product $|\langle L_i, L_j \rangle|$ between antipodal lines `i, j : Fin 60`.
-/
noncomputable def lineAbsInner (i j : Fin 60) : ℝ :=
  |⟪(lineVec i : EuclideanSpace ℝ (Fin 4)), (lineVec j : EuclideanSpace ℝ (Fin 4))⟫_ℝ|

/-- Definitional unfolding of `lineAbsInner`. -/
theorem lineAbsInner_def (i j : Fin 60) :
    lineAbsInner i j =
      |⟪(lineVec i : EuclideanSpace ℝ (Fin 4)), (lineVec j : EuclideanSpace ℝ (Fin 4))⟫_ℝ| := by
  rfl

/-- `lineAbsInner` expressed in `ZPhi` dot-product coordinates. -/
theorem lineAbsInner_eq_zphiToReal (i j : Fin 60) :
    lineAbsInner i j = |zphiToReal (dotZPhi (lineRepZ i) (lineRepZ j))| / 4 := by
  rw [lineAbsInner_def, coe_lineVec, coe_lineVec, inner_zphiVecToHalfSpace, abs_div,
    show |(4 : ℝ)| = 4 by norm_num]

/-- Symmetry of `lineAbsInner`. -/
theorem lineAbsInner_symm (i j : Fin 60) : lineAbsInner i j = lineAbsInner j i := by
  rw [lineAbsInner_def, lineAbsInner_def, real_inner_comm]

/-- Self-inner product `lineAbsInner i i = 1`. -/
@[simp]
theorem lineAbsInner_self (i : Fin 60) : lineAbsInner i i = 1 := by
  rw [lineAbsInner_def, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (lineVec i).2]
  norm_num

/-- `lineAbsInner i j` agrees with `|⟪x, y⟫|` for arbitrary representatives `x ∈ h4Line i` and
`y ∈ h4Line j`. -/
theorem lineAbsInner_eq_of_mem_h4Line {i j : Fin 60}
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ h4Line i) (hy : y ∈ h4Line j) :
    |⟪(x : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ| = lineAbsInner i j := by
  rcases mem_h4Line_iff.mp hx with rfl | rfl <;> rcases mem_h4Line_iff.mp hy with rfl | rfl <;>
    simp [lineAbsInner_def]

/-- The five possible absolute inner-product strata `{1, 1/2, 0, φ⁻¹/2, φ/2}` between pairs of
lines in $\mathcal{L}$. -/
inductive H4Stratum : Type
  | s1
  | sHalf
  | sZero
  | sPhiInvHalf
  | sPhiHalf
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of `H4Stratum`. -/
instance instFintypeH4Stratum : Fintype H4Stratum where
  elems := {.s1, .sHalf, .sZero, .sPhiInvHalf, .sPhiHalf}
  complete x := by cases x <;> decide

/-- Real numerical value of each `H4Stratum`. -/
@[expose] noncomputable def H4Stratum.val : H4Stratum → ℝ
  | .s1 => 1
  | .sHalf => 1 / 2
  | .sZero => 0
  | .sPhiInvHalf => Real.goldenRatio⁻¹ / 2
  | .sPhiHalf => Real.goldenRatio / 2

/-- Simplification of `H4Stratum.val` on `.s1`. -/
@[simp]
theorem H4Stratum.val_s1 : H4Stratum.s1.val = 1 := by rfl

/-- Simplification of `H4Stratum.val` on `.sHalf`. -/
@[simp]
theorem H4Stratum.val_sHalf : H4Stratum.sHalf.val = 1 / 2 := by rfl

/-- Simplification of `H4Stratum.val` on `.sZero`. -/
@[simp]
theorem H4Stratum.val_sZero : H4Stratum.sZero.val = 0 := by rfl

/-- Simplification of `H4Stratum.val` on `.sPhiInvHalf`. -/
@[simp]
theorem H4Stratum.val_sPhiInvHalf : H4Stratum.sPhiInvHalf.val = Real.goldenRatio⁻¹ / 2 := by rfl

/-- Simplification of `H4Stratum.val` on `.sPhiHalf`. -/
@[simp]
theorem H4Stratum.val_sPhiHalf : H4Stratum.sPhiHalf.val = Real.goldenRatio / 2 := by rfl

/-- Nonnegativity of `s.val` for every `s : H4Stratum`. -/
theorem H4Stratum.val_nonneg (s : H4Stratum) : 0 ≤ s.val := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  cases s <;> simp only [val_s1, val_sHalf, val_sZero, val_sPhiInvHalf, val_sPhiHalf] <;>
    positivity

/-- Strict chain `0 < φ⁻¹/2 < 1/2 < φ/2 < 1` separating the five stratum values. -/
private lemma goldenRatio_val_chain :
    (0 : ℝ) < Real.goldenRatio⁻¹ / 2 ∧
      Real.goldenRatio⁻¹ / 2 < 1 / 2 ∧
      (1 / 2 : ℝ) < Real.goldenRatio / 2 ∧
      Real.goldenRatio / 2 < 1 := by
  have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have h2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.one_sub_goldenConj.symm]
    ring
  rw [hinv]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Distinct `H4Stratum` constructors have distinct real values. -/
theorem H4Stratum.val_injective : Function.Injective H4Stratum.val := by
  obtain ⟨h01, h12, h23, h34⟩ := goldenRatio_val_chain
  intro s t h
  cases s <;> cases t <;>
    simp only [val_s1, val_sHalf, val_sZero, val_sPhiInvHalf, val_sPhiHalf] at h <;>
    first | rfl | linarith

/-- Equality of `H4Stratum.val` reduces to equality in `H4Stratum`. -/
@[simp]
theorem H4Stratum.val_inj {s t : H4Stratum} : s.val = t.val ↔ s = t :=
  H4Stratum.val_injective.eq_iff

/-- Exact `ZPhi` representative value `4 * (s.val)` in `ZPhi`. -/
@[expose] def stratumZPhi : H4Stratum → ZPhi
  | .s1 => 4
  | .sHalf => 2
  | .sZero => 0
  | .sPhiInvHalf => 2 * zphiPhiInv
  | .sPhiHalf => 2 * zphiPhi

/-- Real embedding of `stratumZPhi s` divided by `4` equals `s.val`. -/
theorem zphiToReal_stratumZPhi_div_four (s : H4Stratum) :
    zphiToReal (stratumZPhi s) / 4 = s.val := by
  cases s
  · simp [stratumZPhi, show zphiToReal 4 = 4 from map_ofNat zphiToReal 4]
  · simp [stratumZPhi, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2]; norm_num
  · simp [stratumZPhi]
  · simp [stratumZPhi, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2]; ring
  · simp [stratumZPhi, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2]; ring

/-- Decidable classification of a `ZPhi` dot product into the five `H4Stratum` values. -/
@[expose] def stratumOfZPhi (z : ZPhi) : H4Stratum :=
  if z == 4 || z == -4 then .s1
  else if z == 2 || z == -2 then .sHalf
  else if z == 0 then .sZero
  else if z == 2 * zphiPhiInv || z == -(2 * zphiPhiInv) then .sPhiInvHalf
  else .sPhiHalf

private lemma beq_or_neg_beq (z a : ZPhi) : ((-z == a) || (-z == -a)) = (z == a || z == -a) := by
  have h1 : (-z == a) = (z == -a) := Bool.eq_iff_iff.mpr (by simp [neg_eq_iff_eq_neg])
  have h2 : (-z == -a) = (z == a) := Bool.eq_iff_iff.mpr (by simp [neg_inj])
  rw [h1, h2, Bool.or_comm]

/-- `stratumOfZPhi` is invariant under negation. -/
@[simp]
theorem stratumOfZPhi_neg (z : ZPhi) : stratumOfZPhi (-z) = stratumOfZPhi z := by
  have h0 : (-z == (0 : ZPhi)) = (z == 0) := Bool.eq_iff_iff.mpr (by simp [neg_eq_zero])
  simp only [stratumOfZPhi, beq_or_neg_beq, h0]

/-- Stratum of the line pair `(i, j)`. -/
@[expose] def stratum (i j : Fin 60) : H4Stratum :=
  stratumOfZPhi (dotZPhi (lineRepZ i) (lineRepZ j))

/-- Symmetry of `stratum`. -/
theorem stratum_symm (i j : Fin 60) : stratum i j = stratum j i := by
  have hdot : dotZPhi (lineRepZ i) (lineRepZ j) = dotZPhi (lineRepZ j) (lineRepZ i) := by
    simp only [dotZPhi_def]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [stratum, stratum, hdot]

/-- Self-stratum `stratum i i` is `.s1`. -/
@[simp]
theorem stratum_self (i : Fin 60) : stratum i i = .s1 := by
  rw [stratum, dotZPhi_lineRepZ_self]
  decide

/-- Canonical representative line in `Fin 60` for each stratum relative to `0`. -/
@[expose] def stratumRep : H4Stratum → Fin 60
  | .s1 => 0
  | .sHalf => 4
  | .sZero => 1
  | .sPhiInvHalf => 32
  | .sPhiHalf => 28

/-- Stratum of `(0, stratumRep s)` equals `s`. -/
@[simp]
theorem stratum_zero_stratumRep (s : H4Stratum) : stratum 0 (stratumRep s) = s := by
  cases s <;> decide

/-- The $60$-vertex line graph $\Gamma$ on `Fin 60`, joining lines in stratum `.sHalf`. -/
def h4Graph : SimpleGraph (Fin 60) where
  Adj i j := stratum i j = .sHalf
  symm.symm _ _ h := by rwa [stratum_symm]
  loopless := ⟨fun i h ↦ by simp at h⟩

/-- Decidable adjacency instance for `h4Graph`. -/
instance instDecidableRelH4GraphAdj : DecidableRel h4Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (stratum i j = .sHalf))

/-- Definitional unfolding of `h4Graph` adjacency. -/
theorem h4Graph_def (i j : Fin 60) : h4Graph.Adj i j = (stratum i j = .sHalf) := by
  rfl

/-- The line graph $\Gamma$ directly on the canonical line set `h4Lines`, where two distinct lines
`L ≠ M` are adjacent iff `|⟪x, y⟫| = 1 / 2` for `x ∈ L` and `y ∈ M`. -/
def h4LineGraph : SimpleGraph h4Lines where
  Adj L M := L ≠ M ∧
    ∃ x ∈ L.1, ∃ y ∈ M.1,
      |⟪(x : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ| = 1 / 2
  symm.symm _ _ h := ⟨h.1.symm, let ⟨x, hx, y, hy, hxy⟩ := h.2; ⟨y, hy, x, hx, by
    rwa [real_inner_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `h4LineGraph` adjacency. -/
theorem h4LineGraph_def (L M : h4Lines) :
    h4LineGraph.Adj L M =
      (L ≠ M ∧ ∃ x ∈ L.1, ∃ y ∈ M.1,
        |⟪(x : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ| = 1 / 2) := by
  rfl

end StrataAndGraph

/-! ### 2. Orthogonal Symmetries of the $H_4$ Line Configuration -/

section Symmetries

/-- An orthogonal symmetry of $\mathbb{R}^4$ preserving the $H_4$ line family $\mathcal{L}$,
together with its induced permutation of `Fin 60`. -/
structure H4Symm where
  /-- Ambient orthogonal transformation of $\mathbb{R}^4$. -/
  toEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)
  /-- Induced permutation on line indices `Fin 60`. -/
  perm : Equiv.Perm (Fin 60)
  /-- Action on canonical line vectors `lineVec i` up to sign. -/
  map_lineVec : ∀ i : Fin 60,
    Convex.toHomeomorphSphere toEquiv (lineVec i) = lineVec (perm i) ∨
      Convex.toHomeomorphSphere toEquiv (lineVec i) = -lineVec (perm i)

/-- Identity symmetry in `H4Symm`. -/
noncomputable def H4Symm.refl : H4Symm where
  toEquiv := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))
  perm := Equiv.refl (Fin 60)
  map_lineVec _ := Or.inl (Subtype.ext rfl)

/-- Permutation of `H4Symm.refl` is the identity equivalence. -/
@[simp]
theorem H4Symm.refl_perm : H4Symm.refl.perm = Equiv.refl (Fin 60) := by
  unfold H4Symm.refl
  rfl

/-- Composition of two symmetries (`g₂ ∘ g₁`) in `H4Symm`. -/
noncomputable def H4Symm.trans (g₁ g₂ : H4Symm) : H4Symm where
  toEquiv := g₁.toEquiv.trans g₂.toEquiv
  perm := g₁.perm.trans g₂.perm
  map_lineVec i := by
    have hcomp : Convex.toHomeomorphSphere (g₁.toEquiv.trans g₂.toEquiv) (lineVec i) =
        Convex.toHomeomorphSphere g₂.toEquiv
          (Convex.toHomeomorphSphere g₁.toEquiv (lineVec i)) :=
      Subtype.ext rfl
    have hneg : Convex.toHomeomorphSphere g₂.toEquiv (-lineVec (g₁.perm i)) =
        -(Convex.toHomeomorphSphere g₂.toEquiv (lineVec (g₁.perm i))) := by
      apply Subtype.ext
      simp [Convex.toHomeomorphSphere_apply]
    change Convex.toHomeomorphSphere (g₁.toEquiv.trans g₂.toEquiv) (lineVec i) =
        lineVec (g₂.perm (g₁.perm i)) ∨
      Convex.toHomeomorphSphere (g₁.toEquiv.trans g₂.toEquiv) (lineVec i) =
        -lineVec (g₂.perm (g₁.perm i))
    rw [hcomp]
    rcases g₁.map_lineVec i with h1 | h1
    · rw [h1]
      exact g₂.map_lineVec (g₁.perm i)
    · rw [h1, hneg]
      rcases g₂.map_lineVec (g₁.perm i) with h2 | h2
      · exact Or.inr (by rw [h2])
      · exact Or.inl (by rw [h2, neg_neg])

/-- Permutation of `g₁.trans g₂` is `g₁.perm.trans g₂.perm`. -/
@[simp]
theorem H4Symm.trans_perm (g₁ g₂ : H4Symm) : (g₁.trans g₂).perm = g₁.perm.trans g₂.perm := by
  unfold H4Symm.trans
  rfl

/-- Inverse symmetry in `H4Symm`. -/
noncomputable def H4Symm.symm (g : H4Symm) : H4Symm where
  toEquiv := g.toEquiv.symm
  perm := g.perm.symm
  map_lineVec i := by
    set j := g.perm.symm i
    have hperm : g.perm j = i := g.perm.apply_symm_apply i
    rcases g.map_lineVec j with h | h <;> rw [hperm] at h
    · refine Or.inl (Subtype.ext ?_)
      have hv := congrArg Subtype.val h
      simp only [Convex.toHomeomorphSphere_apply] at hv ⊢
      exact (g.toEquiv.symm_apply_eq.mpr hv.symm)
    · refine Or.inr (Subtype.ext ?_)
      have hv := congrArg Subtype.val h
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hv ⊢
      calc g.toEquiv.symm (lineVec i : EuclideanSpace ℝ (Fin 4))
          = g.toEquiv.symm (-(-lineVec i : EuclideanSpace ℝ (Fin 4))) := by rw [neg_neg]
        _ = g.toEquiv.symm (-g.toEquiv (lineVec j : EuclideanSpace ℝ (Fin 4))) := by rw [hv]
        _ = -(lineVec j : EuclideanSpace ℝ (Fin 4)) := by simp

/-- Permutation of `g.symm` is `g.perm.symm`. -/
@[simp]
theorem H4Symm.symm_perm (g : H4Symm) : g.symm.perm = g.perm.symm := by
  unfold H4Symm.symm
  rfl

/-- Ambient linear isometric equivalence of `g.symm` is `g.toEquiv.symm`. -/
@[simp]
theorem H4Symm.symm_toEquiv (g : H4Symm) : g.symm.toEquiv = g.toEquiv.symm := by
  unfold H4Symm.symm
  rfl

/-- Every `g : H4Symm` preserves `lineAbsInner`. -/
theorem H4Symm.lineAbsInner_perm (g : H4Symm) (i j : Fin 60) :
    lineAbsInner (g.perm i) (g.perm j) = lineAbsInner i j := by
  have hi : |⟪(g.toEquiv (lineVec i) : EuclideanSpace ℝ (Fin 4)),
      (g.toEquiv (lineVec j) : EuclideanSpace ℝ (Fin 4))⟫_ℝ| =
        lineAbsInner (g.perm i) (g.perm j) := by
    rcases g.map_lineVec i with hi' | hi' <;> rcases g.map_lineVec j with hj' | hj'
    · have hi0 := congrArg Subtype.val hi'; have hj0 := congrArg Subtype.val hj'
      simp only [Convex.toHomeomorphSphere_apply] at hi0 hj0
      rw [hi0, hj0, lineAbsInner_def]
    · have hi0 := congrArg Subtype.val hi'; have hj0 := congrArg Subtype.val hj'
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      rw [hi0, hj0, inner_neg_right, abs_neg, lineAbsInner_def]
    · have hi0 := congrArg Subtype.val hi'; have hj0 := congrArg Subtype.val hj'
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      rw [hi0, hj0, inner_neg_left, abs_neg, lineAbsInner_def]
    · have hi0 := congrArg Subtype.val hi'; have hj0 := congrArg Subtype.val hj'
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      rw [hi0, hj0, inner_neg_left, inner_neg_right, neg_neg, lineAbsInner_def]
  rw [← hi, g.toEquiv.inner_map_map, lineAbsInner_def]

private lemma dotZPhi_perm_eq_or_neg (g : H4Symm) (i j : Fin 60) :
    dotZPhi (lineRepZ (g.perm i)) (lineRepZ (g.perm j)) = dotZPhi (lineRepZ i) (lineRepZ j) ∨
      dotZPhi (lineRepZ (g.perm i)) (lineRepZ (g.perm j)) =
        -dotZPhi (lineRepZ i) (lineRepZ j) := by
  have hinner :
      ⟪(lineVec (g.perm i) : EuclideanSpace ℝ (Fin 4)),
        (lineVec (g.perm j) : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
        ⟪(lineVec i : EuclideanSpace ℝ (Fin 4)), (lineVec j : EuclideanSpace ℝ (Fin 4))⟫_ℝ ∨
      ⟪(lineVec (g.perm i) : EuclideanSpace ℝ (Fin 4)),
        (lineVec (g.perm j) : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
        -⟪(lineVec i : EuclideanSpace ℝ (Fin 4)), (lineVec j : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
    have hinv : ⟪(g.toEquiv (lineVec i) : EuclideanSpace ℝ (Fin 4)),
        (g.toEquiv (lineVec j) : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
        ⟪(lineVec i : EuclideanSpace ℝ (Fin 4)), (lineVec j : EuclideanSpace ℝ (Fin 4))⟫_ℝ :=
      g.toEquiv.inner_map_map _ _
    rcases g.map_lineVec i with hi | hi <;> rcases g.map_lineVec j with hj | hj
    · have hi0 := congrArg Subtype.val hi; have hj0 := congrArg Subtype.val hj
      simp only [Convex.toHomeomorphSphere_apply] at hi0 hj0
      exact Or.inl (by rw [← hi0, ← hj0, hinv])
    · have hi0 := congrArg Subtype.val hi; have hj0 := congrArg Subtype.val hj
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      refine Or.inr ?_
      have hj0' : (lineVec (g.perm j) : EuclideanSpace ℝ (Fin 4)) =
          -(g.toEquiv (lineVec j : EuclideanSpace ℝ (Fin 4))) :=
        (neg_neg _).symm.trans (congrArg Neg.neg hj0.symm)
      rw [← hi0, hj0', inner_neg_right, hinv]
    · have hi0 := congrArg Subtype.val hi; have hj0 := congrArg Subtype.val hj
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      refine Or.inr ?_
      have hi0' : (lineVec (g.perm i) : EuclideanSpace ℝ (Fin 4)) =
          -(g.toEquiv (lineVec i : EuclideanSpace ℝ (Fin 4))) :=
        (neg_neg _).symm.trans (congrArg Neg.neg hi0.symm)
      rw [hi0', ← hj0, inner_neg_left, hinv]
    · have hi0 := congrArg Subtype.val hi; have hj0 := congrArg Subtype.val hj
      simp only [Convex.toHomeomorphSphere_apply, coe_neg_sphere] at hi0 hj0
      refine Or.inl ?_
      have hi0' : (lineVec (g.perm i) : EuclideanSpace ℝ (Fin 4)) =
          -(g.toEquiv (lineVec i : EuclideanSpace ℝ (Fin 4))) :=
        (neg_neg _).symm.trans (congrArg Neg.neg hi0.symm)
      have hj0' : (lineVec (g.perm j) : EuclideanSpace ℝ (Fin 4)) =
          -(g.toEquiv (lineVec j : EuclideanSpace ℝ (Fin 4))) :=
        (neg_neg _).symm.trans (congrArg Neg.neg hj0.symm)
      rw [hi0', hj0', inner_neg_left, inner_neg_right, neg_neg, hinv]
  simp only [coe_lineVec, inner_zphiVecToHalfSpace] at hinner
  rcases hinner with h | h
  · left
    exact zphiToReal_injective (by linarith)
  · right
    refine zphiToReal_injective ?_
    rw [map_neg]
    linarith

/-- Every `g : H4Symm` preserves `stratum`. -/
@[simp]
theorem H4Symm.stratum_perm (g : H4Symm) (i j : Fin 60) :
    stratum (g.perm i) (g.perm j) = stratum i j := by
  rcases dotZPhi_perm_eq_or_neg g i j with h | h
  · simp [stratum, h]
  · simp [stratum, h]

/-- Every `g : H4Symm` induces an automorphism of `h4Graph`. -/
theorem H4Symm.h4Graph_adj_perm (g : H4Symm) (i j : Fin 60) :
    h4Graph.Adj (g.perm i) (g.perm j) ↔ h4Graph.Adj i j := by
  simp [h4Graph_def]

/-- Graph automorphism of `h4Graph` associated to `g : H4Symm`. -/
def H4Symm.h4GraphIso (g : H4Symm) : h4Graph ≃g h4Graph where
  toEquiv := g.perm
  map_rel_iff' := g.h4Graph_adj_perm _ _

end Symmetries

/-! ### 3. Explicit Computable Weyl Generators ($W(H_3)$ and $W(H_4)$) and Transitivity -/

section WeylGenerators

/-- Exact halving `(re / 2, im / 2)` on `ZPhi`. -/
@[expose] def halfZ (z : ZPhi) : ZPhi := ⟨z.re / 2, z.im / 2⟩

/-- Reflection of a `Fin 4 → ZPhi` vector across `lineVec r` (when dot product is even). -/
@[expose] def reflectLineZ (r : Fin 60) (v : Fin 4 → ZPhi) : Fin 4 → ZPhi :=
  let hd := halfZ (dotZPhi v (lineRepZ r))
  fun i ↦ v i - hd * lineRepZ r i

/-- Even coordinate permutation `alt4Perm t` acting on `Fin 4 → ZPhi`. -/
@[expose] def altVec (t : Fin 12) (v : Fin 4 → ZPhi) : Fin 4 → ZPhi :=
  fun i ↦ v ((alt4Perm t).symm i)

/-- Inverse of `altVec t` acting on `Fin 4 → ZPhi`. -/
@[expose] def altInvVec (t : Fin 12) (v : Fin 4 → ZPhi) : Fin 4 → ZPhi :=
  fun i ↦ v (alt4Perm t i)

/-- Line-index permutation induced by an exact `Fin 4 → ZPhi` operator `T`. -/
@[expose] def linePermFun (T : (Fin 4 → ZPhi) → (Fin 4 → ZPhi)) (i : Fin 60) : Fin 60 :=
  ((findLineZ (T (lineRepZ i))).map Prod.fst).getD 0

private noncomputable def h4SymmOfReflect (r : Fin 60)
    (heven : ∀ i : Fin 60,
      2 * halfZ (dotZPhi (lineRepZ i) (lineRepZ r)) = dotZPhi (lineRepZ i) (lineRepZ r))
    (hinv : ∀ i : Fin 60, linePermFun (reflectLineZ r) (linePermFun (reflectLineZ r) i) = i)
    (hrep : ∀ i : Fin 60,
      reflectLineZ r (lineRepZ i) = lineRepZ (linePermFun (reflectLineZ r) i) ∨
        reflectLineZ r (lineRepZ i) = -lineRepZ (linePermFun (reflectLineZ r) i)) :
    H4Symm where
  toEquiv := Submodule.reflection (ℝ ∙ (lineVec r : EuclideanSpace ℝ (Fin 4)))ᗮ
  perm := ⟨linePermFun (reflectLineZ r), linePermFun (reflectLineZ r), hinv, hinv⟩
  map_lineVec i := by
    have hnorm : ‖(lineVec r : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (lineVec r).2
    have heven_r : zphiToReal (dotZPhi (lineRepZ i) (lineRepZ r)) =
        2 * zphiToReal (halfZ (dotZPhi (lineRepZ i) (lineRepZ r))) := by
      have hcon := congrArg zphiToReal (heven i)
      rw [map_mul, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2] at hcon
      exact hcon.symm
    have hinner :
        2 * ⟪(lineVec r : EuclideanSpace ℝ (Fin 4)), (lineVec i : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
          zphiToReal (halfZ (dotZPhi (lineRepZ i) (lineRepZ r))) := by
      rw [real_inner_comm, coe_lineVec, coe_lineVec, inner_zphiVecToHalfSpace, heven_r]
      ring
    have hrefl :
        (Submodule.reflection (ℝ ∙ (lineVec r : EuclideanSpace ℝ (Fin 4)))ᗮ
          (lineVec i : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4)) =
          zphiVecToHalfSpace (reflectLineZ r (lineRepZ i)) := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hnorm]
      simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, two_smul, neg_sub]
      have hsub :
          zphiVecToHalfSpace (lineRepZ i) -
            zphiToReal (halfZ (dotZPhi (lineRepZ i) (lineRepZ r))) •
              zphiVecToHalfSpace (lineRepZ r) =
            zphiVecToHalfSpace (reflectLineZ r (lineRepZ i)) := by
        rw [← zphiVecToHalfSpace_smul, ← zphiVecToHalfSpace_sub]
        rfl
      rw [← hsub, ← coe_lineVec i, ← coe_lineVec r, ← hinner]
      simp only [two_mul, add_smul]
    rcases hrep i with h | h
    · left
      apply Subtype.ext
      change (Submodule.reflection (ℝ ∙ (lineVec r : EuclideanSpace ℝ (Fin 4)))ᗮ
        (lineVec i : EuclideanSpace ℝ (Fin 4))) =
        (lineVec (linePermFun (reflectLineZ r) i) : EuclideanSpace ℝ (Fin 4))
      rw [hrefl, h, coe_lineVec]
    · right
      apply Subtype.ext
      change (Submodule.reflection (ℝ ∙ (lineVec r : EuclideanSpace ℝ (Fin 4)))ᗮ
        (lineVec i : EuclideanSpace ℝ (Fin 4))) =
        -(lineVec (linePermFun (reflectLineZ r) i) : EuclideanSpace ℝ (Fin 4))
      rw [hrefl, h, zphiVecToHalfSpace_neg, coe_lineVec]

private noncomputable def h4SymmOfAlt (t : Fin 12)
    (hleft : ∀ i : Fin 60, linePermFun (altInvVec t) (linePermFun (altVec t) i) = i)
    (hright : ∀ i : Fin 60, linePermFun (altVec t) (linePermFun (altInvVec t) i) = i)
    (hrep : ∀ i : Fin 60,
      altVec t (lineRepZ i) = lineRepZ (linePermFun (altVec t) i) ∨
        altVec t (lineRepZ i) = -lineRepZ (linePermFun (altVec t) i)) :
    H4Symm where
  toEquiv := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t)
  perm := ⟨linePermFun (altVec t), linePermFun (altInvVec t), hleft, hright⟩
  map_lineVec i := by
    have heq :
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t)
          (lineVec i : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4)) =
          zphiVecToHalfSpace (altVec t (lineRepZ i)) := by
      ext k
      rw [LinearIsometryEquiv.piLpCongrLeft_apply]
      simp [coe_lineVec, altVec]
    rcases hrep i with h | h
    · left
      apply Subtype.ext
      change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t)
        (lineVec i : EuclideanSpace ℝ (Fin 4))) =
        (lineVec (linePermFun (altVec t) i) : EuclideanSpace ℝ (Fin 4))
      rw [heq, h, coe_lineVec]
    · right
      apply Subtype.ext
      change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t)
        (lineVec i : EuclideanSpace ℝ (Fin 4))) =
        -(lineVec (linePermFun (altVec t) i) : EuclideanSpace ℝ (Fin 4))
      rw [heq, h, zphiVecToHalfSpace_neg, coe_lineVec]

/-- Generators of the $L_0$-stabilizer $W(H_3) \le W(H_4)$. -/
inductive H3Gen : Type
  | alt1
  | alt2
  | flip1
  | flip2
  | flip3
  | r3
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of `H3Gen`. -/
instance instFintypeH3Gen : Fintype H3Gen where
  elems := {.alt1, .alt2, .flip1, .flip2, .flip3, .r3}
  complete x := by cases x <;> decide

/-- Generators of $W(H_4)$ acting on $\mathcal{L}$. -/
inductive H4Gen : Type
  | ofH3 (g : H3Gen)
  | alt3
  | alt6
  | alt9
  | r1
  | r2
  deriving DecidableEq, Repr

/-- Explicit line-index permutation of each `H3Gen`. -/
@[expose] def H3Gen.permFun : H3Gen → Fin 60 → Fin 60
  | .alt1 => linePermFun (altVec 1)
  | .alt2 => linePermFun (altVec 2)
  | .flip1 => linePermFun (reflectLineZ 1)
  | .flip2 => linePermFun (reflectLineZ 2)
  | .flip3 => linePermFun (reflectLineZ 3)
  | .r3 => linePermFun (reflectLineZ 12)

/-- Explicit line-index permutation of each `H4Gen`. -/
@[expose] def H4Gen.permFun : H4Gen → Fin 60 → Fin 60
  | .ofH3 g => g.permFun
  | .alt3 => linePermFun (altVec 3)
  | .alt6 => linePermFun (altVec 6)
  | .alt9 => linePermFun (altVec 9)
  | .r1 => linePermFun (reflectLineZ 11)
  | .r2 => linePermFun (reflectLineZ 27)

/-- Orthogonal symmetry `H4Symm` associated to `g : H3Gen`. -/
noncomputable def H3Gen.toSymm : H3Gen → H4Symm
  | .alt1 => h4SymmOfAlt 1 (by decide) (by decide) (by decide)
  | .alt2 => h4SymmOfAlt 2 (by decide) (by decide) (by decide)
  | .flip1 => h4SymmOfReflect 1 (by decide) (by decide) (by decide)
  | .flip2 => h4SymmOfReflect 2 (by decide) (by decide) (by decide)
  | .flip3 => h4SymmOfReflect 3 (by decide) (by decide) (by decide)
  | .r3 => h4SymmOfReflect 12 (by decide) (by decide) (by decide)

/-- Orthogonal symmetry `H4Symm` associated to `g : H4Gen`. -/
noncomputable def H4Gen.toSymm : H4Gen → H4Symm
  | .ofH3 g => g.toSymm
  | .alt3 => h4SymmOfAlt 3 (by decide) (by decide) (by decide)
  | .alt6 => h4SymmOfAlt 6 (by decide) (by decide) (by decide)
  | .alt9 => h4SymmOfAlt 9 (by decide) (by decide) (by decide)
  | .r1 => h4SymmOfReflect 11 (by decide) (by decide) (by decide)
  | .r2 => h4SymmOfReflect 27 (by decide) (by decide) (by decide)

/-- Permutation induced by `g.toSymm` agrees with `g.permFun`. -/
theorem H3Gen.toSymm_perm (g : H3Gen) (i : Fin 60) : g.toSymm.perm i = g.permFun i := by
  cases g <;> rfl

/-- Permutation induced by `g.toSymm` agrees with `g.permFun` on `H4Gen`. -/
theorem H4Gen.toSymm_perm (g : H4Gen) (i : Fin 60) : g.toSymm.perm i = g.permFun i := by
  cases g with
  | ofH3 g => exact g.toSymm_perm i
  | _ => rfl

/-- Evaluate a word of `H3Gen` generators left-to-right to an `H4Symm`. -/
noncomputable def evalH3Word (w : List H3Gen) : H4Symm :=
  w.foldl (fun acc g ↦ acc.trans g.toSymm) H4Symm.refl

/-- Evaluate a word of `H4Gen` generators left-to-right to an `H4Symm`. -/
noncomputable def evalH4Word (w : List H4Gen) : H4Symm :=
  w.foldl (fun acc g ↦ acc.trans g.toSymm) H4Symm.refl

/-- Pure line-index action of a word of `H3Gen` generators. -/
@[expose] def evalH3Perm (w : List H3Gen) (i : Fin 60) : Fin 60 :=
  w.foldl (fun x g ↦ g.permFun x) i

/-- Pure line-index action of a word of `H4Gen` generators. -/
@[expose] def evalH4Perm (w : List H4Gen) (i : Fin 60) : Fin 60 :=
  w.foldl (fun x g ↦ g.permFun x) i

/-- Line permutation induced by `evalH3Word w` equals `evalH3Perm w`. -/
theorem evalH3Word_perm (w : List H3Gen) (i : Fin 60) :
    (evalH3Word w).perm i = evalH3Perm w i := by
  suffices h : ∀ (acc : H4Symm) (w : List H3Gen),
      (w.foldl (fun a g ↦ a.trans g.toSymm) acc).perm i =
        w.foldl (fun x g ↦ g.permFun x) (acc.perm i) from
    h H4Symm.refl w
  intro acc w
  induction w generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    change g.toSymm.perm (acc.perm i) = g.permFun (acc.perm i)
    exact g.toSymm_perm (acc.perm i)

private lemma evalH4Word_perm (w : List H4Gen) (i : Fin 60) :
    (evalH4Word w).perm i = evalH4Perm w i := by
  suffices h : ∀ (acc : H4Symm) (w : List H4Gen),
      (w.foldl (fun a g ↦ a.trans g.toSymm) acc).perm i =
        w.foldl (fun x g ↦ g.permFun x) (acc.perm i) from
    h H4Symm.refl w
  intro acc w
  induction w generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    change g.toSymm.perm (acc.perm i) = g.permFun (acc.perm i)
    exact g.toSymm_perm (acc.perm i)

/-- Every `H3Gen` generator fixes line `0` (`L_0 = ⟨(1, 0, 0, 0)⟩`). -/
private lemma h3Gen_fix_zero : ∀ g : H3Gen, g.permFun 0 = 0 := by
  decide

/-- Every word in `H3Gen` fixes line `0`. -/
theorem evalH3Perm_fix_zero (w : List H3Gen) : evalH3Perm w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalH3Perm, List.foldl_cons]
    have hcons : ∀ (w : List H3Gen) (x : Fin 60),
        w.foldl (fun y a ↦ a.permFun y) x = evalH3Perm w x := fun _ _ ↦ rfl
    rw [hcons, h3Gen_fix_zero g]
    exact ih

/-- Explicit $W(H_4)$-words mapping line `0` to each `k : Fin 60`. -/
@[expose] def h4WordList : List (List H4Gen) :=
  [ [], [.alt3], [.alt6], [.alt9], [.r1], [.r1, .ofH3 .flip3], [.r1, .ofH3 .flip2],
    [.alt3, .r1], [.r1, .ofH3 .flip1], [.alt6, .r1], [.alt9, .r1],
    [.alt3, .r1, .ofH3 .flip1], [.r2, .alt3], [.alt3, .ofH3 .r3, .ofH3 .flip2],
    [.alt3, .ofH3 .r3, .ofH3 .flip3], [.alt3, .ofH3 .r3], [.r2, .alt6],
    [.alt9, .ofH3 .r3, .ofH3 .flip2], [.alt9, .ofH3 .r3],
    [.alt3, .ofH3 .r3, .ofH3 .alt1], [.alt6, .ofH3 .r3],
    [.alt6, .ofH3 .r3, .ofH3 .flip2], [.alt6, .ofH3 .r3, .ofH3 .flip1],
    [.alt6, .r2, .alt6], [.r2], [.r2, .ofH3 .flip2], [.r2, .ofH3 .flip3],
    [.alt3, .ofH3 .r3, .alt3], [.alt6, .ofH3 .r3, .alt3],
    [.alt9, .r2, .ofH3 .flip2], [.alt9, .r2], [.alt9, .r2, .ofH3 .flip3],
    [.alt6, .r2, .ofH3 .flip3], [.alt6, .r2, .ofH3 .flip2],
    [.alt9, .ofH3 .r3, .alt3], [.alt6, .r2], [.r2, .ofH3 .alt1],
    [.alt3, .r1, .ofH3 .r3], [.r1, .ofH3 .flip1, .ofH3 .r3],
    [.alt3, .ofH3 .r3, .alt6], [.r2, .alt6, .alt6], [.alt3, .r1, .r2],
    [.alt9, .ofH3 .r3, .alt6], [.alt6, .r2, .ofH3 .alt1],
    [.alt6, .ofH3 .r3, .alt6], [.r2, .r1], [.alt9, .r2, .ofH3 .alt1],
    [.r2, .alt6, .r2], [.r1, .r2, .alt6], [.r1, .ofH3 .r3, .ofH3 .flip2],
    [.r1, .ofH3 .r3, .ofH3 .flip1], [.r1, .ofH3 .r3], [.r1, .r2],
    [.r1, .r2, .ofH3 .flip2], [.r2, .alt6, .r1], [.r1, .ofH3 .flip1, .r2],
    [.r2, .alt6, .alt9], [.r2, .r1, .alt3], [.alt3, .ofH3 .r3, .r1],
    [.r1, .ofH3 .r3, .alt6] ]

/-- Explicit $W(H_3)$-words (fixing `0`) mapping each stratum representative to `k : Fin 60`. -/
@[expose] def h3WordList : List (List H3Gen) :=
  [ [], [], [.alt1], [.alt2], [], [.flip3], [.flip2], [.flip2, .flip3], [.flip1],
    [.flip1, .flip3], [.flip1, .flip2], [.flip1, .flip2, .flip3], [.r3, .flip1],
    [.r3, .flip2], [.r3, .flip3], [.r3], [.alt1, .r3, .alt2], [.alt2, .r3, .flip2],
    [.alt2, .r3], [.r3, .alt1], [.alt1, .r3], [.alt1, .r3, .flip2], [.alt1, .r3, .flip1],
    [.r3, .alt2], [.flip1, .flip2, .r3], [.flip3, .r3, .flip3], [.flip1, .r3, .alt2],
    [.flip3, .r3], [], [.flip3], [.alt2, .r3], [.flip2], [], [.alt2, .r3], [.flip2],
    [.flip3], [.flip1, .r3, .flip1], [.flip2, .flip3, .r3], [.flip1, .r3], [.r3, .alt2],
    [.alt1], [.flip3, .r3], [.alt1, .flip3], [.alt1, .flip1], [.alt1], [.alt1, .flip1],
    [.flip3, .r3], [.alt1, .flip3], [.r3, .flip1, .flip2], [.r3, .flip2], [.r3, .flip1],
    [.r3], [.alt2], [.alt2, .flip2], [.r3], [.alt2, .flip1], [.alt2], [.r3],
    [.alt2, .flip1], [.alt2, .flip2] ]

private lemma evalH4Perm_h4WordList :
    ∀ k : Fin 60, evalH4Perm (h4WordList[k.1]'(by exact k.2)) 0 = k := by
  decide

/-- Each word in `h3WordList` maps the corresponding stratum representative to `k`. -/
theorem evalH3Perm_h3WordList :
    ∀ k : Fin 60,
      evalH3Perm (h3WordList[k.1]'(by exact k.2)) (stratumRep (stratum 0 k)) = k := by
  decide

/-- For every line `i : Fin 60`, there exists an `H4Symm` sending line `0` to line `i`. -/
theorem exists_h4Symm_apply_zero (i : Fin 60) : ∃ g : H4Symm, g.perm 0 = i :=
  ⟨evalH4Word (h4WordList[i.1]'(by exact i.2)), by
    rw [evalH4Word_perm]
    exact evalH4Perm_h4WordList i⟩

/-- For every line `i : Fin 60`, there exists an `H4Symm` sending line `i` to line `0`. -/
theorem exists_h4Symm_eq_zero (i : Fin 60) : ∃ g : H4Symm, g.perm i = 0 := by
  obtain ⟨g, hg⟩ := exists_h4Symm_apply_zero i
  exact ⟨g.symm, by rw [← hg]; exact g.perm.symm_apply_apply 0⟩

/-- $W(H_3)$ transitivity on each stratum: if `stratum 0 i = stratum 0 j`, there is a symmetry
fixing `0` and sending `i` to `j`. -/
theorem exists_h4Symm_fix_zero_apply {i j : Fin 60} (h : stratum 0 i = stratum 0 j) :
    ∃ g : H4Symm, g.perm 0 = 0 ∧ g.perm i = j := by
  let wi := h3WordList[i.1]'(by exact i.2)
  let wj := h3WordList[j.1]'(by exact j.2)
  let gi := evalH3Word wi
  let gj := evalH3Word wj
  have hi0 : gi.perm 0 = 0 := by rw [evalH3Word_perm]; exact evalH3Perm_fix_zero wi
  have hj0 : gj.perm 0 = 0 := by rw [evalH3Word_perm]; exact evalH3Perm_fix_zero wj
  have hir : gi.perm (stratumRep (stratum 0 i)) = i := by
    rw [evalH3Word_perm]
    exact evalH3Perm_h3WordList i
  have hjr : gj.perm (stratumRep (stratum 0 j)) = j := by
    rw [evalH3Word_perm]
    exact evalH3Perm_h3WordList j
  refine ⟨gi.symm.trans gj, ?_, ?_⟩
  · change gj.perm (gi.perm.symm 0) = 0
    have hinv0 : gi.perm.symm 0 = 0 := by
      calc gi.perm.symm 0 = gi.perm.symm (gi.perm 0) := by rw [hi0]
        _ = 0 := gi.perm.symm_apply_apply 0
    rw [hinv0, hj0]
  · change gj.perm (gi.perm.symm i) = j
    rw [← hir, gi.perm.symm_apply_apply, h, hjr]

/-- Pair transitivity on equal-stratum pairs: if `stratum i₁ j₁ = stratum i₂ j₂`, there exists
`g : H4Symm` sending `(i₁, j₁)` to `(i₂, j₂)`. -/
theorem exists_h4Symm_pair {i₁ j₁ i₂ j₂ : Fin 60} (h : stratum i₁ j₁ = stratum i₂ j₂) :
    ∃ g : H4Symm, g.perm i₁ = i₂ ∧ g.perm j₁ = j₂ := by
  obtain ⟨g₁, hg₁⟩ := exists_h4Symm_eq_zero i₁
  obtain ⟨g₂, hg₂⟩ := exists_h4Symm_eq_zero i₂
  have hst : stratum 0 (g₁.perm j₁) = stratum 0 (g₂.perm j₂) := by
    calc stratum 0 (g₁.perm j₁) = stratum (g₁.perm i₁) (g₁.perm j₁) := by rw [hg₁]
      _ = stratum i₁ j₁ := g₁.stratum_perm i₁ j₁
      _ = stratum i₂ j₂ := h
      _ = stratum (g₂.perm i₂) (g₂.perm j₂) := (g₂.stratum_perm i₂ j₂).symm
      _ = stratum 0 (g₂.perm j₂) := by rw [hg₂]
  obtain ⟨h0, hh0, hhj⟩ := exists_h4Symm_fix_zero_apply hst
  refine ⟨(g₁.trans h0).trans g₂.symm, ?_, ?_⟩
  · change g₂.perm.symm (h0.perm (g₁.perm i₁)) = i₂
    rw [hg₁, hh0, ← hg₂, g₂.perm.symm_apply_apply]
  · change g₂.perm.symm (h0.perm (g₁.perm j₁)) = j₂
    rw [hhj, g₂.perm.symm_apply_apply]

private lemma dotZPhi_zero_eq_or_neg :
    ∀ k : Fin 60,
      dotZPhi (lineRepZ 0) (lineRepZ k) = stratumZPhi (stratum 0 k) ∨
        dotZPhi (lineRepZ 0) (lineRepZ k) = -stratumZPhi (stratum 0 k) := by
  decide

private lemma lineAbsInner_zero_eq_stratum_val (k : Fin 60) :
    lineAbsInner 0 k = (stratum 0 k).val := by
  rw [lineAbsInner_eq_zphiToReal]
  rcases dotZPhi_zero_eq_or_neg k with h | h
  · rw [h]
    have hnn : 0 ≤ zphiToReal (stratumZPhi (stratum 0 k)) := by
      have hv := (stratum 0 k).val_nonneg
      rw [← zphiToReal_stratumZPhi_div_four] at hv
      linarith
    rw [abs_of_nonneg hnn, zphiToReal_stratumZPhi_div_four]
  · rw [h, map_neg, abs_neg]
    have hnn : 0 ≤ zphiToReal (stratumZPhi (stratum 0 k)) := by
      have hv := (stratum 0 k).val_nonneg
      rw [← zphiToReal_stratumZPhi_div_four] at hv
      linarith
    rw [abs_of_nonneg hnn, zphiToReal_stratumZPhi_div_four]

/-- Exact formula `lineAbsInner i j = (stratum i j).val` for every pair of lines `i, j : Fin 60`.
-/
theorem lineAbsInner_eq_stratum_val (i j : Fin 60) :
    lineAbsInner i j = (stratum i j).val := by
  obtain ⟨g, hg⟩ := exists_h4Symm_eq_zero i
  calc lineAbsInner i j = lineAbsInner (g.perm i) (g.perm j) := (g.lineAbsInner_perm i j).symm
    _ = lineAbsInner 0 (g.perm j) := by rw [hg]
    _ = (stratum 0 (g.perm j)).val := lineAbsInner_zero_eq_stratum_val (g.perm j)
    _ = (stratum (g.perm i) (g.perm j)).val := by rw [hg]
    _ = (stratum i j).val := by rw [g.stratum_perm i j]

/-- Equivalence between `h4Graph.Adj i j` and the Euclidean condition
`i ≠ j ∧ lineAbsInner i j = 1 / 2`. -/
theorem h4Graph_adj_iff (i j : Fin 60) :
    h4Graph.Adj i j ↔ i ≠ j ∧ lineAbsInner i j = 1 / 2 := by
  constructor
  · intro hadj
    refine ⟨h4Graph.ne_of_adj hadj, ?_⟩
    rw [lineAbsInner_eq_stratum_val, show stratum i j = .sHalf from hadj, H4Stratum.val_sHalf]
  · rintro ⟨_, hinner⟩
    rw [lineAbsInner_eq_stratum_val, ← H4Stratum.val_sHalf, H4Stratum.val_inj] at hinner
    exact hinner

/-- Canonical graph isomorphism identifying `h4Graph` on `Fin 60` with `h4LineGraph` on
`h4Lines`. -/
noncomputable def h4GraphIsoLineGraph : h4Graph ≃g h4LineGraph where
  toEquiv := h4LineEquiv
  map_rel_iff' {i j} := by
    change (h4LineEquiv i ≠ h4LineEquiv j ∧
      ∃ x ∈ (h4LineEquiv i : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        ∃ y ∈ (h4LineEquiv j : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          |⟪(x : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ| = 1 / 2) ↔
      h4Graph.Adj i j
    rw [coe_h4LineEquiv i, coe_h4LineEquiv j, h4Graph_adj_iff, h4LineEquiv.injective.ne_iff]
    constructor
    · rintro ⟨hne, x, hx, y, hy, hxy⟩
      rw [lineAbsInner_eq_of_mem_h4Line hx hy] at hxy
      exact ⟨hne, hxy⟩
    · rintro ⟨hne, hinner⟩
      refine ⟨hne, lineVec i, by simp, lineVec j, by simp, ?_⟩
      simpa [lineAbsInner_def] using hinner

/-- Underlying equivalence of `h4GraphIsoLineGraph` is `h4LineEquiv`. -/
@[simp]
theorem h4GraphIsoLineGraph_toEquiv : h4GraphIsoLineGraph.toEquiv = h4LineEquiv := by
  unfold h4GraphIsoLineGraph
  rfl

/-- Applying `h4GraphIsoLineGraph` agrees with `h4LineEquiv`. -/
@[simp]
theorem h4GraphIsoLineGraph_apply (i : Fin 60) : h4GraphIsoLineGraph i = h4LineEquiv i := by
  unfold h4GraphIsoLineGraph
  rfl

/-- Applying `h4GraphIsoLineGraph.symm` agrees with `h4LineEquiv.symm`. -/
@[simp]
theorem h4GraphIsoLineGraph_symm_apply (L : h4Lines) :
    h4GraphIsoLineGraph.symm L = h4LineEquiv.symm L := by
  unfold h4GraphIsoLineGraph
  rfl

/-- Decidable adjacency instance for `h4LineGraph`, transferred from `h4Graph` along
`h4GraphIsoLineGraph`. -/
noncomputable instance instDecidableRelH4LineGraphAdj : DecidableRel h4LineGraph.Adj :=
  fun L M ↦
    decidable_of_iff (h4Graph.Adj (h4GraphIsoLineGraph.symm L) (h4GraphIsoLineGraph.symm M))
      h4GraphIsoLineGraph.symm.map_rel_iff

end WeylGenerators

end Papers.arxiv_2607_05099
