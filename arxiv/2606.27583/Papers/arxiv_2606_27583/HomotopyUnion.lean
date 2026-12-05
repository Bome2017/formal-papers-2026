module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "A problem of intersection
   of balls in normed space", arXiv:2606.27583, https://arxiv.org/abs/2606.27583. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc

/-!
# Contractibility Bridges, Products, Intervals, and Open Unions

This module formalizes the foundational contractibility definitions and lemmas used in
D. A. Ilyukhin, "A problem of intersection of balls in normed space" (Section 1, Definition 2.2,
and the open-union gluing step in Section 2):

1. Equivalence between Mathlib's `ContractibleSpace` (homotopy equivalence to `Unit`) and the
   existence of a homotopy from the identity map to a constant map.
2. Contractibility of Cartesian products of contractible sets and of open intervals
   `Set.Ioo a b` (`a < b`), `Set.Ioi a`, and `Set.Iio b` in `ℝ`.
3. Contractibility of the union `U ∪ V` of two open sets `U, V` in a metric space `M` when
   `U`, `V`, and `U ∩ V` are each contractible.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_27583

open unitInterval

section Bridges

/-- Definition 2.2 (forward direction): if a topological space `X` is contractible, then there
exists a point `x₀ : X` and a homotopy from `ContinuousMap.id X` to `ContinuousMap.const X x₀`. -/
theorem exists_homotopy_id_const_of_contractibleSpace
    {X : Type*} [TopologicalSpace X] [ContractibleSpace X] :
    ∃ x₀ : X, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :=
  id_nullhomotopic X

/-- Definition 2.2 (converse direction): if there exists a point `x₀ : X` and a homotopy from
`ContinuousMap.id X` to `ContinuousMap.const X x₀`, then `X` is a `ContractibleSpace`. -/
theorem contractibleSpace_of_homotopy_id_const
    {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    ContractibleSpace X :=
  (contractible_iff_id_nullhomotopic X).mpr ⟨x₀, ⟨H⟩⟩

private def setProdHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) (t : Set Y) : ↥(s ×ˢ t) ≃ₜ s × t where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd

/-- The Cartesian product `s ×ˢ t` of two contractible sets is contractible. -/
theorem contractibleSpace_setProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : ContractibleSpace s) (ht : ContractibleSpace t) :
    ContractibleSpace (↥(s ×ˢ t)) :=
  (setProdHomeomorph s t).contractibleSpace

/-- Every nonempty open bounded interval `(a, b)` in `ℝ` is contractible. -/
theorem contractibleSpace_Ioo {a b : ℝ} (hab : a < b) :
    ContractibleSpace (↥(Set.Ioo a b)) :=
  (convex_Ioo a b).contractibleSpace (Set.nonempty_Ioo.mpr hab)

/-- Every open upper ray `(a, ∞)` in `ℝ` is contractible. -/
theorem contractibleSpace_Ioi (a : ℝ) :
    ContractibleSpace (↥(Set.Ioi a)) :=
  (convex_Ioi a).contractibleSpace Set.nonempty_Ioi

/-- Every open lower ray `(-∞, b)` in `ℝ` is contractible. -/
theorem contractibleSpace_Iio (b : ℝ) :
    ContractibleSpace (↥(Set.Iio b)) :=
  (convex_Iio b).contractibleSpace Set.nonempty_Iio

end Bridges

section OpenUnion

private noncomputable def clampUnit (r : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one r

private lemma continuous_clampUnit {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ}
    (hf : Continuous f) : Continuous fun z ↦ clampUnit (f z) :=
  continuous_projIcc.comp hf

private lemma clampUnit_of_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    clampUnit r = ⟨r, hr0, hr1⟩ :=
  Set.projIcc_of_mem zero_le_one ⟨hr0, hr1⟩

private lemma clampUnit_zero : clampUnit 0 = 0 :=
  clampUnit_of_mem le_rfl zero_le_one

private lemma clampUnit_one : clampUnit 1 = 1 :=
  clampUnit_of_mem zero_le_one le_rfl

/-- A contractible space admits a contraction to any chosen basepoint `p`. -/
private lemma exists_homotopy_id_const_at
    {X : Type*} [TopologicalSpace X] [ContractibleSpace X] (p : X) :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) := by
  obtain ⟨q, ⟨H₀⟩⟩ := id_nullhomotopic X
  refine ⟨⟨⟨fun z : I × X ↦
      if (z.1 : ℝ) ≤ 1 / 2 then H₀ (clampUnit (2 * (z.1 : ℝ)), z.2)
      else H₀ (clampUnit (2 - 2 * (z.1 : ℝ)), p), ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact H₀.continuous.comp
        ((continuous_clampUnit (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
    · exact H₀.continuous.comp
        ((continuous_clampUnit (continuous_const.sub
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
          continuous_const)
    · intro z hz
      have h1 : 2 * (z.1 : ℝ) = 1 := by linarith
      rw [h1]
      norm_num [clampUnit_one, H₀.apply_one]
  · intro x
    dsimp
    split_ifs with h
    · norm_num [clampUnit_zero, H₀.apply_zero]
    · exfalso; norm_num at h
  · intro x
    dsimp
    split_ifs with h
    · exfalso; norm_num at h
    · norm_num [clampUnit_zero, H₀.apply_zero]

/-- Symmetrize a contraction `H₁` to `p` so that `s ↦ symmContraction H₁ (s, p)` is symmetric
around `s = 1 / 2`. -/
private noncomputable def symmContraction {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) :
    I × X → X :=
  fun z ↦
    if (z.1 : ℝ) ≤ 1 / 2 then H₁ (clampUnit (2 * (z.1 : ℝ)), z.2)
    else H₁ (clampUnit (2 - 2 * (z.1 : ℝ)), p)

private lemma continuous_symmContraction {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) :
    Continuous (symmContraction H₁) := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  · exact H₁.continuous.comp
      ((continuous_clampUnit (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  · exact H₁.continuous.comp
      ((continuous_clampUnit (continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
        continuous_const)
  · intro z hz
    have h1 : 2 * (z.1 : ℝ) = 1 := by linarith
    rw [h1]
    norm_num [clampUnit_one, H₁.apply_one]

private lemma symmContraction_zero {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (x : X) :
    symmContraction H₁ (0, x) = x := by
  dsimp [symmContraction]
  split_ifs with h
  · norm_num [clampUnit_zero, H₁.apply_zero]
  · exfalso; norm_num at h

private lemma symmContraction_one {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (x : X) :
    symmContraction H₁ (1, x) = p := by
  dsimp [symmContraction]
  split_ifs with h
  · exfalso; norm_num at h
  · norm_num [clampUnit_zero, H₁.apply_zero]

private lemma symmContraction_base {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (s : I) :
    symmContraction H₁ (s, p) =
      H₁ (clampUnit (min (2 * (s : ℝ)) (2 - 2 * (s : ℝ))), p) := by
  dsimp [symmContraction]
  split_ifs with hs
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

/-- Nullhomotopy rel `{0, 1}` of the symmetric basepoint loop `s ↦ symmContraction H₁ (s, p)`. -/
private noncomputable def baseLoopNull {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) :
    I × I → X :=
  fun w ↦ H₁ (clampUnit (min (2 * (w.1 : ℝ)) (2 - 2 * (w.1 : ℝ)) * (1 - (w.2 : ℝ))), p)

private lemma continuous_baseLoopNull {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) :
    Continuous (baseLoopNull H₁) := by
  refine H₁.continuous.comp ((continuous_clampUnit ?_).prodMk continuous_const)
  have h1 : Continuous fun w : I × I ↦ 2 * (w.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun w : I × I ↦ 2 - 2 * (w.1 : ℝ) :=
    continuous_const.sub h1
  have h3 : Continuous fun w : I × I ↦ 1 - (w.2 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  exact (h1.min h2).mul h3

private lemma baseLoopNull_zero_right {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (s : I) :
    baseLoopNull H₁ (s, 0) = symmContraction H₁ (s, p) := by
  simp [baseLoopNull, symmContraction_base]

private lemma baseLoopNull_one_right {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (s : I) :
    baseLoopNull H₁ (s, 1) = p := by
  simp [baseLoopNull, clampUnit_zero]

private lemma baseLoopNull_zero_left {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (mu : I) :
    baseLoopNull H₁ (0, mu) = p := by
  simp [baseLoopNull, clampUnit_zero]

private lemma baseLoopNull_one_left {X : Type*} [TopologicalSpace X] {p : X}
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p)) (mu : I) :
    baseLoopNull H₁ (1, mu) = p := by
  simp [baseLoopNull, clampUnit_zero]

/-- Stage 1 of the transition homotopy for a family of paths `γ (y, ·)` ending at `p`:
interpolates between `symmContraction H₁ (t, γ (y, 0))` (at `lam = 0`) and the concatenation of
`γ (y, ·)` with the basepoint loop `symmContraction H₁ (·, p)` (at `lam = 1`). -/
private noncomputable def contractPathPull {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (w : Y × I × I) : X :=
  if (w.2.2 : ℝ) ≤ (w.2.1 : ℝ) / 2 then
    γ (w.1, clampUnit (2 * (w.2.2 : ℝ)))
  else
    symmContraction H₁
      (clampUnit (((w.2.2 : ℝ) - (w.2.1 : ℝ) / 2) / (1 - (w.2.1 : ℝ) / 2)), γ (w.1, w.2.1))

private lemma continuous_contractPathPull {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    {γ : Y × I → X} (hγ : Continuous γ) :
    Continuous (contractPathPull H₁ γ) := by
  refine Continuous.if_le ?_ ?_
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const 2) ?_
  · refine hγ.comp (continuous_fst.prodMk (continuous_clampUnit ?_))
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  · refine (continuous_symmContraction H₁).comp ((continuous_clampUnit ?_).prodMk ?_)
    · have ht : Continuous fun w : Y × I × I ↦ (w.2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      have hl : Continuous fun w : Y × I × I ↦ (w.2.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      refine (ht.sub (hl.div_const 2)).div (continuous_const.sub (hl.div_const 2)) ?_
      intro w
      have hl1 : (w.2.1 : ℝ) ≤ 1 := w.2.1.2.2
      linarith
    · exact hγ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · intro w hw
    have hlam0 : 0 ≤ (w.2.1 : ℝ) := w.2.1.2.1
    have hlam1 : (w.2.1 : ℝ) ≤ 1 := w.2.1.2.2
    have h2t : 2 * (w.2.2 : ℝ) = (w.2.1 : ℝ) := by linarith
    have hnum : (w.2.2 : ℝ) - (w.2.1 : ℝ) / 2 = 0 := by linarith
    rw [h2t, hnum, zero_div, clampUnit_of_mem hlam0 hlam1, clampUnit_zero, symmContraction_zero]

private lemma contractPathPull_zero_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (lam : I) :
    contractPathPull H₁ γ (y, lam, 0) = γ (y, 0) := by
  dsimp [contractPathPull]
  split_ifs with h
  · norm_num [clampUnit_zero]
  · exfalso; linarith [lam.2.1]

private lemma contractPathPull_one_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (lam : I) :
    contractPathPull H₁ γ (y, lam, 1) = p := by
  dsimp [contractPathPull]
  split_ifs with h
  · exfalso; linarith [lam.2.2]
  · have hden : (1 : ℝ) - (lam : ℝ) / 2 ≠ 0 := by linarith [lam.2.2]
    norm_num [div_self hden, clampUnit_one, symmContraction_one]

private lemma contractPathPull_zero_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (t : I) :
    contractPathPull H₁ γ (y, 0, t) = symmContraction H₁ (t, γ (y, 0)) := by
  dsimp [contractPathPull]
  split_ifs with ht
  · have ht0 : (t : ℝ) = 0 := le_antisymm (by simpa using ht) t.2.1
    have ht_eq : t = 0 := Subtype.ext ht0
    rw [ht0, ht_eq, mul_zero, clampUnit_zero, symmContraction_zero]
  · have hdiv : ((t : ℝ) - 0 / 2) / (1 - 0 / 2) = (t : ℝ) := by norm_num
    rw [hdiv, clampUnit_of_mem t.2.1 t.2.2]

private lemma contractPathPull_one_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    {γ : Y × I → X} (hγ1 : ∀ y, γ (y, 1) = p) (y : Y) (t : I) :
    contractPathPull H₁ γ (y, 1, t) =
      if (t : ℝ) ≤ 1 / 2 then γ (y, clampUnit (2 * (t : ℝ)))
      else symmContraction H₁ (clampUnit (2 * (t : ℝ) - 1), p) := by
  dsimp [contractPathPull]
  have hdiv : ((t : ℝ) - 1 / 2) / (1 - 1 / 2) = 2 * (t : ℝ) - 1 := by
    norm_num; ring
  rw [hγ1 y, hdiv]

/-- Stage 2 of the transition homotopy: contracts the trailing basepoint loop
`symmContraction H₁ (·, p)` to the constant loop `p` rel endpoints. -/
private noncomputable def contractLoopClear {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (w : Y × I × I) : X :=
  if (w.2.2 : ℝ) ≤ 1 / 2 then
    γ (w.1, clampUnit (2 * (w.2.2 : ℝ)))
  else
    baseLoopNull H₁ (clampUnit (2 * (w.2.2 : ℝ) - 1), w.2.1)

private lemma continuous_contractLoopClear {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    {γ : Y × I → X} (hγ : Continuous γ) (hγ1 : ∀ y, γ (y, 1) = p) :
    Continuous (contractLoopClear H₁ γ) := by
  refine Continuous.if_le ?_ ?_
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const ?_
  · refine hγ.comp (continuous_fst.prodMk (continuous_clampUnit ?_))
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  · refine (continuous_baseLoopNull H₁).comp ((continuous_clampUnit ?_).prodMk ?_)
    · exact (continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub continuous_const
    · exact continuous_fst.comp continuous_snd
  · intro w hw
    have h1 : 2 * (w.2.2 : ℝ) = 1 := by linarith
    rw [h1]
    norm_num [clampUnit_one, clampUnit_zero, hγ1 w.1, baseLoopNull_zero_left]

private lemma contractLoopClear_zero_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (mu : I) :
    contractLoopClear H₁ γ (y, mu, 0) = γ (y, 0) := by
  dsimp [contractLoopClear]
  split_ifs with h
  · norm_num [clampUnit_zero]
  · exfalso; norm_num at h

private lemma contractLoopClear_one_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (mu : I) :
    contractLoopClear H₁ γ (y, mu, 1) = p := by
  dsimp [contractLoopClear]
  split_ifs with h
  · exfalso; norm_num at h
  · norm_num [clampUnit_one, baseLoopNull_one_left]

private lemma contractLoopClear_zero_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (t : I) :
    contractLoopClear H₁ γ (y, 0, t) =
      if (t : ℝ) ≤ 1 / 2 then γ (y, clampUnit (2 * (t : ℝ)))
      else symmContraction H₁ (clampUnit (2 * (t : ℝ) - 1), p) := by
  dsimp [contractLoopClear]
  split_ifs with ht
  · rfl
  · exact baseLoopNull_zero_right H₁ _

private lemma contractLoopClear_one_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (t : I) :
    contractLoopClear H₁ γ (y, 1, t) =
      if (t : ℝ) ≤ 1 / 2 then γ (y, clampUnit (2 * (t : ℝ))) else p := by
  dsimp [contractLoopClear]
  split_ifs with ht
  · rfl
  · exact baseLoopNull_one_right H₁ _

/-- Combined half-bridge homotopy on `Y × I × I → X`:
at parameter `b = 0` it equals the reparametrized path `t ↦ if t ≤ 1/2 then γ(y, 2t) else p`;
at parameter `b = 1` it equals `t ↦ symmContraction H₁ (t, γ(y, 0))`. -/
private noncomputable def halfBridge {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (w : Y × I × I) : X :=
  if (w.2.1 : ℝ) ≤ 1 / 2 then
    contractLoopClear H₁ γ (w.1, clampUnit (1 - 2 * (w.2.1 : ℝ)), w.2.2)
  else
    contractPathPull H₁ γ (w.1, clampUnit (2 - 2 * (w.2.1 : ℝ)), w.2.2)

private lemma continuous_halfBridge {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    {γ : Y × I → X} (hγ : Continuous γ) (hγ1 : ∀ y, γ (y, 1) = p) :
    Continuous (halfBridge H₁ γ) := by
  refine Continuous.if_le ?_ ?_
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const ?_
  · refine (continuous_contractLoopClear H₁ hγ hγ1).comp
      (continuous_fst.prodMk ((continuous_clampUnit ?_).prodMk
        (continuous_snd.comp continuous_snd)))
    exact continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · refine (continuous_contractPathPull H₁ hγ).comp
      (continuous_fst.prodMk ((continuous_clampUnit ?_).prodMk
        (continuous_snd.comp continuous_snd)))
    exact continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · intro w hw
    have h0 : 1 - 2 * (w.2.1 : ℝ) = 0 := by linarith
    have h1 : 2 - 2 * (w.2.1 : ℝ) = 1 := by linarith
    rw [h0, h1, clampUnit_zero, clampUnit_one, contractLoopClear_zero_param,
      contractPathPull_one_param H₁ hγ1]

private lemma halfBridge_zero_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (b : I) :
    halfBridge H₁ γ (y, b, 0) = γ (y, 0) := by
  dsimp [halfBridge]
  split_ifs
  · exact contractLoopClear_zero_time H₁ γ y _
  · exact contractPathPull_zero_time H₁ γ y _

private lemma halfBridge_one_time {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (b : I) :
    halfBridge H₁ γ (y, b, 1) = p := by
  dsimp [halfBridge]
  split_ifs
  · exact contractLoopClear_one_time H₁ γ y _
  · exact contractPathPull_one_time H₁ γ y _

private lemma halfBridge_zero_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (t : I) :
    halfBridge H₁ γ (y, 0, t) =
      if (t : ℝ) ≤ 1 / 2 then γ (y, clampUnit (2 * (t : ℝ))) else p := by
  dsimp [halfBridge]
  norm_num [clampUnit_one, contractLoopClear_one_param]

private lemma halfBridge_one_param {Y X : Type*} [TopologicalSpace X]
    {p : X} (H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p))
    (γ : Y × I → X) (y : Y) (t : I) :
    halfBridge H₁ γ (y, 1, t) = symmContraction H₁ (t, γ (y, 0)) := by
  dsimp [halfBridge]
  norm_num [clampUnit_zero, contractPathPull_zero_param]

/-- Pasting lemma for two continuous functions defined on closed sets covering a space. -/
private lemma continuous_paste_closed {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {s t : Set Z} [DecidablePred (· ∈ s)] (hs : IsClosed s) (ht : IsClosed t)
    (hst : ∀ z, z ∈ s ∨ z ∈ t) (g₁ : s → Y) (g₂ : t → Y)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hagree : ∀ (z : Z) (hzs : z ∈ s) (hzt : z ∈ t), g₁ ⟨z, hzs⟩ = g₂ ⟨z, hzt⟩) :
    Continuous fun z : Z ↦
      if hzs : z ∈ s then g₁ ⟨z, hzs⟩ else g₂ ⟨z, (hst z).resolve_left hzs⟩ := by
  let f : Z → Y := fun z ↦
    if hzs : z ∈ s then g₁ ⟨z, hzs⟩ else g₂ ⟨z, (hst z).resolve_left hzs⟩
  have hfs : ContinuousOn f s :=
    continuousOn_iff_continuous_domRestrict.mpr (hg₁.congr fun z ↦ by simp [f, z.2])
  have hft : ContinuousOn f t := by
    refine continuousOn_iff_continuous_domRestrict.mpr (hg₂.congr fun z ↦ ?_)
    by_cases hzs : z.1 ∈ s
    · simp [f, hzs, hagree z.1 hzs z.2]
    · simp [f, hzs]
  have huniv : s ∪ t = Set.univ := Set.eq_univ_of_forall hst
  exact continuousOn_univ.mp (huniv ▸ (continuousOn_union_iff_of_isClosed hs ht).mpr ⟨hfs, hft⟩)

/-- Union of two open contractible sets with contractible intersection in a metric space is
contractible (Fomenko–Fuchs gluing theorem, cited in Section 2). -/
theorem contractibleSpace_union_of_open {M : Type*} [MetricSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V)
    (hcU : ContractibleSpace U) (hcV : ContractibleSpace V)
    (hcUV : ContractibleSpace (↥(U ∩ V))) :
    ContractibleSpace (↥(U ∪ V)) := by
  classical
  by_cases hF₁ : ((U ∪ V) \ U).Nonempty
  · by_cases hF₂ : ((U ∪ V) \ V).Nonempty
    · let F₁ : Set M := (U ∪ V) \ U
      let F₂ : Set M := (U ∪ V) \ V
      have hF₁_cl : closure F₁ ⊆ Uᶜ :=
        hU.isClosed_compl.closure_subset_iff.mpr (fun _ hx ↦ hx.2)
      have hF₂_cl : closure F₂ ⊆ Vᶜ :=
        hV.isClosed_compl.closure_subset_iff.mpr (fun _ hx ↦ hx.2)
      let d₁ : ↥(U ∪ V) → ℝ := fun x ↦ Metric.infDist x.1 F₁
      let d₂ : ↥(U ∪ V) → ℝ := fun x ↦ Metric.infDist x.1 F₂
      have hd₁_cont : Continuous d₁ := (Metric.continuous_infDist_pt F₁).comp continuous_subtype_val
      have hd₂_cont : Continuous d₂ := (Metric.continuous_infDist_pt F₂).comp continuous_subtype_val
      have hd₁_pos_of_mem : ∀ {x : ↥(U ∪ V)}, x.1 ∈ U → 0 < d₁ x := by
        intro x hxU
        refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm ?_)
        intro h0
        have hcl : x.1 ∈ closure F₁ := (Metric.mem_closure_iff_infDist_zero hF₁).mpr h0
        exact hF₁_cl hcl hxU
      have hd₂_pos_of_mem : ∀ {x : ↥(U ∪ V)}, x.1 ∈ V → 0 < d₂ x := by
        intro x hxV
        refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm ?_)
        intro h0
        have hcl : x.1 ∈ closure F₂ := (Metric.mem_closure_iff_infDist_zero hF₂).mpr h0
        exact hF₂_cl hcl hxV
      have hsum_pos : ∀ x : ↥(U ∪ V), 0 < d₁ x + d₂ x := by
        intro x
        rcases x.2 with hxU | hxV
        · linarith [hd₁_pos_of_mem hxU, (Metric.infDist_nonneg : 0 ≤ d₂ x)]
        · linarith [(Metric.infDist_nonneg : 0 ≤ d₁ x), hd₂_pos_of_mem hxV]
      let ρ : ↥(U ∪ V) → ℝ := fun x ↦ d₁ x / (d₁ x + d₂ x)
      have hρ_cont : Continuous ρ :=
        hd₁_cont.div (hd₁_cont.add hd₂_cont) (fun x ↦ (hsum_pos x).ne')
      have hmemU_of_ρ : ∀ {x : ↥(U ∪ V)}, 0 < ρ x → x.1 ∈ U := by
        intro x hρ
        have hd₁_pos : 0 < d₁ x := (div_pos_iff_of_pos_right (hsum_pos x)).mp hρ
        by_contra hxU
        have hxF₁ : x.1 ∈ F₁ := ⟨x.2, hxU⟩
        have h0 : d₁ x = 0 := Metric.infDist_zero_of_mem hxF₁
        linarith
      have hmemV_of_ρ : ∀ {x : ↥(U ∪ V)}, ρ x < 1 → x.1 ∈ V := by
        intro x hρ
        have hd₁_lt : d₁ x < d₁ x + d₂ x := (div_lt_one (hsum_pos x)).mp hρ
        have hd₂_pos : 0 < d₂ x := by linarith
        by_contra hxV
        have hxF₂ : x.1 ∈ F₂ := ⟨x.2, hxV⟩
        have h0 : d₂ x = 0 := Metric.infDist_zero_of_mem hxF₂
        linarith
      obtain ⟨x₀, ⟨G⟩⟩ := id_nullhomotopic (↥(U ∩ V))
      let x₀U : ↥U := ⟨x₀.1, x₀.2.1⟩
      let x₀V : ↥V := ⟨x₀.1, x₀.2.2⟩
      let x₀UV : ↥(U ∪ V) := ⟨x₀.1, Or.inl x₀.2.1⟩
      obtain ⟨H₁⟩ := exists_homotopy_id_const_at x₀U
      obtain ⟨H₂⟩ := exists_homotopy_id_const_at x₀V
      let incU : ↥U → ↥(U ∪ V) := fun u ↦ ⟨u.1, Or.inl u.2⟩
      let incV : ↥V → ↥(U ∪ V) := fun v ↦ ⟨v.1, Or.inr v.2⟩
      have hincU_cont : Continuous incU :=
        Continuous.subtype_mk continuous_subtype_val _
      have hincV_cont : Continuous incV :=
        Continuous.subtype_mk continuous_subtype_val _
      let γU : ↥(U ∩ V) × I → ↥U := fun w ↦ ⟨(G (w.2, w.1)).1, (G (w.2, w.1)).2.1⟩
      let γV : ↥(U ∩ V) × I → ↥V := fun w ↦ ⟨(G (w.2, w.1)).1, (G (w.2, w.1)).2.2⟩
      have hγU_cont : Continuous γU :=
        Continuous.subtype_mk
          (continuous_subtype_val.comp (G.continuous.comp (continuous_snd.prodMk continuous_fst))) _
      have hγV_cont : Continuous γV :=
        Continuous.subtype_mk
          (continuous_subtype_val.comp (G.continuous.comp (continuous_snd.prodMk continuous_fst))) _
      have hγU_one : ∀ y, γU (y, 1) = x₀U := fun y ↦ by
        simp [γU, x₀U]
      have hγV_one : ∀ y, γV (y, 1) = x₀V := fun y ↦ by
        simp [γV, x₀V]
      let midBridge : ↥(U ∩ V) × I × I → ↥(U ∪ V) := fun w ↦
        if (w.2.1 : ℝ) ≤ 1 / 2 then
          incV (halfBridge H₂ γV (w.1, clampUnit (1 - 2 * (w.2.1 : ℝ)), w.2.2))
        else
          incU (halfBridge H₁ γU (w.1, clampUnit (2 * (w.2.1 : ℝ) - 1), w.2.2))
      have hmid_cont : Continuous midBridge := by
        refine Continuous.if_le ?_ ?_
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const ?_
        · refine hincV_cont.comp ((continuous_halfBridge H₂ hγV_cont hγV_one).comp
            (continuous_fst.prodMk ((continuous_clampUnit ?_).prodMk
              (continuous_snd.comp continuous_snd))))
          exact continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
        · refine hincU_cont.comp ((continuous_halfBridge H₁ hγU_cont hγU_one).comp
            (continuous_fst.prodMk ((continuous_clampUnit ?_).prodMk
              (continuous_snd.comp continuous_snd))))
          exact (continuous_const.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).sub continuous_const
        · intro w hw
          have h0V : 1 - 2 * (w.2.1 : ℝ) = 0 := by linarith
          have h0U : 2 * (w.2.1 : ℝ) - 1 = 0 := by linarith
          rw [h0V, h0U, clampUnit_zero, halfBridge_zero_param, halfBridge_zero_param]
          dsimp [incU, incV, γU, γV, x₀U, x₀V]
          split_ifs <;> rfl
      let S_U : Set (I × ↥(U ∪ V)) := {z | 2 / 3 ≤ ρ z.2}
      let S_M : Set (I × ↥(U ∪ V)) := {z | 1 / 3 ≤ ρ z.2 ∧ ρ z.2 ≤ 2 / 3}
      let S_V : Set (I × ↥(U ∪ V)) := {z | ρ z.2 ≤ 1 / 3}
      have hSU_cl : IsClosed S_U := isClosed_le continuous_const (hρ_cont.comp continuous_snd)
      have hSM_cl : IsClosed S_M :=
        (isClosed_le continuous_const (hρ_cont.comp continuous_snd)).inter
          (isClosed_le (hρ_cont.comp continuous_snd) continuous_const)
      have hSV_cl : IsClosed S_V := isClosed_le (hρ_cont.comp continuous_snd) continuous_const
      let gU : S_U → ↥(U ∪ V) := fun z ↦
        incU (symmContraction H₁ (z.1.1, ⟨z.1.2.1, hmemU_of_ρ (by
          have hz : 2 / 3 ≤ ρ z.1.2 := z.2
          linarith)⟩))
      let gM : S_M → ↥(U ∪ V) := fun z ↦
        midBridge (⟨z.1.2.1,
          hmemU_of_ρ (by have hz : 1 / 3 ≤ ρ z.1.2 := z.2.1; linarith),
          hmemV_of_ρ (by have hz : ρ z.1.2 ≤ 2 / 3 := z.2.2; linarith)⟩,
          clampUnit (3 * ρ z.1.2 - 1), z.1.1)
      let gV : S_V → ↥(U ∪ V) := fun z ↦
        incV (symmContraction H₂ (z.1.1, ⟨z.1.2.1, hmemV_of_ρ (by
          have hz : ρ z.1.2 ≤ 1 / 3 := z.2
          linarith)⟩))
      have hgU_cont : Continuous gU := by
        refine hincU_cont.comp ((continuous_symmContraction H₁).comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)))
      have hgM_cont : Continuous gM := by
        refine hmid_cont.comp
          ((Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _).prodMk
            ((continuous_clampUnit
              ((continuous_const.mul
                (hρ_cont.comp (continuous_snd.comp continuous_subtype_val))).sub
                continuous_const)).prodMk
              (continuous_fst.comp continuous_subtype_val)))
      have hgV_cont : Continuous gV := by
        refine hincV_cont.comp ((continuous_symmContraction H₂).comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)))
      have hSUM_cover : ∀ z : I × ↥(U ∪ V), z ∈ S_U ∪ S_M ∨ z ∈ S_V := by
        intro z
        by_cases h1 : ρ z.2 ≤ 1 / 3
        · exact Or.inr h1
        · by_cases h2 : 2 / 3 ≤ ρ z.2
          · exact Or.inl (Or.inl h2)
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      have hSU_SM_agree : ∀ (z : I × ↥(U ∪ V)) (hzU : z ∈ S_U) (hzM : z ∈ S_M),
          gU ⟨z, hzU⟩ = gM ⟨z, hzM⟩ := by
        intro z hzU hzM
        have hρ_U : 2 / 3 ≤ ρ z.2 := hzU
        have hρ_M : ρ z.2 ≤ 2 / 3 := hzM.2
        have hρ_eq : ρ z.2 = 2 / 3 := le_antisymm hρ_M hρ_U
        have ha : 3 * ρ z.2 - 1 = 1 := by linarith
        dsimp [gU, gM, midBridge]
        rw [ha, clampUnit_one]
        split_ifs with h
        · exfalso; norm_num at h
        · norm_num [clampUnit_one, halfBridge_one_param]
          dsimp [incU, γU]
          rw [G.apply_zero]
          rfl
      let gUM : ↥(S_U ∪ S_M) → ↥(U ∪ V) := fun z ↦
        if hzU : z.1 ∈ S_U then gU ⟨z.1, hzU⟩ else gM ⟨z.1, z.2.resolve_left hzU⟩
      have hgUM_cont : Continuous gUM := by
        let s' : Set (↥(S_U ∪ S_M)) := {z | z.1 ∈ S_U}
        let t' : Set (↥(S_U ∪ S_M)) := {z | z.1 ∈ S_M}
        have hs' : IsClosed s' := hSU_cl.preimage continuous_subtype_val
        have ht' : IsClosed t' := hSM_cl.preimage continuous_subtype_val
        have hst' : ∀ z : ↥(S_U ∪ S_M), z ∈ s' ∨ z ∈ t' := fun z ↦ z.2
        exact continuous_paste_closed hs' ht' hst'
          (fun z ↦ gU ⟨z.1.1, z.2⟩) (fun z ↦ gM ⟨z.1.1, z.2⟩)
          (hgU_cont.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
          (hgM_cont.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
          (fun z hzs hzt ↦ hSU_SM_agree z.1 hzs hzt)
      have hUM_V_agree : ∀ (z : I × ↥(U ∪ V)) (hzUM : z ∈ S_U ∪ S_M) (hzV : z ∈ S_V),
          gUM ⟨z, hzUM⟩ = gV ⟨z, hzV⟩ := by
        intro z hzUM hzV
        have hρ_V : ρ z.2 ≤ 1 / 3 := hzV
        have hzU_not : z ∉ S_U := by
          intro hzU
          have hρ_U : 2 / 3 ≤ ρ z.2 := hzU
          linarith
        have hzM : z ∈ S_M := hzUM.resolve_left hzU_not
        have hρ_M : 1 / 3 ≤ ρ z.2 := hzM.1
        have hρ_eq : ρ z.2 = 1 / 3 := le_antisymm hρ_V hρ_M
        have ha : 3 * ρ z.2 - 1 = 0 := by linarith
        dsimp [gUM]
        split_ifs
        dsimp [gM, gV, midBridge]
        rw [ha, clampUnit_zero]
        split_ifs with h
        · norm_num [clampUnit_one, halfBridge_one_param]
          dsimp [incV, γV]
          rw [G.apply_zero]
          rfl
        · exfalso; norm_num at h
      let H_fun : I × ↥(U ∪ V) → ↥(U ∪ V) := fun z ↦
        if hzUM : z ∈ S_U ∪ S_M then gUM ⟨z, hzUM⟩ else gV ⟨z, (hSUM_cover z).resolve_left hzUM⟩
      have hH_cont : Continuous H_fun :=
        continuous_paste_closed (hSU_cl.union hSM_cl) hSV_cl hSUM_cover gUM gV hgUM_cont hgV_cont
          hUM_V_agree
      refine contractibleSpace_of_homotopy_id_const x₀UV ⟨⟨H_fun, hH_cont⟩, ?_, ?_⟩
      · intro x
        dsimp [H_fun, gUM]
        split_ifs with hzUM hzU
        · dsimp [gU, incU]
          rw [symmContraction_zero]
        · dsimp [gM, midBridge]
          split_ifs
          · rw [halfBridge_zero_time]; simp [incV, γV, G.apply_zero]
          · rw [halfBridge_zero_time]; simp [incU, γU, G.apply_zero]
        · dsimp [gV, incV]
          rw [symmContraction_zero]
      · intro x
        dsimp [H_fun, gUM]
        split_ifs with hzUM hzU
        · dsimp [gU, incU]
          rw [symmContraction_one]
        · dsimp [gM, midBridge]
          split_ifs
          · rw [halfBridge_one_time]
          · rw [halfBridge_one_time]
        · dsimp [gV, incV]
          rw [symmContraction_one]
    · have hUV_eq : U ∪ V = V := by
        ext x
        constructor
        · intro hx
          by_contra hxV
          exact hF₂ ⟨x, hx, hxV⟩
        · exact Or.inr
      exact (Homeomorph.setCongr hUV_eq).contractibleSpace
  · have hUV_eq : U ∪ V = U := by
      ext x
      constructor
      · intro hx
        by_contra hxU
        exact hF₁ ⟨x, hx, hxU⟩
      · exact Or.inl
    exact (Homeomorph.setCongr hUV_eq).contractibleSpace

end OpenUnion

end Papers.arxiv_2606_27583
