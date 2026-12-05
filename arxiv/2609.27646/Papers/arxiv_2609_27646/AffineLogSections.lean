module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.GraphFlatness
public import Papers.arxiv_2609_27646.LogRepresentation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate-Line Restrictions and Affine Logarithmic Sections

Formalization of Sections 5.2–5.3 of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki,
Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`):

1. **Restrictions to coordinate lines**:
   `Papers.arxiv_2609_27646.coordLine`, `Papers.arxiv_2609_27646.coordLineComponent`,
   openness, connectedness, membership, `C²` regularity, and the derivative identity
   `deriv (R ∘ coordLine u0 i) s = fderiv ℝ R (coordLine u0 i s) (single i 1)`.
2. **Affine logarithmic sections**:
   `Papers.arxiv_2609_27646.affineLogSectionLinear`,
   `Papers.arxiv_2609_27646.affineLogSection`,
   `Papers.arxiv_2609_27646.affineLogSectionDomain`, openness, and existence of a connected open
   neighborhood `W₀` on which `det D²(Y ∘ L) = 0` and `Real.log (Y (L p))` admits the
   two-dimensional logarithmic representation with `H ∘ coordLine u0 i` and `R ∘ coordLine u0 i`.

## Main declarations

- `Papers.arxiv_2609_27646.coordLine`, `Papers.arxiv_2609_27646.coordLineComponent`,
  `Papers.arxiv_2609_27646.isOpen_coordLineComponent`,
  `Papers.arxiv_2609_27646.isPreconnected_coordLineComponent`,
  `Papers.arxiv_2609_27646.self_mem_coordLineComponent`,
  `Papers.arxiv_2609_27646.contDiffOn_comp_coordLine`,
  `Papers.arxiv_2609_27646.deriv_comp_coordLine`,
  `Papers.arxiv_2609_27646.deriv_comp_coordLine_self`.
- `Papers.arxiv_2609_27646.affineLogSectionLinear`,
  `Papers.arxiv_2609_27646.affineLogSection`,
  `Papers.arxiv_2609_27646.affineLogSectionDomain`,
  `Papers.arxiv_2609_27646.isOpen_affineLogSectionDomain`,
  `Papers.arxiv_2609_27646.mem_affineLogSectionDomain`,
  `Papers.arxiv_2609_27646.exists_affineLogSection_nhd`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`:
- Section 5.2 (`\label{S5.2}`, lines 1019–1169):
  `Papers.arxiv_2609_27646.coordLine`, `Papers.arxiv_2609_27646.coordLineComponent`,
  `Papers.arxiv_2609_27646.deriv_comp_coordLine`.
- Section 5.3 (`\label{prop:affine-log-sections}`, lines 1172–1271):
  `Papers.arxiv_2609_27646.affineLogSection`,
  `Papers.arxiv_2609_27646.affineLogSectionDomain`,
  `Papers.arxiv_2609_27646.exists_affineLogSection_nhd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Set Topology
open TauCeti.PDE (hessianMatrix)
open scoped ContDiff

/-! ### Restrictions to coordinate lines (Section 5.2, Lemma `lem:coordinate-lines`) -/

section CoordinateLines

/-- Coordinate line `s ↦ γ_{i,u0}(s)` in `ℝ^{n-1}` replacing coordinate `i` of `u0` with `s`. -/
def coordLine {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 (Function.update u0 i s)

/-- Unfolding identity for `Papers.arxiv_2609_27646.coordLine`. -/
theorem coordLine_def {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    coordLine u0 i = fun s ↦ WithLp.toLp 2 (Function.update u0 i s) :=
  rfl

/-- Evaluation of `Papers.arxiv_2609_27646.coordLine u0 i s` at the `i`-th coordinate equals
`s`. -/
@[simp]
theorem coordLine_apply_self {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1))
    (s : ℝ) : coordLine u0 i s i = s := by
  change Function.update u0 i s i = s
  simp

/-- Evaluation of `Papers.arxiv_2609_27646.coordLine u0 i s` at any coordinate `j ≠ i` equals
`u0 j`. -/
@[simp]
theorem coordLine_apply_ne {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) {i j : Fin (n - 1)}
    (hji : j ≠ i) (s : ℝ) : coordLine u0 i s j = u0 j := by
  change Function.update u0 i s j = u0 j
  simp [hji]

/-- Evaluating `Papers.arxiv_2609_27646.coordLine u0 i` at `u0 i` recovers `u0`. -/
@[simp]
theorem coordLine_self {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    coordLine u0 i (u0 i) = u0 := by
  ext j
  change Function.update u0 i (u0 i) j = u0 j
  simp

/-- Affine-linear decomposition `coordLine u0 i s = (s - u0 i) • single i 1 + u0`. -/
theorem coordLine_eq_sub_smul_add {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1))
    (s : ℝ) :
    coordLine u0 i s = (s - u0 i) • EuclideanSpace.single i (1 : ℝ) + u0 := by
  ext j
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp [coordLine_apply_self, EuclideanSpace.single]
  · simp [EuclideanSpace.single, hji]

/-- The coordinate line `Papers.arxiv_2609_27646.coordLine u0 i` is `C^∞` everywhere. -/
theorem contDiff_coordLine {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    ContDiff ℝ ∞ (coordLine u0 i) := by
  have hEq : coordLine u0 i =
      fun s : ℝ ↦ (s - u0 i) • EuclideanSpace.single i (1 : ℝ) + u0 :=
    funext (coordLine_eq_sub_smul_add u0 i)
  rw [hEq]
  exact ((contDiff_id.sub contDiff_const).smul contDiff_const).add contDiff_const

/-- Continuity of `Papers.arxiv_2609_27646.coordLine u0 i`. -/
theorem continuous_coordLine {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    Continuous (coordLine u0 i) :=
  (contDiff_coordLine u0 i).continuous

/-- Derivative of `Papers.arxiv_2609_27646.coordLine u0 i` at any `s : ℝ` equals
`single i 1`. -/
theorem hasDerivAt_coordLine {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1))
    (s : ℝ) :
    HasDerivAt (coordLine u0 i) (EuclideanSpace.single i (1 : ℝ)) s := by
  have hEq : coordLine u0 i =
      fun t : ℝ ↦ (t - u0 i) • EuclideanSpace.single i (1 : ℝ) + u0 :=
    funext (coordLine_eq_sub_smul_add u0 i)
  rw [hEq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t - u0 i) 1 s := (hasDerivAt_id s).sub_const (u0 i)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - u0 i) • EuclideanSpace.single i (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) s :=
    h1.smul_const (EuclideanSpace.single i (1 : ℝ))
  simpa using h2.add_const u0

/-- Connected component `J_{i,u0}` containing `u0 i` in the open preimage
`(coordLine u0 i) ⁻¹' D`. -/
def coordLineComponent {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) : Set ℝ :=
  connectedComponentIn (coordLine u0 i ⁻¹' D) (u0 i)

/-- Unfolding identity for `Papers.arxiv_2609_27646.coordLineComponent`. -/
theorem coordLineComponent_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    coordLineComponent D u0 i = connectedComponentIn (coordLine u0 i ⁻¹' D) (u0 i) :=
  rfl

/-- For `u0 ∈ D` with `D` open, `u0 i ∈ coordLineComponent D u0 i`. -/
theorem self_mem_coordLineComponent {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {u0 : EuclideanSpace ℝ (Fin (n - 1))} (hu0 : u0 ∈ D) (i : Fin (n - 1)) :
    u0 i ∈ coordLineComponent D u0 i := by
  refine mem_connectedComponentIn ?_
  change coordLine u0 i (u0 i) ∈ D
  simpa using hu0

/-- For `D` open, `coordLineComponent D u0 i` is open in `ℝ`. -/
theorem isOpen_coordLineComponent {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hD : IsOpen D) (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    IsOpen (coordLineComponent D u0 i) :=
  (hD.preimage (continuous_coordLine u0 i)).connectedComponentIn

/-- `coordLineComponent D u0 i` is preconnected (an interval in `ℝ`). -/
theorem isPreconnected_coordLineComponent {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    IsPreconnected (coordLineComponent D u0 i) :=
  isPreconnected_connectedComponentIn

/-- `coordLine u0 i` maps `coordLineComponent D u0 i` into `D`. -/
theorem mapsTo_coordLine_coordLineComponent {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    Set.MapsTo (coordLine u0 i) (coordLineComponent D u0 i) D :=
  fun _ hs ↦ connectedComponentIn_subset (coordLine u0 i ⁻¹' D) (u0 i) hs

/-- If `R ∈ C²(D)` on an open set `D`, then `R ∘ coordLine u0 i` is `C²` on
`coordLineComponent D u0 i`. -/
theorem contDiffOn_comp_coordLine {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {R : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hR : ContDiffOn ℝ 2 R D)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    ContDiffOn ℝ 2 (R ∘ coordLine u0 i) (coordLineComponent D u0 i) :=
  hR.comp ((contDiff_coordLine u0 i).of_le (by simp)).contDiffOn
    (mapsTo_coordLine_coordLineComponent D u0 i)

/-- **Coordinate-line derivative identity**: for `D` open, `R ∈ C²(D)`, and
`s ∈ coordLineComponent D u0 i`,
`deriv (R ∘ coordLine u0 i) s = fderiv ℝ R (coordLine u0 i s) (EuclideanSpace.single i 1)`. -/
theorem deriv_comp_coordLine {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hD : IsOpen D) {R : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hR : ContDiffOn ℝ 2 R D)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1))
    {s : ℝ} (hs : s ∈ coordLineComponent D u0 i) :
    deriv (R ∘ coordLine u0 i) s =
      fderiv ℝ R (coordLine u0 i s) (EuclideanSpace.single i (1 : ℝ)) := by
  have hsD : coordLine u0 i s ∈ D := mapsTo_coordLine_coordLineComponent D u0 i hs
  have hDiffR : DifferentiableAt ℝ R (coordLine u0 i s) :=
    (hR.contDiffAt (hD.mem_nhds hsD)).differentiableAt (by decide)
  exact (hDiffR.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coordLine u0 i s)).deriv

/-- Specialization of `Papers.arxiv_2609_27646.deriv_comp_coordLine` at `s = u0 i`. -/
theorem deriv_comp_coordLine_self {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hD : IsOpen D) {R : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hR : ContDiffOn ℝ 2 R D)
    {u0 : EuclideanSpace ℝ (Fin (n - 1))} (hu0 : u0 ∈ D) (i : Fin (n - 1)) :
    deriv (R ∘ coordLine u0 i) (u0 i) =
      fderiv ℝ R u0 (EuclideanSpace.single i (1 : ℝ)) := by
  have h := deriv_comp_coordLine hD hR u0 i (self_mem_coordLineComponent hu0 i)
  simpa using h

end CoordinateLines

/-! ### Affine logarithmic sections (Section 5.3, Proposition `prop:affine-log-sections`) -/

section AffineLogSections

/-- Linear underlying map for `L_{i,u0} : ℝ² → ℝⁿ` sending `(x, y)` to
`x • e_i + y • (e_{n-1} + ∑_{j ≠ i} exp (u0 j) • e_j)`. -/
def affineLogSectionLinear {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 fun α : Fin n ↦
    if h : α.1 < n - 1 then
      if ⟨α.1, h⟩ = i then p 0 else Real.exp (u0 ⟨α.1, h⟩) * p 1
    else p 1
  map_add' p q := by
    ext α
    change (if h : α.1 < n - 1 then
        if ⟨α.1, h⟩ = i then p 0 + q 0 else Real.exp (u0 ⟨α.1, h⟩) * (p 1 + q 1)
      else p 1 + q 1) =
      (if h : α.1 < n - 1 then
        if ⟨α.1, h⟩ = i then p 0 else Real.exp (u0 ⟨α.1, h⟩) * p 1
      else p 1) +
      (if h : α.1 < n - 1 then
        if ⟨α.1, h⟩ = i then q 0 else Real.exp (u0 ⟨α.1, h⟩) * q 1
      else q 1)
    split_ifs <;> ring
  map_smul' c p := by
    ext α
    change (if h : α.1 < n - 1 then
        if ⟨α.1, h⟩ = i then c * p 0 else Real.exp (u0 ⟨α.1, h⟩) * (c * p 1)
      else c * p 1) =
      c * (if h : α.1 < n - 1 then
        if ⟨α.1, h⟩ = i then p 0 else Real.exp (u0 ⟨α.1, h⟩) * p 1
      else p 1)
    split_ifs <;> ring

/-- Affine logarithmic section map `L_{i,u0} : ℝ² →ᵃ[ℝ] ℝⁿ` sending `(x, y)` to
`z` with `z_i = x`, `z_{n-1} = y`, and `z_j = Real.exp (u0 j) * y` for `j ≠ i`. -/
def affineLogSection {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (affineLogSectionLinear u0 i).toAffineMap

/-- Unfolding identity for `Papers.arxiv_2609_27646.affineLogSection`. -/
theorem affineLogSection_def {n : ℕ} (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    affineLogSection u0 i = (affineLogSectionLinear u0 i).toAffineMap :=
  rfl

/-- Evaluation of `Papers.arxiv_2609_27646.affineLogSection` at the `i`-th index gives
`p 0`. -/
@[simp]
theorem affineLogSection_apply_cast_self {n : ℕ}
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    affineLogSection u0 i p (Fin.castLE (Nat.sub_le n 1) i) = p 0 := by
  rw [affineLogSection_def]
  change (if h : i.1 < n - 1 then
      if ⟨i.1, h⟩ = i then p 0 else Real.exp (u0 ⟨i.1, h⟩) * p 1
    else p 1) = p 0
  simp [i.isLt]

/-- Evaluation of `Papers.arxiv_2609_27646.affineLogSection` at any ratio index `j ≠ i`
gives `Real.exp (u0 j) * p 1`. -/
@[simp]
theorem affineLogSection_apply_cast_ne {n : ℕ}
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) {i j : Fin (n - 1)} (hji : j ≠ i)
    (p : EuclideanSpace ℝ (Fin 2)) :
    affineLogSection u0 i p (Fin.castLE (Nat.sub_le n 1) j) = Real.exp (u0 j) * p 1 := by
  rw [affineLogSection_def]
  change (if h : j.1 < n - 1 then
      if ⟨j.1, h⟩ = i then p 0 else Real.exp (u0 ⟨j.1, h⟩) * p 1
    else p 1) = Real.exp (u0 j) * p 1
  simp [j.isLt, hji]

/-- Evaluation of `Papers.arxiv_2609_27646.affineLogSection` at the last index `n - 1` gives
`p 1`. -/
@[simp]
theorem affineLogSection_apply_last {n : ℕ} (hn : 1 < n)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    affineLogSection u0 i p ⟨n - 1, Nat.sub_lt (lt_trans Nat.zero_lt_one hn) Nat.zero_lt_one⟩ =
      p 1 := by
  rw [affineLogSection_def]
  change (if h : n - 1 < n - 1 then
      if ⟨n - 1, h⟩ = i then p 0 else Real.exp (u0 ⟨n - 1, h⟩) * p 1
    else p 1) = p 1
  simp

/-- Continuity of `Papers.arxiv_2609_27646.affineLogSection`. -/
theorem continuous_affineLogSection {n : ℕ}
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    Continuous (affineLogSection u0 i) := by
  rw [affineLogSection_def]
  exact (affineLogSectionLinear u0 i).continuous_of_finiteDimensional

/-- Value of `Papers.arxiv_2609_27646.affineLogSection u0 i` at
`p0 = !₂[Real.exp (u0 i + v0), Real.exp v0]` equals `expFromLogCoords (u0, v0)`. -/
@[simp]
theorem affineLogSection_exp_point {n : ℕ} (hn : 1 < n)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) (v0 : ℝ) :
    affineLogSection u0 i !₂[Real.exp (u0 i + v0), Real.exp v0] =
      expFromLogCoords (u0, v0) := by
  ext α
  by_cases h : α.1 < n - 1
  · let j : Fin (n - 1) := ⟨α.1, h⟩
    have hα : α = Fin.castLE (Nat.sub_le n 1) j := rfl
    rw [hα, expFromLogCoords_apply_cast]
    by_cases hji : j = i
    · subst hji
      rw [affineLogSection_apply_cast_self]
      rfl
    · rw [affineLogSection_apply_cast_ne u0 hji]
      change Real.exp (u0 j) * Real.exp v0 = Real.exp (u0 j + v0)
      rw [← Real.exp_add]
  · have hlt : α.1 < n := α.isLt
    have hge : n - 1 ≤ α.1 := Nat.le_of_not_lt h
    have hval : α.1 = n - 1 := by omega
    have hα : α = ⟨n - 1, Nat.sub_lt (lt_trans Nat.zero_lt_one hn) Nat.zero_lt_one⟩ :=
      Fin.ext hval
    rw [hα, affineLogSection_apply_last hn,
      expFromLogCoords_apply_last (lt_trans Nat.zero_lt_one hn)]
    rfl

/-- Ratio coordinates of `affineLogSection u0 i p` for `p ∈ posOrthant 2` lie along
`coordLine u0 i (Real.log (p 0 / p 1))`. -/
theorem logRatioCoord_affineLogSection {n : ℕ} (hn : 1 < n)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ posOrthant 2) :
    logRatioCoord (lt_trans Nat.zero_lt_one hn) (affineLogSection u0 i p) =
      coordLine u0 i (Real.log (p 0 / p 1)) := by
  ext j
  rw [logRatioCoord_apply, affineLogSection_apply_last hn]
  by_cases hji : j = i
  · subst hji
    rw [affineLogSection_apply_cast_self, coordLine_apply_self]
  · rw [affineLogSection_apply_cast_ne u0 hji, coordLine_apply_ne u0 hji,
      mul_div_cancel_right₀ _ (hp 1).ne', Real.log_exp]

/-- Scale coordinate of `affineLogSection u0 i p` equals `Real.log (p 1)`. -/
theorem logScaleCoord_affineLogSection {n : ℕ} (hn : 1 < n)
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    logScaleCoord (lt_trans Nat.zero_lt_one hn) (affineLogSection u0 i p) = Real.log (p 1) := by
  rw [logScaleCoord_apply, affineLogSection_apply_last hn]

/-- Open planar preimage domain `V_{i,u0} = (affineLogSection u0 i) ⁻¹' U ∩ posOrthant 2`. -/
def affineLogSectionDomain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  affineLogSection u0 i ⁻¹' U ∩ posOrthant 2

/-- Unfolding identity for `Papers.arxiv_2609_27646.affineLogSectionDomain`. -/
theorem affineLogSectionDomain_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u0 : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin (n - 1)) :
    affineLogSectionDomain U u0 i = affineLogSection u0 i ⁻¹' U ∩ posOrthant 2 :=
  rfl

/-- Membership characterization for `Papers.arxiv_2609_27646.affineLogSectionDomain`. -/
@[simp]
theorem mem_affineLogSectionDomain_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u0 : EuclideanSpace ℝ (Fin (n - 1))} {i : Fin (n - 1)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineLogSectionDomain U u0 i ↔
      affineLogSection u0 i p ∈ U ∧ p ∈ posOrthant 2 :=
  Iff.rfl

/-- If `U` is open, then `affineLogSectionDomain U u0 i` is open in `ℝ²`. -/
theorem isOpen_affineLogSectionDomain {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (u0 : EuclideanSpace ℝ (Fin (n - 1)))
    (i : Fin (n - 1)) :
    IsOpen (affineLogSectionDomain U u0 i) :=
  (hU.preimage (continuous_affineLogSection u0 i)).inter (isOpen_posOrthant 2)

/-- If `expFromLogCoords (u0, v0) ∈ U`, then
`p0 = !₂[Real.exp (u0 i + v0), Real.exp v0]` lies in `affineLogSectionDomain U u0 i`. -/
theorem mem_affineLogSectionDomain {n : ℕ} (hn : 1 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {u0 : EuclideanSpace ℝ (Fin (n - 1))} {i : Fin (n - 1)}
    {v0 : ℝ} (huv : expFromLogCoords (u0, v0) ∈ U) :
    !₂[Real.exp (u0 i + v0), Real.exp v0] ∈ affineLogSectionDomain U u0 i := by
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa [Set.mem_preimage, affineLogSection_exp_point hn] using huv
  · fin_cases k <;> exact Real.exp_pos _

/-- **Affine logarithmic sections**: given a flat `VRS` Cobb--Douglas model `Y` on `U` with `1 < n`
and `(u0, v0) ∈ logCoordDomain hn U`, there exists an open connected neighborhood
`W₀ ⊆ affineLogSectionDomain U u0 i` of `p0 = !₂[Real.exp (u0 i + v0), Real.exp v0]` whose
log-ratio image lies inside `coordLineComponent (logRatioDomain hn U) u0 i`, on which
`det D²(Y ∘ L_{i,u0}) = 0` and `Real.log (Y (L_{i,u0} p))` satisfies the two-dimensional logarithmic
representation with `H ∘ coordLine u0 i` and `R ∘ coordLine u0 i`. -/
theorem exists_affineLogSection_nhd {n : ℕ} (hn : 1 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (hFlat : IsFlatGraphOn U Y)
    {u0 : EuclideanSpace ℝ (Fin (n - 1))} {v0 : ℝ}
    (huv : (u0, v0) ∈ logCoordDomain (lt_trans Nat.zero_lt_one hn) U) (i : Fin (n - 1)) :
    let hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
    let L := affineLogSection u0 i
    let V := affineLogSectionDomain U u0 i
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[Real.exp (u0 i + v0), Real.exp v0]
    let D := logRatioDomain hn0 U
    let J := coordLineComponent D u0 i
    ∃ W₀ : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W₀ ∧ IsPreconnected W₀ ∧ p0 ∈ W₀ ∧ W₀ ⊆ V ∧
      ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' W₀) ⊆ J ∧
      (∀ p ∈ W₀,
        (hessianMatrix (Y ∘ L) p).det = 0) ∧
      ∀ p ∈ W₀,
        Real.log ((Y ∘ L) p) =
          (logBaseFun U A f ∘ coordLine u0 i) (Real.log (p 0 / p 1)) +
            (logReturnToScale U f ∘ coordLine u0 i) (Real.log (p 0 / p 1)) * Real.log (p 1) := by
  intro hn0 L V p0 D J
  have huvU : expFromLogCoords (u0, v0) ∈ U :=
    (mem_logCoordDomain_iff hn0 hY.subset_posOrthant).mp huv
  have hu0D : u0 ∈ D :=
    (mem_logRatioDomain_iff hn0 hY.subset_posOrthant).mpr ⟨v0, huvU⟩
  have hJ_open : IsOpen J :=
    isOpen_coordLineComponent (isOpen_logRatioDomain hn0 hY.isOpen hY.subset_posOrthant) u0 i
  have hu0i_J : u0 i ∈ J := self_mem_coordLineComponent hu0D i
  have hV_open : IsOpen V := isOpen_affineLogSectionDomain hY.isOpen u0 i
  have hp0V : p0 ∈ V := mem_affineLogSectionDomain hn huvU
  have hRatioCont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) V := by
    intro p hpV
    have hp1 : p 1 ≠ 0 := (hpV.2 1).ne'
    have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
      (EuclideanSpace.proj 0).continuous.continuousAt
    have hc1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
      (EuclideanSpace.proj 1).continuous.continuousAt
    exact ((hc0.div hc1 hp1).log (div_pos (hpV.2 0) (hpV.2 1)).ne').continuousWithinAt
  have hGood_open : IsOpen (V ∩ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) ⁻¹' J) :=
    hRatioCont.isOpen_inter_preimage hV_open hJ_open
  have hp0_ratio : Real.log (p0 0 / p0 1) = u0 i := by
    change Real.log (Real.exp (u0 i + v0) / Real.exp v0) = u0 i
    rw [← Real.exp_sub, add_sub_cancel_right, Real.log_exp]
  have hp0_good : p0 ∈ V ∩ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) ⁻¹' J :=
    ⟨hp0V, by simpa [Set.mem_preimage, hp0_ratio] using hu0i_J⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hGood_open p0 hp0_good
  refine ⟨Metric.ball p0 r, Metric.isOpen_ball, (convex_ball p0 r).isPreconnected,
    Metric.mem_ball_self hr_pos, hr_sub.trans Set.inter_subset_left, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hr_sub hp).2
  · have hFlatV : IsFlatGraphOn V (Y ∘ L) :=
      isFlatGraphOn_comp_affine hY.isOpen hY.contDiffOn hV_open L
        (fun _ hpV ↦ hpV.1) hFlat
    have hL_cd : ContDiffOn ℝ 2 (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)) V := by
      have hEq : (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)) =
          ⇑(affineLogSectionLinear u0 i).toContinuousLinearMap := rfl
      rw [hEq]
      exact (affineLogSectionLinear u0 i).toContinuousLinearMap.contDiff.contDiffOn
    have hCD_V : ContDiffOn ℝ 2 (Y ∘ L) V :=
      hY.contDiffOn.comp hL_cd fun _ hpV ↦ hpV.1
    intro p hp
    exact ((isFlatGraphOn_fin_two_iff_det_hessianMatrix_eq_zero hV_open hCD_V).mp hFlatV)
      p (hr_sub hp).1
  · intro p hp
    have hpV : p ∈ V := (hr_sub hp).1
    have hrep := hY.log_eq_logBaseFun_add_logReturnToScale_mul hn0 hpV.1
    change Real.log (Y (L p)) =
      logBaseFun U A f (coordLine u0 i (Real.log (p 0 / p 1))) +
        logReturnToScale U f (coordLine u0 i (Real.log (p 0 / p 1))) * Real.log (p 1)
    rwa [← logRatioCoord_affineLogSection hn u0 i hpV.2,
      ← logScaleCoord_affineLogSection hn u0 i p]

end AffineLogSections

end

end Papers.arxiv_2609_27646
