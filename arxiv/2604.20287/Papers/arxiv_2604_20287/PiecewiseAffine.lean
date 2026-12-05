module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20287.Construction
public import Papers.arxiv_2604_20287.CurveFTC

/-!
# Three-Strip Cover and Piecewise Affine Structure of the Dislocation Strain

This module provides the three-strip open cover `(leftStripGen, middleStripGen, rightStripGen)`
and finite closed-polygon decomposition of `middleStripGen` for the dislocation strain
`dislocationStrainGen` and piecewise affine deformation `globalDeformGen` of Scardia and Tolotti
(`arXiv:2604.20287`, Sections 2.2--2.3).

## Main declarations

* `coreUnionGen`, `leftStripGen`, `rightStripGen`, `middleStripGen`: core-union and overlapping
  three-strip decomposition of `\Omega`.
* `dislocationStrainGen_on_coreUnionGen`, `leftStripGen_strain_eq`, `rightStripGen_strain_eq`:
  constant-strain and lattice-jump characterizations on the cores and outer strips.
* `exists_middleStrip_finite_closed_cover`: finite closed-polygon cover of `middleStripGen` on
  which `globalDeformGen` is piecewise affine with gradients matching `dislocationStrainGen`.
* `intervalIntegrable_dislocationStrainGen_on_middleStrip`,
  `intervalIntegral_dislocationStrainGen_on_middleStrip`: circulation FTC in `middleStripGen`.

## Source correspondence

* `main.tex`, Sections 2.2--2.3 (Eqs. (12)--(13)).
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open Filter MeasureTheory Set
open scoped Matrix Topology NNReal

/-! ### Evaluation API for `Construction.lean` definitions -/

/-- Explicit piecewise formula for `dislocationStrainGen`. -/
theorem dislocationStrainGen_eval (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ x : EuclideanSpace ℝ (Fin 2)) :
    dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
      if x 0 < -2 * r₁ then
        rotMat (-θ)
      else if x 0 ≤ 0 then
        strainSquare 0 θ τ eps
          (adjCoreRadiusOf r₁ lam eps)
          (dyadicDepthOf r₁ lam eps)
          (activeSquareIndex L r₁ x) b₁ x
      else if x 0 ≤ 2 * r₂ then
        strainSquare 1 θ τ eps
          (adjCoreRadiusOf r₂ lam eps)
          (dyadicDepthOf r₂ lam eps)
          (activeSquareIndex L r₂ x) b₂ x
      else
        rotMat θ := rfl

/-- Explicit piecewise formula for `globalDeformGen`. -/
theorem globalDeformGen_eval (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ x : EuclideanSpace ℝ (Fin 2)) :
    globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
      if x 0 < -2 * r₁ then
        matMulVec (rotMat (-θ)) x
      else if x 0 ≤ 0 then
        deformSquare 0 θ τ eps
          (adjCoreRadiusOf r₁ lam eps)
          (dyadicDepthOf r₁ lam eps)
          (activeSquareIndex L r₁ x) b₁ x
      else if x 0 ≤ 2 * r₂ then
        deformSquare 1 θ τ eps
          (adjCoreRadiusOf r₂ lam eps)
          (dyadicDepthOf r₂ lam eps)
          (activeSquareIndex L r₂ x) b₂ x
      else
        matMulVec (rotMat θ) x := rfl

/-- Explicit piecewise formula for `strainSquare`. -/
theorem strainSquare_eval (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar k : ℕ)
    (b x : EuclideanSpace ℝ (Fin 2)) :
    let ℓ := dyadicRadius r₀ nBar
    let t := transVec i ℓ k
    let y := x - t
    let R := rotMat (grainAngle i θ)
    strainSquare i θ τ eps r₀ nBar k b x =
      if -r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀ then 1
      else if 0 ≤ -sideSign i * y 0 then R
      else if sideSign i * y 0 ≤ y 1 then R
      else if y 1 ≤ -sideSign i * y 0 then R
      else
        let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
        let rPrev := dyadicRadius r₀ (n - 1)
        let rCurr := dyadicRadius r₀ n
        if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
          gradDeltaA i θ τ eps rPrev rCurr b t k
        else
          gradDeltaB i θ τ eps rPrev rCurr b t k := rfl

/-- Explicit piecewise formula for `deformSquare`. -/
theorem deformSquare_eval (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar k : ℕ)
    (b x : EuclideanSpace ℝ (Fin 2)) :
    let ℓ := dyadicRadius r₀ nBar
    let t := transVec i ℓ k
    let y := x - t
    let R := rotMat (grainAngle i θ)
    deformSquare i θ τ eps r₀ nBar k b x =
      if -r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀ then x
      else if 0 ≤ -sideSign i * y 0 then matMulVec R x
      else if sideSign i * y 0 ≤ y 1 then
        matMulVec R x + (sideSign i * (k : ℝ) * τ * eps) • b
      else if y 1 ≤ -sideSign i * y 0 then
        matMulVec R x + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
      else
        let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
        let rPrev := dyadicRadius r₀ (n - 1)
        let rCurr := dyadicRadius r₀ n
        if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
          defDeltaA i θ τ eps rPrev rCurr b t k x
        else
          defDeltaB i θ τ eps rPrev rCurr b t k x := rfl

/-- Explicit formula for `activeSquareIndex`. -/
theorem activeSquareIndex_eval (L ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    activeSquareIndex L ℓ x = min (Nat.floor (-x 1 / (2 * ℓ))) (stripCount L ℓ - 1) := rfl

/-- Explicit formula for `dyadicShellIndex`. -/
theorem dyadicShellIndex_eval (r₀ : ℝ) (nBar : ℕ) (s : ℝ) :
    dyadicShellIndex r₀ nBar s =
      max 1 (min (Nat.floor (Real.logb 2 (s / r₀)) + 1) nBar) := rfl

/-- Membership characterization for `rawSingularSetGen`. -/
theorem mem_rawSingularSetGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rawSingularSetGen L lam eps r₁ r₂ ↔
      (∃ k < stripCount L r₁,
        x - transVec 0 r₁ k ∈ coreBoundary (adjCoreRadiusOf r₁ lam eps)) ∨
      (∃ k < stripCount L r₂,
        x - transVec 1 r₂ k ∈ coreBoundary (adjCoreRadiusOf r₂ lam eps)) := by
  change x ∈ (⋃ k ∈ Finset.range (stripCount L r₁),
      (· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps)) ∪
    (⋃ k ∈ Finset.range (stripCount L r₂),
      (· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps)) ↔ _
  simp only [mem_union, mem_iUnion, Finset.mem_range, mem_image, exists_prop]
  constructor
  · rintro (⟨k, hk, y, hy, rfl⟩ | ⟨k, hk, y, hy, rfl⟩)
    · exact Or.inl ⟨k, hk, by simpa using hy⟩
    · exact Or.inr ⟨k, hk, by simpa using hy⟩
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact Or.inl ⟨k, hk, x - transVec 0 r₁ k, hx, sub_add_cancel _ _⟩
    · exact Or.inr ⟨k, hk, x - transVec 1 r₂ k, hx, sub_add_cancel _ _⟩

/-- Membership characterization for `singularSetGen`. -/
theorem mem_singularSetGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ singularSetGen L lam eps r₁ r₂ ↔
      x ∈ crystalDomain L ∧ x ∈ rawSingularSetGen L lam eps r₁ r₂ := Iff.rfl

/-! ### Three-strip decomposition and core union -/

/-- Union of all translated closed dislocation cores `D_{0,i} + t_{i,k}`. -/
noncomputable def coreUnionGen (L lam eps r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ k ∈ Finset.range (stripCount L r₁),
    (· + transVec 0 r₁ k) '' coreSquare (adjCoreRadiusOf r₁ lam eps)) ∪
  (⋃ k ∈ Finset.range (stripCount L r₂),
    (· + transVec 1 r₂ k) '' coreSquare (adjCoreRadiusOf r₂ lam eps))

theorem mem_coreUnionGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coreUnionGen L lam eps r₁ r₂ ↔
      (∃ k < stripCount L r₁,
        x - transVec 0 r₁ k ∈ coreSquare (adjCoreRadiusOf r₁ lam eps)) ∨
      (∃ k < stripCount L r₂,
        x - transVec 1 r₂ k ∈ coreSquare (adjCoreRadiusOf r₂ lam eps)) := by
  simp only [coreUnionGen, mem_union, mem_iUnion, Finset.mem_range, mem_image, exists_prop]
  constructor
  · rintro (⟨k, hk, y, hy, rfl⟩ | ⟨k, hk, y, hy, rfl⟩)
    · exact Or.inl ⟨k, hk, by simpa using hy⟩
    · exact Or.inr ⟨k, hk, by simpa using hy⟩
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact Or.inl ⟨k, hk, x - transVec 0 r₁ k, hx, sub_add_cancel _ _⟩
    · exact Or.inr ⟨k, hk, x - transVec 1 r₂ k, hx, sub_add_cancel _ _⟩

/-- The finite union of translated core squares `coreUnionGen` is closed. -/
theorem isClosed_coreUnionGen (L lam eps r₁ r₂ : ℝ) :
    IsClosed (coreUnionGen L lam eps r₁ r₂) := by
  refine IsClosed.union ?_ ?_ <;>
  · refine (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ ?_
    exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_coreSquare _)

/-- Positivity and half-width bound `0 < r_0(r)` and `2 r_0(r) ≤ r` when `2 λ ε ≤ r`. -/
theorem adjCoreRadiusOf_pos_and_two_mul_le {r lam eps : ℝ}
    (hcore : 0 < lam * eps) (hle : 2 * lam * eps ≤ r) :
    0 < adjCoreRadiusOf r lam eps ∧ 2 * adjCoreRadiusOf r lam eps ≤ r := by
  have hmem := adjCoreRadiusOf_mem_Ico (by linarith) hcore
  have hr0_pos : 0 < adjCoreRadiusOf r lam eps := lt_of_lt_of_le hcore hmem.1
  have hn : 1 ≤ dyadicDepthOf r lam eps := one_le_dyadicDepthOf hle hcore
  have h2le : 2 * adjCoreRadiusOf r lam eps ≤ r := by
    calc
      2 * adjCoreRadiusOf r lam eps = dyadicRadius (adjCoreRadiusOf r lam eps) 1 := by
        rw [dyadicRadius_succ, dyadicRadius_zero]
      _ ≤ dyadicRadius (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps) :=
        dyadicRadius_mono (le_of_lt hr0_pos) hn
      _ = r := dyadicRadius_adjCoreRadiusOf_depth r lam eps
  exact ⟨hr0_pos, h2le⟩

/-- When `x 1` lies strictly inside square `k`'s vertical interval, `activeSquareIndex` equals
`k`. -/
theorem activeSquareIndex_eq_of_strict_y1 {L r : ℝ} {k : ℕ}
    (hr : 0 < r) (hk : k < stripCount L r) {x : EuclideanSpace ℝ (Fin 2)}
    (hlo : -(2 * (k : ℝ) + 2) * r < x 1) (hhi : x 1 < -(2 * (k : ℝ)) * r) :
    activeSquareIndex L r x = k := by
  rw [activeSquareIndex_eval]
  have h2r : 0 < 2 * r := by positivity
  have hq_lo : (k : ℝ) < -x 1 / (2 * r) := (lt_div_iff₀ h2r).mpr (by linarith)
  have hq_hi : -x 1 / (2 * r) < (k : ℝ) + 1 := (div_lt_iff₀ h2r).mpr (by linarith)
  have hfl : Nat.floor (-x 1 / (2 * r)) = k :=
    (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr ⟨le_of_lt hq_lo, hq_hi⟩
  rw [hfl]
  exact Nat.min_eq_left (by omega)

/-- On every translated dislocation core square `D_{0,i} + t_{i,k}`, the strain
`dislocationStrainGen` equals the identity matrix `1`. -/
theorem dislocationStrainGen_on_coreUnionGen {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ x : EuclideanSpace ℝ (Fin 2)}
    (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hx : x ∈ coreUnionGen L lam eps r₁ r₂) :
    dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = 1 := by
  have ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  rw [mem_coreUnionGen_iff] at hx
  rw [dislocationStrainGen_eval]
  rcases hx with ⟨k, hk, hsq⟩ | ⟨k, hk, hsq⟩
  · have hsq' := mem_coreSquare_iff.mp hsq
    simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_zero] at hsq'
    have hnot_lt : ¬ x 0 < -2 * r₁ := by linarith
    have hle0 : x 0 ≤ 0 := by linarith
    have hact : activeSquareIndex L r₁ x = k :=
      activeSquareIndex_eq_of_strict_y1 (by linarith) hk (by linarith) (by linarith)
    simp only [hnot_lt, hle0, ↓reduceIte, hact]
    exact strainSquare_on_core (by simpa [dyadicRadius_adjCoreRadiusOf_depth] using hsq)
  · have hsq' := mem_coreSquare_iff.mp hsq
    simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_one] at hsq'
    have hnot_lt : ¬ x 0 < -2 * r₁ := by linarith
    have hnot_le0 : ¬ x 0 ≤ 0 := by linarith
    have hle2 : x 0 ≤ 2 * r₂ := by linarith
    have hact : activeSquareIndex L r₂ x = k :=
      activeSquareIndex_eq_of_strict_y1 (by linarith) hk (by linarith) (by linarith)
    simp only [hnot_lt, hnot_le0, hle2, ↓reduceIte, hact]
    exact strainSquare_on_core (by simpa [dyadicRadius_adjCoreRadiusOf_depth] using hsq)

/-- Left open strip `{x ∈ Ω | x₀ < -r₁ + r_{0,1}} \ coreUnionGen`. -/
noncomputable def leftStripGen (L lam eps r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ crystalDomain L | x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps} \ coreUnionGen L lam eps r₁ r₂

/-- Right open strip `{x ∈ Ω | r₂ - r_{0,2} < x₀} \ coreUnionGen`. -/
noncomputable def rightStripGen (L lam eps r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ crystalDomain L | r₂ - adjCoreRadiusOf r₂ lam eps < x 0} \ coreUnionGen L lam eps r₁ r₂

/-- Middle open strip `{x ∈ Ω | -r₁ < x₀ < r₂} \ coreUnionGen`. -/
noncomputable def middleStripGen (L lam eps r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ crystalDomain L | -r₁ < x 0 ∧ x 0 < r₂} \ coreUnionGen L lam eps r₁ r₂

theorem coreUnionGen_def (L lam eps r₁ r₂ : ℝ) :
    coreUnionGen L lam eps r₁ r₂ =
      (⋃ k ∈ Finset.range (stripCount L r₁),
        (· + transVec 0 r₁ k) '' coreSquare (adjCoreRadiusOf r₁ lam eps)) ∪
      (⋃ k ∈ Finset.range (stripCount L r₂),
        (· + transVec 1 r₂ k) '' coreSquare (adjCoreRadiusOf r₂ lam eps)) := rfl

theorem leftStripGen_def (L lam eps r₁ r₂ : ℝ) :
    leftStripGen L lam eps r₁ r₂ =
      {x ∈ crystalDomain L | x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps} \
        coreUnionGen L lam eps r₁ r₂ := rfl

theorem rightStripGen_def (L lam eps r₁ r₂ : ℝ) :
    rightStripGen L lam eps r₁ r₂ =
      {x ∈ crystalDomain L | r₂ - adjCoreRadiusOf r₂ lam eps < x 0} \
        coreUnionGen L lam eps r₁ r₂ := rfl

theorem middleStripGen_def (L lam eps r₁ r₂ : ℝ) :
    middleStripGen L lam eps r₁ r₂ =
      {x ∈ crystalDomain L | -r₁ < x 0 ∧ x 0 < r₂} \ coreUnionGen L lam eps r₁ r₂ := rfl

theorem mem_leftStripGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ leftStripGen L lam eps r₁ r₂ ↔
      x ∈ crystalDomain L ∧ x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps ∧
        x ∉ coreUnionGen L lam eps r₁ r₂ := by
  simp only [leftStripGen, Set.mem_sdiff, mem_ofPred_eq, and_assoc]

theorem mem_rightStripGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightStripGen L lam eps r₁ r₂ ↔
      x ∈ crystalDomain L ∧ r₂ - adjCoreRadiusOf r₂ lam eps < x 0 ∧
        x ∉ coreUnionGen L lam eps r₁ r₂ := by
  simp only [rightStripGen, Set.mem_sdiff, mem_ofPred_eq, and_assoc]

theorem mem_middleStripGen_iff {L lam eps r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ middleStripGen L lam eps r₁ r₂ ↔
      x ∈ crystalDomain L ∧ -r₁ < x 0 ∧ x 0 < r₂ ∧
        x ∉ coreUnionGen L lam eps r₁ r₂ := by
  simp only [middleStripGen, Set.mem_sdiff, mem_ofPred_eq, and_assoc]

/-- On `leftStripGen`, `dislocationStrainGen` is constantly `rotMat (-θ)` and `globalDeformGen`
differs from `rotMat (-θ) x` by an integer multiple of `(\tau\varepsilon) b_1`. -/
theorem leftStripGen_strain_eq {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ x : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁)
    (hx : x ∈ leftStripGen L lam eps r₁ r₂) :
    dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = rotMat (-θ) ∧
      ∃ z : ℤ,
        globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x - matMulVec (rotMat (-θ)) x =
          (τ * eps) • (z • b₁) := by
  have ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have hr₁_pos : 0 < r₁ := by linarith
  rw [mem_leftStripGen_iff] at hx
  rcases hx with ⟨_, hxlt, hxnot⟩
  rw [dislocationStrainGen_eval, globalDeformGen_eval]
  by_cases houter : x 0 < -2 * r₁
  · simp only [houter, ↓reduceIte]; exact ⟨trivial, 0, by simp⟩
  · have hle0 : x 0 ≤ 0 := by linarith
    simp only [houter, hle0, ↓reduceIte]
    set r₀₁ := adjCoreRadiusOf r₁ lam eps
    set k := activeSquareIndex L r₁ x
    have hk : k < stripCount L r₁ := activeSquareIndex_lt hL hr₁_pos x
    have hrad : dyadicRadius r₀₁ (dyadicDepthOf r₁ lam eps) = r₁ :=
      dyadicRadius_adjCoreRadiusOf_depth r₁ lam eps
    rw [strainSquare_eval, deformSquare_eval]
    dsimp only; rw [hrad]
    set y := x - transVec 0 r₁ k
    have hnot_core : ¬ (-r₀₁ ≤ y 0 ∧ y 0 ≤ r₀₁ ∧ -r₀₁ ≤ y 1 ∧ y 1 ≤ r₀₁) := by
      intro hmem
      exact hxnot (mem_coreUnionGen_iff.mpr (Or.inl ⟨k, hk, mem_coreSquare_iff.mpr hmem⟩))
    have hy0_lt : y 0 < r₀₁ := by
      simp only [y, PiLp.sub_apply, transVec_apply_zero, sideSign_zero]; linarith
    simp only [grainAngle_zero, sideSign_zero, one_mul, neg_mul, hnot_core, ↓reduceIte]
    by_cases hy0_nonpos : 0 ≤ -y 0
    · simp only [hy0_nonpos, ↓reduceIte]; exact ⟨trivial, 0, by simp⟩
    · simp only [hy0_nonpos, ↓reduceIte]
      have hy0_pos : 0 < y 0 := by linarith
      have hy1_out : y 1 < -r₀₁ ∨ r₀₁ < y 1 := by
        by_contra h; push Not at h
        exact hnot_core ⟨by linarith, le_of_lt hy0_lt, h.1, h.2⟩
      rcases hy1_out with hy1_lo | hy1_hi
      · have hnot_top : ¬ y 0 ≤ y 1 := by linarith
        have hbot : y 1 ≤ -y 0 := by linarith
        simp only [hnot_top, hbot, ↓reduceIte]
        refine ⟨trivial, (k : ℤ) + 1, ?_⟩
        rw [add_sub_cancel_left]; ext <;> simp <;> ring
      · have htop : y 0 ≤ y 1 := by linarith
        simp only [htop, ↓reduceIte]
        refine ⟨trivial, (k : ℤ), ?_⟩
        rw [add_sub_cancel_left]; ext <;> simp <;> ring

/-- On `rightStripGen`, `dislocationStrainGen` is constantly `rotMat θ` and `globalDeformGen`
differs from `rotMat θ x` by an integer multiple of `(\tau\varepsilon) b_2`. -/
theorem rightStripGen_strain_eq {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ x : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps) (hr₁ : 0 ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hx : x ∈ rightStripGen L lam eps r₁ r₂) :
    dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = rotMat θ ∧
      ∃ z : ℤ,
        globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x - matMulVec (rotMat θ) x =
          (τ * eps) • (z • b₂) := by
  have ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  have hr₂_pos : 0 < r₂ := by linarith
  rw [mem_rightStripGen_iff] at hx
  rcases hx with ⟨_, hxgt, hxnot⟩
  have hnot_lt : ¬ x 0 < -2 * r₁ := by linarith
  have hnot_le0 : ¬ x 0 ≤ 0 := by linarith
  rw [dislocationStrainGen_eval, globalDeformGen_eval]
  simp only [hnot_lt, hnot_le0, ↓reduceIte]
  by_cases hinner : x 0 ≤ 2 * r₂
  · simp only [hinner, ↓reduceIte]
    set r₀₂ := adjCoreRadiusOf r₂ lam eps
    set k := activeSquareIndex L r₂ x
    have hk : k < stripCount L r₂ := activeSquareIndex_lt hL hr₂_pos x
    have hrad : dyadicRadius r₀₂ (dyadicDepthOf r₂ lam eps) = r₂ :=
      dyadicRadius_adjCoreRadiusOf_depth r₂ lam eps
    rw [strainSquare_eval, deformSquare_eval]
    dsimp only; rw [hrad]
    set y := x - transVec 1 r₂ k
    have hnot_core : ¬ (-r₀₂ ≤ y 0 ∧ y 0 ≤ r₀₂ ∧ -r₀₂ ≤ y 1 ∧ y 1 ≤ r₀₂) := by
      intro hmem
      exact hxnot (mem_coreUnionGen_iff.mpr (Or.inr ⟨k, hk, mem_coreSquare_iff.mpr hmem⟩))
    have hy0_gt : -r₀₂ < y 0 := by
      simp only [y, PiLp.sub_apply, transVec_apply_zero, sideSign_one]; linarith
    simp only [grainAngle_one, sideSign_one, neg_mul, one_mul, neg_neg, hnot_core, ↓reduceIte]
    by_cases hy0_nonneg : 0 ≤ y 0
    · simp only [hy0_nonneg, ↓reduceIte]; exact ⟨trivial, 0, by simp⟩
    · simp only [hy0_nonneg, ↓reduceIte]
      have hy0_neg : y 0 < 0 := by linarith
      have hy1_out : y 1 < -r₀₂ ∨ r₀₂ < y 1 := by
        by_contra h; push Not at h
        exact hnot_core ⟨le_of_lt hy0_gt, by linarith, h.1, h.2⟩
      rcases hy1_out with hy1_lo | hy1_hi
      · have hnot_top : ¬ -y 0 ≤ y 1 := by linarith
        have hbot : y 1 ≤ y 0 := by linarith
        simp only [hnot_top, hbot, ↓reduceIte]
        refine ⟨trivial, -((k : ℤ) + 1), ?_⟩
        rw [add_sub_cancel_left]; ext <;> simp <;> ring
      · have htop : -y 0 ≤ y 1 := by linarith
        simp only [htop, ↓reduceIte]
        refine ⟨trivial, -(k : ℤ), ?_⟩
        rw [add_sub_cancel_left]; ext <;> simp <;> ring
  · simp only [hinner, ↓reduceIte]; exact ⟨trivial, 0, by simp⟩

/-! ### Finite closed-polygon cover of `middleStripGen` -/

private lemma isClosed_trapA (i : Fin 2) (r₀ ℓ : ℝ) : IsClosed (trapA i r₀ ℓ) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have heq : trapA i r₀ ℓ = {x | 0 ≤ sideSign i * x 0} ∩ {x | sideSign i * x 0 ≤ x 1} ∩
      {x | r₀ ≤ x 1} ∩ {x | x 1 ≤ ℓ} := by
    ext x; simp only [mem_trapA_iff, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (((isClosed_le continuous_const hc0).inter (isClosed_le hc0 hc1)).inter
    (isClosed_le continuous_const hc1)).inter (isClosed_le hc1 continuous_const)

private lemma isClosed_trapB (i : Fin 2) (r₀ ℓ : ℝ) : IsClosed (trapB i r₀ ℓ) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
  have heq : trapB i r₀ ℓ = {x | 0 ≤ sideSign i * x 0} ∩ {x | sideSign i * x 0 ≤ -x 1} ∩
      {x | r₀ ≤ -x 1} ∩ {x | -x 1 ≤ ℓ} := by
    ext x; simp only [mem_trapB_iff, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (((isClosed_le continuous_const hc0).inter (isClosed_le hc0 hc1)).inter
    (isClosed_le continuous_const hc1)).inter (isClosed_le hc1 continuous_const)

private lemma isClosed_triA (i : Fin 2) (r₀ : ℝ) (n : ℕ) : IsClosed (triA i r₀ n) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).sub continuous_const
  have heq : triA i r₀ n = {x | dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0} ∩
      {x | x 1 ≤ sideSign i * x 0} ∩
      {x | 3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) ≤ x 1} := by
    ext x; simp only [mem_triA_iff, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc1 hc0)).inter
    (isClosed_le hc2 hc1)

private lemma isClosed_triB (i : Fin 2) (r₀ : ℝ) (n : ℕ) : IsClosed (triB i r₀ n) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc0n : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).sub continuous_const
  have heq : triB i r₀ n = {x | sideSign i * x 0 ≤ dyadicRadius r₀ n} ∩
      {x | -sideSign i * x 0 ≤ x 1} ∩
      {x | x 1 ≤ 3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1)} := by
    ext x; simp only [mem_triB_iff, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((isClosed_le hc0 continuous_const).inter (isClosed_le hc0n hc1)).inter
    (isClosed_le hc1 hc2)

private lemma dyadicRadius_rel {r₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) := by
  have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [h, dyadicRadius_succ]

private lemma defDeltaA_eq_affine (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    defDeltaA i θ τ eps rPrev rCurr b t k x =
      matMulVec (gradDeltaA i θ τ eps rPrev rCurr b t k) x +
        defDeltaA i θ τ eps rPrev rCurr b t k 0 := by
  have h := defDeltaA_sub i θ τ eps rPrev rCurr b t k x 0
  rw [sub_zero] at h; rw [← h]; abel

private lemma defDeltaB_eq_affine (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    defDeltaB i θ τ eps rPrev rCurr b t k x =
      matMulVec (gradDeltaB i θ τ eps rPrev rCurr b t k) x +
        defDeltaB i θ τ eps rPrev rCurr b t k 0 := by
  have h := defDeltaB_sub i θ τ eps rPrev rCurr b t k x 0
  rw [sub_zero] at h; rw [← h]; abel

private lemma defDeltaA_eq_defDeltaB_on_diag {i : Fin 2} {θ τ eps rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    {b t x : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hdiag : (x - t) 1 = 3 * sideSign i * (x - t) 0 - 4 * rPrev) :
    defDeltaA i θ τ eps rPrev rCurr b t k x = defDeltaB i θ τ eps rPrev rCurr b t k x := by
  rw [defDeltaA_eq i θ τ eps hr hr_rel b t k x, defDeltaB_eq i θ τ eps hr hr_rel b t k x]
  dsimp only; congr 1; congr 1; rw [hdiag, hr_rel]; field_simp [hr]; ring

private lemma defDeltaB_eq_defDeltaA_on_vert {i : Fin 2} {θ τ eps r₀ : ℝ}
    (hr₀ : 0 < r₀) {m : ℕ} (hm : 1 ≤ m)
    {b t x : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hvert : sideSign i * (x - t) 0 = dyadicRadius r₀ m) :
    defDeltaB i θ τ eps (dyadicRadius r₀ (m - 1)) (dyadicRadius r₀ m) b t k x =
      defDeltaA i θ τ eps (dyadicRadius r₀ m) (dyadicRadius r₀ (m + 1)) b t k x := by
  have hrm_pos := dyadicRadius_pos hr₀ m
  have hrm1_pos := dyadicRadius_pos hr₀ (m - 1)
  have hrel2 : dyadicRadius r₀ (m + 1) = 2 * dyadicRadius r₀ m := dyadicRadius_succ r₀ m
  rw [defDeltaB_eq i θ τ eps (ne_of_gt hrm1_pos) (dyadicRadius_rel hm) b t k x,
    defDeltaA_eq i θ τ eps (ne_of_gt hrm_pos) hrel2 b t k x]
  dsimp only; congr 1; congr 1; rw [hvert, hrel2]; field_simp [ne_of_gt hrm_pos]; ring

private lemma deformSquare_eq_trapA {i : Fin 2} {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b x : EuclideanSpace ℝ (Fin 2)}
    (hnot_core : x - transVec i (dyadicRadius r₀ nBar) k ∉ coreSquare r₀)
    (hpos : 0 < sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0)
    (htop : sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 ≤
      (x - transVec i (dyadicRadius r₀ nBar) k) 1) :
    deformSquare i θ τ eps r₀ nBar k b x =
      matMulVec (rotMat (grainAngle i θ)) x + (sideSign i * (k : ℝ) * τ * eps) • b := by
  rw [mem_coreSquare_iff] at hnot_core
  rw [deformSquare_eval]
  have hnot_neg : ¬ 0 ≤ -sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 := by linarith
  simp only [hnot_core, hnot_neg, htop, ↓reduceIte]

private lemma deformSquare_eq_trapB {i : Fin 2} {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b x : EuclideanSpace ℝ (Fin 2)}
    (hnot_core : x - transVec i (dyadicRadius r₀ nBar) k ∉ coreSquare r₀)
    (hpos : 0 < sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0)
    (hbot : (x - transVec i (dyadicRadius r₀ nBar) k) 1 ≤
      -sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0) :
    deformSquare i θ τ eps r₀ nBar k b x =
      matMulVec (rotMat (grainAngle i θ)) x + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b := by
  rw [mem_coreSquare_iff] at hnot_core
  rw [deformSquare_eval]
  have hnot_neg : ¬ 0 ≤ -sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 := by linarith
  have hnot_top : ¬ sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 ≤
      (x - transVec i (dyadicRadius r₀ nBar) k) 1 := by linarith
  simp only [hnot_core, hnot_neg, hnot_top, hbot, ↓reduceIte]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma deformSquare_eq_triA {i : Fin 2} {θ τ eps r₀ : ℝ} (hr₀ : 0 < r₀)
    {nBar n k : ℕ} (hn1 : 1 ≤ n) (hnnBar : n ≤ nBar) {b x : EuclideanSpace ℝ (Fin 2)}
    (hnot_core : x - transVec i (dyadicRadius r₀ nBar) k ∉ coreSquare r₀)
    (htri : x - transVec i (dyadicRadius r₀ nBar) k ∈ triA i r₀ n) :
    deformSquare i θ τ eps r₀ nBar k b x =
      defDeltaA i θ τ eps (dyadicRadius r₀ (n - 1)) (dyadicRadius r₀ n) b
        (transVec i (dyadicRadius r₀ nBar) k) k x := by
  rw [deformSquare_eval]; dsimp only
  set t := transVec i (dyadicRadius r₀ nBar) k
  set y := x - t
  have hrel_n := dyadicRadius_rel (r₀ := r₀) hn1
  have hrPrev_pos := dyadicRadius_pos hr₀ (n - 1)
  have htri_mem := mem_triA_iff.mp htri
  have hwedge : y ∈ triA i r₀ n ∪ triB i r₀ n := Or.inl htri
  rw [triA_union_triB_eq i (le_of_lt hr₀) hn1] at hwedge
  have hnot_neg : ¬ 0 ≤ -sideSign i * y 0 := by linarith [htri_mem.1]
  rw [mem_coreSquare_iff] at hnot_core
  simp only [hnot_core, hnot_neg, ↓reduceIte]
  by_cases htop : sideSign i * y 0 ≤ y 1
  · simp only [htop, ↓reduceIte]
    rw [defDeltaA_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel_n b t k x]
    have heq1 : sideSign i * y 0 - y 1 = 0 := by linarith [htri_mem.2.1]
    dsimp only; rw [show x - t = y from rfl, heq1]; simp
  · simp only [htop, ↓reduceIte]
    by_cases hbot : y 1 ≤ -sideSign i * y 0
    · simp only [hbot, ↓reduceIte]
      rw [defDeltaA_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel_n b t k x]
      have hsy0 : sideSign i * y 0 = dyadicRadius r₀ (n - 1) := by
        linarith [htri_mem.1, htri_mem.2.2, hbot]
      have hy1 : y 1 = -dyadicRadius r₀ (n - 1) := by linarith [htri_mem.2.2, hsy0, hbot]
      dsimp only; congr 1; congr 1
      rw [show x - t = y from rfl, hsy0, hy1, hrel_n]; field_simp [ne_of_gt hrPrev_pos]; ring
    · simp only [hbot, ↓reduceIte]
      have hy0_lo : r₀ ≤ sideSign i * y 0 :=
        le_trans (by simpa using dyadicRadius_mono (le_of_lt hr₀) (Nat.zero_le (n - 1))) htri_mem.1
      have hy0_hi : sideSign i * y 0 ≤ dyadicRadius r₀ nBar :=
        le_trans hwedge.2.1 (dyadicRadius_mono (le_of_lt hr₀) hnnBar)
      have hspec := dyadicShellIndex_spec hr₀ (le_trans hn1 hnnBar) hy0_lo hy0_hi
      set m := dyadicShellIndex r₀ nBar (sideSign i * y 0)
      rcases lt_trichotomy m n with hlt | hmeq | hgt
      · have hrad_le := dyadicRadius_mono (le_of_lt hr₀) (Nat.le_sub_one_of_lt hlt)
        have hsy0_eq : sideSign i * y 0 = dyadicRadius r₀ m :=
          le_antisymm hspec.2.2.2 (le_trans hrad_le htri_mem.1)
        have hmn1 : m = n - 1 := by
          by_contra hne
          have h1 : dyadicRadius r₀ m < dyadicRadius r₀ (m + 1) := by
            rw [dyadicRadius_succ]; linarith [dyadicRadius_pos hr₀ m]
          linarith [lt_of_lt_of_le h1 (dyadicRadius_mono (le_of_lt hr₀)
            (show m + 1 ≤ n - 1 by omega)), htri_mem.1, hsy0_eq]
        have hrel_m := dyadicRadius_rel (r₀ := r₀) hspec.1
        have hnot_diag : ¬ 3 * sideSign i * y 0 - 4 * dyadicRadius r₀ (m - 1) ≤ y 1 := by
          linarith [not_le.mp htop, hsy0_eq, hrel_m]
        simp only [hnot_diag, ↓reduceIte]
        rw [defDeltaB_eq_defDeltaA_on_vert hr₀ hspec.1 hsy0_eq,
          show m + 1 = n by omega, hmn1]
      · subst hmeq; simp only [htri_mem.2.2, ↓reduceIte]
      · have hrad_le := dyadicRadius_mono (le_of_lt hr₀) (Nat.le_sub_one_of_lt hgt)
        have hsy0_eq : sideSign i * y 0 = dyadicRadius r₀ n :=
          le_antisymm hwedge.2.1 (le_trans hrad_le hspec.2.2.1)
        exfalso; linarith [htri_mem.2.2, not_le.mp htop, hsy0_eq, hrel_n]

private lemma deformSquare_eq_triB {i : Fin 2} {θ τ eps r₀ : ℝ} (hr₀ : 0 < r₀)
    {nBar n k : ℕ} (hn1 : 1 ≤ n) (hnnBar : n ≤ nBar) {b x : EuclideanSpace ℝ (Fin 2)}
    (hnot_core : x - transVec i (dyadicRadius r₀ nBar) k ∉ coreSquare r₀)
    (htri : x - transVec i (dyadicRadius r₀ nBar) k ∈ triB i r₀ n) :
    deformSquare i θ τ eps r₀ nBar k b x =
      defDeltaB i θ τ eps (dyadicRadius r₀ (n - 1)) (dyadicRadius r₀ n) b
        (transVec i (dyadicRadius r₀ nBar) k) k x := by
  rw [deformSquare_eval]; dsimp only
  set t := transVec i (dyadicRadius r₀ nBar) k
  set y := x - t
  have hrel_n := dyadicRadius_rel (r₀ := r₀) hn1
  have hrPrev_pos := dyadicRadius_pos hr₀ (n - 1)
  have htri_mem := mem_triB_iff.mp htri
  have hwedge : y ∈ triA i r₀ n ∪ triB i r₀ n := Or.inr htri
  rw [triA_union_triB_eq i (le_of_lt hr₀) hn1] at hwedge
  have hnot_neg : ¬ 0 ≤ -sideSign i * y 0 := by linarith [hwedge.1]
  rw [mem_coreSquare_iff] at hnot_core
  simp only [hnot_core, hnot_neg, ↓reduceIte]
  by_cases htop : sideSign i * y 0 ≤ y 1
  · simp only [htop, ↓reduceIte]
    rw [defDeltaB_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel_n b t k x]
    have hsy0 : sideSign i * y 0 = dyadicRadius r₀ n := by
      linarith [htri_mem.1, htri_mem.2.2, htop, hrel_n]
    have hy1 : y 1 = dyadicRadius r₀ n := by linarith [htri_mem.2.2, hsy0, htop, hrel_n]
    dsimp only; congr 1; congr 1
    rw [show x - t = y from rfl, hsy0, hy1, hrel_n]; field_simp [ne_of_gt hrPrev_pos]; ring
  · simp only [htop, ↓reduceIte]
    by_cases hbot : y 1 ≤ -sideSign i * y 0
    · simp only [hbot, ↓reduceIte]
      rw [defDeltaB_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel_n b t k x]
      have heq1 : sideSign i * y 0 + y 1 = 0 := by linarith [htri_mem.2.1]
      dsimp only; rw [show x - t = y from rfl, heq1]; simp
    · simp only [hbot, ↓reduceIte]
      have hy0_lo : r₀ ≤ sideSign i * y 0 :=
        le_trans (by simpa using dyadicRadius_mono (le_of_lt hr₀) (Nat.zero_le (n - 1))) hwedge.1
      have hy0_hi : sideSign i * y 0 ≤ dyadicRadius r₀ nBar :=
        le_trans htri_mem.1 (dyadicRadius_mono (le_of_lt hr₀) hnnBar)
      have hspec := dyadicShellIndex_spec hr₀ (le_trans hn1 hnnBar) hy0_lo hy0_hi
      set m := dyadicShellIndex r₀ nBar (sideSign i * y 0)
      rcases lt_trichotomy m n with hlt | hmeq | hgt
      · have hrad_le := dyadicRadius_mono (le_of_lt hr₀) (Nat.le_sub_one_of_lt hlt)
        have hsy0_eq : sideSign i * y 0 = dyadicRadius r₀ (n - 1) :=
          le_antisymm (le_trans hspec.2.2.2 hrad_le) hwedge.1
        exfalso; linarith [htri_mem.2.2, not_le.mp hbot, hsy0_eq]
      · subst hmeq
        by_cases hdiag : 3 * sideSign i * y 0 - 4 * dyadicRadius r₀ (m - 1) ≤ y 1
        · simp only [hdiag, ↓reduceIte]
          exact defDeltaA_eq_defDeltaB_on_diag (ne_of_gt hrPrev_pos) hrel_n
            (le_antisymm htri_mem.2.2 hdiag)
        · simp only [hdiag, ↓reduceIte]
      · have hrad_le := dyadicRadius_mono (le_of_lt hr₀) (Nat.le_sub_one_of_lt hgt)
        have hsy0_eq : sideSign i * y 0 = dyadicRadius r₀ n :=
          le_antisymm htri_mem.1 (le_trans hrad_le hspec.2.2.1)
        have hmn1 : n = m - 1 := by
          by_contra hne
          have h1 : dyadicRadius r₀ n < dyadicRadius r₀ (n + 1) := by
            rw [dyadicRadius_succ]; linarith [dyadicRadius_pos hr₀ n]
          linarith [lt_of_lt_of_le h1 (dyadicRadius_mono (le_of_lt hr₀)
            (show n + 1 ≤ m - 1 by omega)), hspec.2.2.1, hsy0_eq]
        have hdiag_m : 3 * sideSign i * y 0 - 4 * dyadicRadius r₀ (m - 1) ≤ y 1 := by
          rw [← hmn1]; linarith [htri_mem.2.1, hsy0_eq]
        simp only [hdiag_m, ↓reduceIte]
        rw [← hmn1, ← (show n + 1 = m by omega)]
        exact (defDeltaB_eq_defDeltaA_on_vert hr₀ hn1 hsy0_eq).symm

private lemma deformSquare_eq_of_lt_square {θ τ eps lam r : ℝ}
    {i : Fin 2} {b x : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℕ}
    (hr : 0 < r) (hlt : k₁ < k₂)
    (hsq₁ : x - transVec i r k₁ ∈ centeredSquare r)
    (hsq₂ : x - transVec i r k₂ ∈ centeredSquare r)
    (hnc₁ : x - transVec i r k₁ ∉ coreSquare (adjCoreRadiusOf r lam eps))
    (hnc₂ : x - transVec i r k₂ ∉ coreSquare (adjCoreRadiusOf r lam eps))
    (hpos : 0 < sideSign i * (x - transVec i r k₁) 0) :
    deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps) k₁ b x =
      deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps) k₂ b x := by
  have hrad := dyadicRadius_adjCoreRadiusOf_depth r lam eps
  have h1 := mem_centeredSquare_iff.mp hsq₁
  have h2 := mem_centeredSquare_iff.mp hsq₂
  simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one] at h1 h2
  have hcast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
  have hk2_eq : (k₂ : ℝ) = (k₁ : ℝ) + 1 := by nlinarith
  have hx1_eq : x 1 = -2 * ((k₁ : ℝ) + 1) * r := by nlinarith
  have hsy0_le : sideSign i * (x - transVec i r k₁) 0 ≤ r := by
    rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
      simp only [PiLp.sub_apply, transVec_apply_zero, hs, one_mul, neg_one_mul] at h1 ⊢ <;> linarith
  have hpos₂ : 0 < sideSign i * (x - transVec i r k₂) 0 := by
    simpa [PiLp.sub_apply, transVec_apply_zero] using hpos
  have hsy0_le₂ : sideSign i * (x - transVec i r k₂) 0 ≤ r := by
    simpa [PiLp.sub_apply, transVec_apply_zero] using hsy0_le
  have hbot₁ : (x - transVec i r k₁) 1 ≤ -sideSign i * (x - transVec i r k₁) 0 := by
    have hy1 : (x - transVec i r k₁) 1 = -r := by
      simp only [PiLp.sub_apply, transVec_apply_one, hx1_eq]; ring
    linarith
  have htop₂ : sideSign i * (x - transVec i r k₂) 0 ≤ (x - transVec i r k₂) 1 := by
    have hy2 : (x - transVec i r k₂) 1 = r := by
      simp only [PiLp.sub_apply, transVec_apply_one, hx1_eq, hk2_eq]; ring
    linarith
  rw [deformSquare_eq_trapB (by simpa [hrad] using hnc₁) (by simpa [hrad] using hpos)
      (by simpa [hrad] using hbot₁),
    deformSquare_eq_trapA (by simpa [hrad] using hnc₂) (by simpa [hrad] using hpos₂)
      (by simpa [hrad] using htop₂), hk2_eq]

private lemma deformSquare_activeSquareIndex_eq {L θ τ eps lam r : ℝ}
    {i : Fin 2} {b x : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hL : 0 < L) (hcore : 0 < lam * eps) (hle : 2 * lam * eps ≤ r)
    (hxΩ : x ∈ crystalDomain L)
    (hnc_k : x - transVec i r k ∉ coreSquare (adjCoreRadiusOf r lam eps))
    (hnc_act : x - transVec i r (activeSquareIndex L r x) ∉
      coreSquare (adjCoreRadiusOf r lam eps))
    (hy_sq : x - transVec i r k ∈ centeredSquare r)
    (hpos : 0 < sideSign i * (x - transVec i r k) 0) :
    deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (activeSquareIndex L r x) b x =
      deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps) k b x := by
  have ⟨hr0_pos, h2r0⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle
  have hr_pos : 0 < r := by linarith
  have hmem_act : x - transVec i r (activeSquareIndex L r x) ∈ centeredSquare r := by
    have hx0_mem := mem_centeredSquare_iff.mp hy_sq
    simp only [PiLp.sub_apply, transVec_apply_zero] at hx0_mem
    have hxΩ' := mem_crystalDomain_iff.mp hxΩ
    fin_cases i
    · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_left hL hr_pos
        (mem_stripInnerLeft_iff.mpr ⟨by simp at hx0_mem; linarith, by simp at hx0_mem; linarith,
          hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
    · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_right hL hr_pos
        (mem_stripInnerRight_iff.mpr ⟨by simp at hx0_mem; linarith, by simp at hx0_mem; linarith,
          hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
  rcases lt_trichotomy k (activeSquareIndex L r x) with hlt | hkeq | hgt
  · exact (deformSquare_eq_of_lt_square hr_pos hlt hy_sq hmem_act hnc_k hnc_act hpos).symm
  · rw [hkeq]
  · exact deformSquare_eq_of_lt_square hr_pos hgt hmem_act hy_sq hnc_act hnc_k
      (by simpa [PiLp.sub_apply, transVec_apply_zero] using hpos)

private lemma deformSquare_on_axis_eq {L τ lam eps θ r : ℝ}
    {i : Fin 2} {b x : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps) (hle : 2 * lam * eps ≤ r)
    (hxΩ : x ∈ crystalDomain L) (hx0 : x 0 = 0) :
    deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (activeSquareIndex L r x) b x =
      matMulVec (rotMat (grainAngle i θ)) x -
        (sideSign i * (τ * eps / (2 * r)) * x 1) • b := by
  have ⟨hr0_pos, h2r0⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle
  have hr_pos : 0 < r := by linarith
  set r₀ := adjCoreRadiusOf r lam eps
  set nBar := dyadicDepthOf r lam eps
  set k := activeSquareIndex L r x
  have hnBar := one_le_dyadicDepthOf hle hcore
  have hrad := dyadicRadius_adjCoreRadiusOf_depth r lam eps
  have hrel := dyadicRadius_rel (r₀ := r₀) hnBar
  have hmem_sq : x - transVec i r k ∈ centeredSquare r := by
    have hxΩ' := mem_crystalDomain_iff.mp hxΩ
    fin_cases i
    · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_left hL hr_pos
        (mem_stripInnerLeft_iff.mpr ⟨by linarith, by linarith, hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
    · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_right hL hr_pos
        (mem_stripInnerRight_iff.mpr ⟨by linarith, by linarith, hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
  have hsq := mem_centeredSquare_iff.mp hmem_sq
  have hsy0 : sideSign i * (x - transVec i r k) 0 = r := by
    rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
      simp [PiLp.sub_apply, transVec_apply_zero, hx0, hs]
  have hnot_core : x - transVec i (dyadicRadius r₀ nBar) k ∉ coreSquare r₀ := by
    rw [hrad, mem_coreSquare_iff]; intro hc
    rcases sideSign_eq_one_or_neg_one i with hs | hs
    · simp only [hs, one_mul] at hsy0; linarith [hc.2.1]
    · simp only [hs, neg_one_mul] at hsy0; linarith [hc.1]
  have htriB : x - transVec i (dyadicRadius r₀ nBar) k ∈ triB i r₀ nBar := by
    rw [mem_triB_iff, hrad, hsy0]
    exact ⟨le_rfl, by linarith [hsq.2.2.1], by linarith [hsq.2.2.2, hrad, hrel]⟩
  rw [deformSquare_eq_triB hr0_pos hnBar le_rfl hnot_core htriB,
    defDeltaB_eq i θ τ eps (ne_of_gt (dyadicRadius_pos hr0_pos _)) hrel b _ k x]
  dsimp only; rw [hrad, hsy0]
  have hy1 : (x - transVec i r k) 1 = x 1 + (2 * (k : ℝ) + 1) * r := by
    simp only [PiLp.sub_apply, transVec_apply_one]; ring
  rw [hy1]
  ext <;> simp <;> field_simp [ne_of_gt hr_pos] <;> ring

private inductive MiddlePiece
  | trapA (i : Fin 2) (k : ℕ)
  | trapB (i : Fin 2) (k : ℕ)
  | triA (i : Fin 2) (k n : ℕ)
  | triB (i : Fin 2) (k n : ℕ)
  deriving DecidableEq

/-- `middleStripGen` admits a finite cover by closed convex polygons on which `globalDeformGen`
is affine and whose constant gradients agree with `dislocationStrainGen`. -/
theorem exists_middleStrip_finite_closed_cover {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁) :
    ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
        (A : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
        (c : Fin m → EuclideanSpace ℝ (Fin 2)),
      (∀ j, IsClosed (P j)) ∧
      (∀ j, ∀ x ∈ P j ∩ middleStripGen L lam eps r₁ r₂,
        globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x = matMulVec (A j) x + c j) ∧
      (∀ x ∈ middleStripGen L lam eps r₁ r₂,
        ∃ j, x ∈ P j ∧ dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = A j) := by
  have ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  let rf : Fin 2 → ℝ := fun i ↦ if i = 0 then r₁ else r₂
  let r₀f : Fin 2 → ℝ := fun i ↦ adjCoreRadiusOf (rf i) lam eps
  let nf : Fin 2 → ℕ := fun i ↦ dyadicDepthOf (rf i) lam eps
  let bf : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then b₁ else b₂
  let piecesSide : Fin 2 → Finset MiddlePiece := fun i ↦
    (Finset.range (stripCount L (rf i))).biUnion fun k ↦
      ({MiddlePiece.trapA i k, MiddlePiece.trapB i k} : Finset MiddlePiece) ∪
      (Finset.Icc 1 (nf i)).biUnion fun n ↦
        ({MiddlePiece.triA i k n, MiddlePiece.triB i k n} : Finset MiddlePiece)
  let pieces : Finset MiddlePiece := piecesSide 0 ∪ piecesSide 1
  let P₀ : MiddlePiece → Set (EuclideanSpace ℝ (Fin 2)) := fun
    | .trapA i k => (· + transVec i (rf i) k) '' trapA i (r₀f i) (rf i)
    | .trapB i k => (· + transVec i (rf i) k) '' trapB i (r₀f i) (rf i)
    | .triA i k n => (· + transVec i (rf i) k) '' triA i (r₀f i) n
    | .triB i k n => (· + transVec i (rf i) k) '' triB i (r₀f i) n
  let A₀ : MiddlePiece → Matrix (Fin 2) (Fin 2) ℝ := fun
    | .trapA i _ | .trapB i _ => rotMat (grainAngle i θ)
    | .triA i k n => gradDeltaA i θ τ eps (dyadicRadius (r₀f i) (n - 1))
        (dyadicRadius (r₀f i) n) (bf i) (transVec i (rf i) k) k
    | .triB i k n => gradDeltaB i θ τ eps (dyadicRadius (r₀f i) (n - 1))
        (dyadicRadius (r₀f i) n) (bf i) (transVec i (rf i) k) k
  let c₀ : MiddlePiece → EuclideanSpace ℝ (Fin 2) := fun
    | .trapA i k => (sideSign i * (k : ℝ) * τ * eps) • bf i
    | .trapB i k => (sideSign i * ((k : ℝ) + 1) * τ * eps) • bf i
    | .triA i k n => defDeltaA i θ τ eps (dyadicRadius (r₀f i) (n - 1))
        (dyadicRadius (r₀f i) n) (bf i) (transVec i (rf i) k) k 0
    | .triB i k n => defDeltaB i θ τ eps (dyadicRadius (r₀f i) (n - 1))
        (dyadicRadius (r₀f i) n) (bf i) (transVec i (rf i) k) k 0
  have hP₀_closed : ∀ p ∈ pieces, IsClosed (P₀ p) := fun p _ ↦ by
    cases p with
    | trapA i k => exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_trapA _ _ _)
    | trapB i k => exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_trapB _ _ _)
    | triA i k n => exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_triA _ _ _)
    | triB i k n => exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_triB _ _ _)
  have hto_local : ∀ (i : Fin 2) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ middleStripGen L lam eps r₁ r₂ → k < stripCount L (rf i) →
      x - transVec i (rf i) k ∈ centeredSquare (rf i) →
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
        deformSquare i θ τ eps (r₀f i) (nf i) k (bf i) x := by
    intro i k x hxM hk hsq
    have hxM' := mem_middleStripGen_iff.mp hxM
    have hsq' := mem_centeredSquare_iff.mp hsq
    have hle_i : 2 * lam * eps ≤ rf i := by fin_cases i <;> assumption
    have hrf_pos : 0 < rf i := by fin_cases i <;> assumption
    have hnc : ∀ m < stripCount L (rf i), x - transVec i (rf i) m ∉ coreSquare (r₀f i) :=
      fun m hm hmem ↦ by
        fin_cases i
        · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inl ⟨m, hm, hmem⟩))
        · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inr ⟨m, hm, hmem⟩))
    have hpos : 0 < sideSign i * (x - transVec i (rf i) k) 0 := by
      fin_cases i <;> simp [rf, PiLp.sub_apply]
      · linarith [hxM'.2.1]
      · linarith [hxM'.2.2.1]
    have hglob_eq : globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
        deformSquare i θ τ eps (r₀f i) (nf i) (activeSquareIndex L (rf i) x) (bf i) x := by
      rw [globalDeformGen_eval]
      have hnot_lt : ¬ x 0 < -2 * r₁ := by linarith [hxM'.2.1]
      simp only [hnot_lt, ↓reduceIte]
      fin_cases i
      · have hx0_le : x 0 ≤ 0 := by
          simp [rf, PiLp.sub_apply] at hsq'
          linarith
        simp [hx0_le, rf, r₀f, nf, bf]
      · have hx0_ge : 0 ≤ x 0 := by
          simp [rf, PiLp.sub_apply] at hsq'
          linarith
        by_cases hx0 : x 0 = 0
        · simp only [le_of_eq hx0, ↓reduceIte, rf, r₀f, nf, bf, Fin.mk_one, Fin.one_eq_zero_iff]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          rw [deformSquare_on_axis_eq (i := 0) hL hcore hle₁ hxM'.1 hx0,
            deformSquare_on_axis_eq (i := 1) hL hcore hle₂ hxM'.1 hx0]
          have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * x 1) hcompat
          have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 * x 1) hcompat
          simp only [PiLp.add_apply, PiLp.smul_apply, e₁_apply_zero, e₁_apply_one,
            smul_eq_mul, mul_one, mul_zero, zero_mul] at hc0 hc1
          ring_nf at hc0 hc1
          ext
          · simp only [PiLp.sub_apply, PiLp.smul_apply, matMulVec_apply_zero, grainAngle_zero,
              grainAngle_one, rotMat_zero_zero, rotMat_zero_one, sideSign_zero, sideSign_one,
              Real.sin_neg, Real.cos_neg, neg_neg, hx0, mul_zero, zero_add, smul_eq_mul]
            ring_nf
            linarith
          · simp only [PiLp.sub_apply, PiLp.smul_apply, matMulVec_apply_one, grainAngle_zero,
              grainAngle_one, rotMat_one_zero, rotMat_one_one, sideSign_zero, sideSign_one,
              Real.cos_neg, hx0, mul_zero, zero_add, smul_eq_mul]
            ring_nf
            linarith
        · have hx0_pos : ¬ x 0 ≤ 0 := not_le.mpr (lt_of_le_of_ne hx0_ge (Ne.symm hx0))
          have hx0_le2 : x 0 ≤ 2 * r₂ := by linarith [hxM'.2.2.1]
          simp [hx0_pos, hx0_le2, rf, r₀f, nf, bf]
    rw [hglob_eq]
    exact deformSquare_activeSquareIndex_eq hL hcore hle_i hxM'.1 (hnc k hk)
      (hnc _ (activeSquareIndex_lt hL hrf_pos x)) hsq hpos
  have hmem_side : ∀ {p : MiddlePiece}, p ∈ pieces →
      match p with
      | .trapA i k | .trapB i k => k < stripCount L (rf i)
      | .triA i k n | .triB i k n => k < stripCount L (rf i) ∧ 1 ≤ n ∧ n ≤ nf i := by
    intro p hp
    simp only [pieces, piecesSide, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hp
    rcases hp with ⟨k, hk, (rfl | rfl) | ⟨n, ⟨hn1, hnn⟩, rfl | rfl⟩⟩ |
        ⟨k, hk, (rfl | rfl) | ⟨n, ⟨hn1, hnn⟩, rfl | rfl⟩⟩
    · exact hk
    · exact hk
    · exact ⟨hk, hn1, hnn⟩
    · exact ⟨hk, hn1, hnn⟩
    · exact hk
    · exact hk
    · exact ⟨hk, hn1, hnn⟩
    · exact ⟨hk, hn1, hnn⟩
  have hP₀_aff : ∀ p ∈ pieces, ∀ x ∈ P₀ p ∩ middleStripGen L lam eps r₁ r₂,
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x = matMulVec (A₀ p) x + c₀ p := by
    intro p hp x ⟨hxP, hxM⟩
    have hxM' := mem_middleStripGen_iff.mp hxM
    have hnc : ∀ (i : Fin 2) (k : ℕ), k < stripCount L (rf i) →
        x - transVec i (rf i) k ∉ coreSquare (r₀f i) := fun i k hk hmem ↦ by
      fin_cases i
      · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inl ⟨k, hk, hmem⟩))
      · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inr ⟨k, hk, hmem⟩))
    have hr0_i : ∀ i : Fin 2, 0 < r₀f i := fun i ↦ by
      fin_cases i <;> assumption
    have hrad_i : ∀ i : Fin 2, dyadicRadius (r₀f i) (nf i) = rf i := fun i ↦
      dyadicRadius_adjCoreRadiusOf_depth (rf i) lam eps
    have hpos_M : ∀ (i : Fin 2) (k : ℕ), 0 < sideSign i * (x - transVec i (rf i) k) 0 :=
      fun i k ↦ by
        fin_cases i <;> simp [rf, PiLp.sub_apply]
        · linarith [hxM'.2.1]
        · linarith [hxM'.2.2.1]
    have hhp := hmem_side hp
    cases p with
    | trapA i k =>
      rcases hxP with ⟨y, hy, rfl⟩
      have hy' : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ trapA i (r₀f i) (rf i) := by
        simpa using hy
      have htm := mem_trapA_iff.mp hy'
      have hsq : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ centeredSquare (rf i) := by
        rw [mem_centeredSquare_iff]
        rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
          simp only [hs, one_mul, neg_one_mul] at htm <;>
          exact ⟨by linarith [hr0_i i], by linarith [hr0_i i], by linarith [hr0_i i], htm.2.2.2⟩
      rw [hto_local i k hxM hhp hsq]
      exact deformSquare_eq_trapA (by simpa [hrad_i i] using hnc i k hhp)
        (by simpa [hrad_i i] using hpos_M i k) (by simpa [hrad_i i] using htm.2.1)
    | trapB i k =>
      rcases hxP with ⟨y, hy, rfl⟩
      have hy' : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ trapB i (r₀f i) (rf i) := by
        simpa using hy
      have htm := mem_trapB_iff.mp hy'
      have hsq : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ centeredSquare (rf i) := by
        rw [mem_centeredSquare_iff]
        rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
          simp only [hs, one_mul, neg_one_mul] at htm <;>
          exact ⟨by linarith [hr0_i i], by linarith [hr0_i i],
            by linarith [hr0_i i], by linarith [hr0_i i]⟩
      rw [hto_local i k hxM hhp hsq]
      have htm21 : sideSign i * y 0 ≤ -y 1 := by simpa using htm.2.1
      exact deformSquare_eq_trapB (by simpa [hrad_i i] using hnc i k hhp)
        (by simpa [hrad_i i] using hpos_M i k) (by simpa [hrad_i i] using (by linarith))
    | triA i k n =>
      rcases hxP with ⟨y, hy, rfl⟩
      have hy' : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ triA i (r₀f i) n := by
        simpa using hy
      have hwedge : (y + transVec i (rf i) k) - transVec i (rf i) k ∈
          triA i (r₀f i) n ∪ triB i (r₀f i) n := Or.inl hy'
      rw [triA_union_triB_eq i (le_of_lt (hr0_i i)) hhp.2.1] at hwedge
      have hrn_le : dyadicRadius (r₀f i) n ≤ rf i :=
        hrad_i i ▸ dyadicRadius_mono (le_of_lt (hr0_i i)) hhp.2.2
      have hsq : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ centeredSquare (rf i) := by
        rw [mem_centeredSquare_iff]
        rw [mem_ofPred_eq] at hwedge
        rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
          simp only [hs, one_mul, neg_one_mul, neg_neg] at hwedge <;>
          exact ⟨by linarith [dyadicRadius_pos (hr0_i i) (n - 1)],
            by linarith [dyadicRadius_pos (hr0_i i) (n - 1)], by linarith, by linarith⟩
      rw [hto_local i k hxM hhp.1 hsq, deformSquare_eq_triA (hr0_i i) hhp.2.1 hhp.2.2
        (by simpa [hrad_i i] using hnc i k hhp.1) (by simpa [hrad_i i] using hy'), hrad_i i]
      exact defDeltaA_eq_affine i θ τ eps _ _ (bf i) _ k _
    | triB i k n =>
      rcases hxP with ⟨y, hy, rfl⟩
      have hy' : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ triB i (r₀f i) n := by
        simpa using hy
      have hwedge : (y + transVec i (rf i) k) - transVec i (rf i) k ∈
          triA i (r₀f i) n ∪ triB i (r₀f i) n := Or.inr hy'
      rw [triA_union_triB_eq i (le_of_lt (hr0_i i)) hhp.2.1] at hwedge
      have hrn_le : dyadicRadius (r₀f i) n ≤ rf i :=
        hrad_i i ▸ dyadicRadius_mono (le_of_lt (hr0_i i)) hhp.2.2
      have hsq : (y + transVec i (rf i) k) - transVec i (rf i) k ∈ centeredSquare (rf i) := by
        rw [mem_centeredSquare_iff]
        rw [mem_ofPred_eq] at hwedge
        rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
          simp only [hs, one_mul, neg_one_mul, neg_neg] at hwedge <;>
          exact ⟨by linarith [dyadicRadius_pos (hr0_i i) (n - 1)],
            by linarith [dyadicRadius_pos (hr0_i i) (n - 1)], by linarith, by linarith⟩
      rw [hto_local i k hxM hhp.1 hsq, deformSquare_eq_triB (hr0_i i) hhp.2.1 hhp.2.2
        (by simpa [hrad_i i] using hnc i k hhp.1) (by simpa [hrad_i i] using hy'), hrad_i i]
      exact defDeltaB_eq_affine i θ τ eps _ _ (bf i) _ k _
  have hcover_side : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ middleStripGen L lam eps r₁ r₂ →
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
        strainSquare i θ τ eps (r₀f i) (nf i) (activeSquareIndex L (rf i) x) (bf i) x →
      x - transVec i (rf i) (activeSquareIndex L (rf i) x) ∈ centeredSquare (rf i) →
      ∃ p ∈ pieces, x ∈ P₀ p ∧ dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = A₀ p := by
    intro i x hxM hstrain hsq
    have hxM' := mem_middleStripGen_iff.mp hxM
    have hle_i : 2 * lam * eps ≤ rf i := by fin_cases i <;> assumption
    have hr0_pos_i : 0 < r₀f i := by fin_cases i <;> assumption
    have hrf_pos_i : 0 < rf i := by fin_cases i <;> assumption
    have hrad_i := dyadicRadius_adjCoreRadiusOf_depth (rf i) lam eps
    have hn_ge1 := one_le_dyadicDepthOf hle_i hcore
    set k := activeSquareIndex L (rf i) x
    have hk := activeSquareIndex_lt hL hrf_pos_i x
    have hnot_core : x - transVec i (rf i) k ∉ coreSquare (r₀f i) := fun hmem ↦ by
      fin_cases i
      · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inl ⟨k, hk, hmem⟩))
      · exact hxM'.2.2.2 (mem_coreUnionGen_iff.mpr (Or.inr ⟨k, hk, hmem⟩))
    set y := x - transVec i (rf i) k
    have hpos : 0 < sideSign i * y 0 := by
      fin_cases i <;> simp [y, rf, PiLp.sub_apply]
      · linarith [hxM'.2.1]
      · linarith [hxM'.2.2.1]
    have hsq' := mem_centeredSquare_iff.mp hsq
    have hsy0_le : sideSign i * y 0 ≤ rf i := by
      rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        simp only [hs, one_mul, neg_one_mul] at hsq' ⊢ <;> linarith
    have hnot_core' := mt mem_coreSquare_iff.mpr hnot_core
    have hnot_neg : ¬ 0 ≤ -sideSign i * y 0 := by linarith
    have hmem_ps : ∀ q ∈ piecesSide i, q ∈ pieces := fun q hq ↦ by
      fin_cases i
      · exact Finset.mem_union_left _ hq
      · exact Finset.mem_union_right _ hq
    rw [hstrain, strainSquare_eval]
    dsimp only; rw [hrad_i]
    rw [ite_eq_right hnot_core', ite_eq_right hnot_neg]
    by_cases htop : sideSign i * y 0 ≤ y 1
    · rw [ite_eq_left htop]
      have hy1_ge : r₀f i ≤ y 1 := by
        by_contra hlt; push Not at hlt; apply hnot_core; rw [mem_coreSquare_iff]
        rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
          simp only [hs, one_mul, neg_one_mul] at hpos htop <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      refine ⟨.trapA i k, hmem_ps _ ?_, ⟨y, mem_trapA_iff.mpr
        ⟨le_of_lt hpos, htop, hy1_ge, hsq'.2.2.2⟩, sub_add_cancel _ _⟩, rfl⟩
      simp only [piecesSide, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨k, hk, Or.inl (Or.inl rfl)⟩
    · rw [ite_eq_right htop]
      by_cases hbot : y 1 ≤ -sideSign i * y 0
      · rw [ite_eq_left hbot]
        have hy1_le : r₀f i ≤ -y 1 := by
          by_contra hlt; push Not at hlt; apply hnot_core; rw [mem_coreSquare_iff]
          rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
            simp only [hs, one_mul, neg_one_mul] at hpos hbot <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        refine ⟨.trapB i k, hmem_ps _ ?_, ⟨y, mem_trapB_iff.mpr
          ⟨le_of_lt hpos, by linarith, hy1_le, by linarith [hsq'.2.2.1]⟩, sub_add_cancel _ _⟩, rfl⟩
        simp only [piecesSide, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨k, hk, Or.inl (Or.inr rfl)⟩
      · rw [ite_eq_right hbot]
        have hsy0_ge : r₀f i ≤ sideSign i * y 0 := by
          by_contra hlt; push Not at hlt; apply hnot_core; rw [mem_coreSquare_iff]
          rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
            simp only [hs, one_mul, neg_one_mul] at hpos htop hbot hlt <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        set n := dyadicShellIndex (r₀f i) (nf i) (sideSign i * y 0)
        have hspec := dyadicShellIndex_spec hr0_pos_i hn_ge1 hsy0_ge (hrad_i.symm ▸ hsy0_le)
        by_cases hdiag : 3 * sideSign i * y 0 - 4 * dyadicRadius (r₀f i) (n - 1) ≤ y 1
        · rw [ite_eq_left hdiag]
          refine ⟨.triA i k n, hmem_ps _ ?_, ⟨y, mem_triA_iff.mpr
            ⟨hspec.2.2.1, le_of_lt (not_le.mp htop), hdiag⟩, sub_add_cancel _ _⟩, rfl⟩
          simp only [piecesSide, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
            Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨k, hk, Or.inr ⟨n, ⟨hspec.1, hspec.2.1⟩, Or.inl rfl⟩⟩
        · rw [ite_eq_right hdiag]
          refine ⟨.triB i k n, hmem_ps _ ?_, ⟨y, mem_triB_iff.mpr
            ⟨hspec.2.2.2, le_of_lt (not_le.mp hbot), le_of_lt (not_le.mp hdiag)⟩,
            sub_add_cancel _ _⟩, rfl⟩
          simp only [piecesSide, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
            Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨k, hk, Or.inr ⟨n, ⟨hspec.1, hspec.2.1⟩, Or.inr rfl⟩⟩
  have hP₀_cover : ∀ x ∈ middleStripGen L lam eps r₁ r₂,
      ∃ p ∈ pieces, x ∈ P₀ p ∧ dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = A₀ p := by
    intro x hxM
    have hxM' := mem_middleStripGen_iff.mp hxM
    have hxΩ' := mem_crystalDomain_iff.mp hxM'.1
    have hnot_lt : ¬ x 0 < -2 * r₁ := by linarith [hxM'.2.1]
    by_cases hx0 : x 0 ≤ 0
    · refine hcover_side 0 x hxM ?_ ?_
      · rw [dislocationStrainGen_eval]; simp only [hnot_lt, hx0, ↓reduceIte, rf, r₀f, nf, bf]
      · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_left hL hr₁_pos
          (mem_stripInnerLeft_iff.mpr ⟨by linarith [hxM'.2.1], hx0, hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
    · refine hcover_side 1 x hxM ?_ ?_
      · have hx0_le2 : x 0 ≤ 2 * r₂ := by linarith [hxM'.2.2.1]
        rw [dislocationStrainGen_eval]
        rw [ite_eq_right hnot_lt, ite_eq_right hx0, ite_eq_left hx0_le2]
        simp [rf, r₀f, nf, bf]
      · exact mem_translatedSquare_iff.mp (mem_translatedSquare_activeSquareIndex_right hL hr₂_pos
          (mem_stripInnerRight_iff.mpr ⟨by linarith, by linarith [hxM'.2.2.1],
            hxΩ'.2.2.1, hxΩ'.2.2.2⟩))
  let e : pieces ≃ Fin pieces.card := pieces.equivFin
  refine ⟨pieces.card, fun j ↦ P₀ (e.symm j).1, fun j ↦ A₀ (e.symm j).1,
    fun j ↦ c₀ (e.symm j).1, fun j ↦ hP₀_closed _ (e.symm j).2,
    fun j x hx ↦ hP₀_aff _ (e.symm j).2 x hx, fun x hxM ↦ ?_⟩
  rcases hP₀_cover x hxM with ⟨p, hp, hxP, hβ⟩
  exact ⟨e ⟨p, hp⟩, by simpa [e.symm_apply_apply] using hxP,
    by simpa [e.symm_apply_apply] using hβ⟩

private lemma middleStrip_ftc_aux
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal} {a b : ℝ}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (hγ : LipschitzWith Kγ γ) (hab : a ≤ b)
    (hγM : ∀ t ∈ Icc a b, γ t ∈ middleStripGen L lam eps r₁ r₂) :
    IntervalIntegrable
        (fun t ↦ mkVec
          (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 0 * deriv γ t 0 +
            dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 1 * deriv γ t 1)
          (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 0 * deriv γ t 0 +
            dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 1 * deriv γ t 1))
        volume a b ∧
      (∫ t in a..b,
        mkVec
          (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 0 * deriv γ t 0 +
            dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 1 * deriv γ t 1)
          (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 0 * deriv γ t 0 +
            dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 1 * deriv γ t 1)) =
        globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ b) -
          globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ a) := by
  rcases exists_middleStrip_finite_closed_cover (L := L) (τ := τ) (lam := lam) (eps := eps)
      (θ := θ) (r₁ := r₁) (r₂ := r₂) (b₁ := b₁) (b₂ := b₂) hL hcore hle₁ hle₂ hcompat with
    ⟨m, P, A, c, hclosed, haff, hcover⟩
  refine ⟨intervalIntegrable_matMulVec_deriv_of_finite_closed_cover hγ hab
      (s := Finset.univ) (P := P) (A := A) (c := c)
      (u := globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (fun j _ ↦ hclosed j)
      (fun j _ t ht hP ↦ haff j (γ t) ⟨hP, hγM t ht⟩)
      (fun t ht ↦ by
        rcases hcover (γ t) (hγM t ht) with ⟨j, hP, hA⟩
        exact ⟨j, Finset.mem_univ j, hP, hA⟩),
    intervalIntegral_matMulVec_deriv_eq_sub_of_finite_closed_cover hγ hab
      (s := Finset.univ) (P := P) (A := A) (c := c)
      (u := globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (fun j _ ↦ hclosed j)
      (fun j _ t ht hP ↦ haff j (γ t) ⟨hP, hγM t ht⟩)
      (fun t ht ↦ by
        rcases hcover (γ t) (hγM t ht) with ⟨j, hP, hA⟩
        exact ⟨j, Finset.mem_univ j, hP, hA⟩)⟩

/-- Interval integrability of `dislocationStrainGen` pulled back along any Lipschitz curve
staying inside `middleStripGen`. -/
theorem intervalIntegrable_dislocationStrainGen_on_middleStrip
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal} {a b : ℝ}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (hγ : LipschitzWith Kγ γ) (hab : a ≤ b)
    (hγM : ∀ t ∈ Icc a b, γ t ∈ middleStripGen L lam eps r₁ r₂) :
    IntervalIntegrable
      (fun t ↦ mkVec
        (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 0 * deriv γ t 0 +
          dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 1 * deriv γ t 1)
        (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 0 * deriv γ t 0 +
          dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 1 * deriv γ t 1))
      volume a b :=
  (middleStrip_ftc_aux hL hcore hle₁ hle₂ hcompat hγ hab hγM).1

/-- Fundamental Theorem of Calculus for `dislocationStrainGen` along any Lipschitz curve
contained in `middleStripGen`. -/
theorem intervalIntegral_dislocationStrainGen_on_middleStrip
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal} {a b : ℝ}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (hγ : LipschitzWith Kγ γ) (hab : a ≤ b)
    (hγM : ∀ t ∈ Icc a b, γ t ∈ middleStripGen L lam eps r₁ r₂) :
    (∫ t in a..b,
      mkVec
        (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 0 * deriv γ t 0 +
          dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 0 1 * deriv γ t 1)
        (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 0 * deriv γ t 0 +
          dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) 1 1 * deriv γ t 1)) =
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ b) -
        globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ a) :=
  (middleStrip_ftc_aux hL hcore hle₁ hle₂ hcompat hγ hab hγM).2

end Papers.arxiv_2604_20287
