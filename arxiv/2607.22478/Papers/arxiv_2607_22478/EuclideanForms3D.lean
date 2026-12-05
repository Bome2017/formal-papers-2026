module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22478.KoszulComplex
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Three-Dimensional Euclidean Form Identifications and Cross-Product Algebra

Canonical continuous linear equivalences identifying constant $0$-, $1$-, $2$-, and $3$-forms
on $\mathbb{R}^3$ with scalars and Euclidean vectors, together with the Euclidean cross product
and single-neuron exterior multiplication formulas used in the 3D $\mathrm{grad}$--$\mathrm{curl}$--
$\mathrm{div}$ complex (`arXiv:2607.22478`).

## Main declarations

* `Papers.arxiv_2607_22478.cross3D`: Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2607_22478.zeroFormEquiv3D`, `Papers.arxiv_2607_22478.oneFormEquiv3D`,
  `Papers.arxiv_2607_22478.twoFormEquiv3D`, `Papers.arxiv_2607_22478.threeFormEquiv3D`:
  canonical continuous linear equivalences identifying $0$-, $1$-, $2$-, and $3$-forms on
  $\mathbb{R}^3$ with $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2607_22478.oneFormEquiv3D_covectorWedge_zero`,
  `Papers.arxiv_2607_22478.twoFormEquiv3D_covectorWedge_one`,
  `Papers.arxiv_2607_22478.threeFormEquiv3D_covectorWedge_two`: 3D single-neuron
  exterior-product formulas.
* `Papers.arxiv_2607_22478.cross3D_eq_zero_iff`,
  `Papers.arxiv_2607_22478.inner_eq_zero_iff_mem_range_cross3D`,
  `Papers.arxiv_2607_22478.exists_inner_eq_of_ne_zero`: exactness relations for scalar
  multiplication, cross product, and inner product in $\mathbb{R}^3$.

## Source correspondence

Corresponds to Sections 2 and 5 of `arXiv:2607.22478`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_22478

open ContinuousAlternatingMap

/-! ### Three-dimensional Euclidean identifications and vector algebra -/

section ThreeDim

/-- Cross product on `EuclideanSpace ℝ (Fin 3)`, transported from `crossProduct`. -/
def cross3D (ω a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (crossProduct ω.ofLp a.ofLp)

/-- Definitional unfolding of `cross3D`. -/
theorem cross3D_def (ω a : EuclideanSpace ℝ (Fin 3)) :
    cross3D ω a = (WithLp.equiv 2 (Fin 3 → ℝ)).symm (crossProduct ω.ofLp a.ofLp) := rfl

@[simp, grind =]
theorem cross3D_apply_zero (ω a : EuclideanSpace ℝ (Fin 3)) :
    cross3D ω a 0 = ω 1 * a 2 - ω 2 * a 1 := rfl

@[simp, grind =]
theorem cross3D_apply_one (ω a : EuclideanSpace ℝ (Fin 3)) :
    cross3D ω a 1 = ω 2 * a 0 - ω 0 * a 2 := rfl

@[simp, grind =]
theorem cross3D_apply_two (ω a : EuclideanSpace ℝ (Fin 3)) :
    cross3D ω a 2 = ω 0 * a 1 - ω 1 * a 0 := rfl

@[simp]
theorem cross3D_self (ω : EuclideanSpace ℝ (Fin 3)) : cross3D ω ω = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem inner_cross3D_self (ω a : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ω (cross3D ω a) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- Canonical continuous linear equivalence identifying constant $0$-forms on $\mathbb{R}^3$
with $\mathbb{R}$. -/
def zeroFormEquiv3D :
    (EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun α ↦ α ![]
      invFun := fun c ↦ constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) c
      left_inv := fun α ↦ by
        ext v
        have hv : v = ![] := Subsingleton.elim _ _
        simp [hv]
      right_inv := fun c ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![]).continuous
  continuous_invFun :=
    (constOfIsEmptyLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (ι := Fin 0)).continuous

/-- Definitional unfolding of `zeroFormEquiv3D`. -/
theorem zeroFormEquiv3D_def (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) :
    zeroFormEquiv3D α = α ![] := rfl

@[simp, grind =]
theorem zeroFormEquiv3D_apply (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) :
    zeroFormEquiv3D α = α ![] := rfl

/-- The inverse of `zeroFormEquiv3D` sends `c : ℝ` to `constOfIsEmpty`. -/
theorem zeroFormEquiv3D_symm_eq (c : ℝ) :
    zeroFormEquiv3D.symm c = constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) c := rfl

@[simp, grind =]
theorem zeroFormEquiv3D_symm_apply (c : ℝ) (v : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    zeroFormEquiv3D.symm c v = c := rfl

/-- Canonical continuous linear equivalence identifying constant $1$-forms on $\mathbb{R}^3$
with `EuclideanSpace ℝ (Fin 3)` via the Euclidean inner product. -/
def oneFormEquiv3D :
    (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun α ↦
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ α ![EuclideanSpace.single i 1]
      invFun := fun a ↦ ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ 0 (innerSL ℝ a)
      left_inv := fun α ↦ by
        ext v
        have hv : v = ![v 0] := by
          ext i
          fin_cases i
          rfl
        have hbasis : v 0 = ∑ i : Fin 3, (v 0 i) • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [Pi.single_apply]
        let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ofSubsingleton ℝ _ ℝ 0).symm α
        have hL (x : EuclideanSpace ℝ (Fin 3)) : L x = α ![x] := by
          change α (Function.const (Fin 1) x) = α ![x]
          congr 1
          ext i
          fin_cases i
          rfl
        rw [hv, ofSubsingleton_apply_apply, innerSL_apply_apply, PiLp.inner_apply]
        calc
          ∑ i : Fin 3, inner ℝ (α ![EuclideanSpace.single i 1]) (v 0 i) =
              ∑ i : Fin 3, v 0 i * L (EuclideanSpace.single i 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hL, real_inner_eq_re_inner]
            simp
          _ = L (v 0) := by
            conv_rhs => rw [hbasis, _root_.map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          _ = α ![v 0] := hL (v 0)
      right_inv := fun a ↦ by
        ext i
        simp [PiLp.inner_apply, PiLp.single_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    exact continuous_pi fun i ↦
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        ![EuclideanSpace.single i 1]).continuous
  continuous_invFun :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (ι := Fin 1) 0).continuous.comp (innerSL ℝ).continuous

/-- Definitional unfolding of `oneFormEquiv3D`. -/
theorem oneFormEquiv3D_def (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormEquiv3D α =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ α ![EuclideanSpace.single i 1] := rfl

@[simp, grind =]
theorem oneFormEquiv3D_apply (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) (i : Fin 3) :
    oneFormEquiv3D α i = α ![EuclideanSpace.single i 1] := rfl

/-- The inverse of `oneFormEquiv3D` maps a Euclidean vector `a` to the $1$-form `v ↦ ⟪a, v 0⟫`. -/
theorem oneFormEquiv3D_symm_eq (a : EuclideanSpace ℝ (Fin 3)) :
    oneFormEquiv3D.symm a =
      ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ 0 (innerSL ℝ a) := rfl

@[simp, grind =]
theorem oneFormEquiv3D_symm_apply (a : EuclideanSpace ℝ (Fin 3))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    oneFormEquiv3D.symm a v = inner ℝ a (v 0) := rfl

/-- Helper basis vectors in `EuclideanSpace ℝ (Fin 3)`. -/
private def e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

private def dx3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormEquiv3D.symm (e3 i)

private lemma dx3_apply (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    dx3 i ![v] = v i := by
  simp [dx3, e3, PiLp.inner_apply, PiLp.single_apply]

private lemma basis_expand3 (x : EuclideanSpace ℝ (Fin 3)) :
    x = x 0 • e3 0 + x 1 • e3 1 + x 2 • e3 2 := by
  ext j
  fin_cases j <;> simp [e3]

private lemma twoForm_eq_bilinear_sum (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    β ![u, v] =
      (u 1 * v 2 - u 2 * v 1) * β ![e3 1, e3 2] +
        (u 2 * v 0 - u 0 * v 2) * β ![e3 2, e3 0] +
        (u 0 * v 1 - u 1 * v 0) * β ![e3 0, e3 1] := by
  have hadd₁ (x₁ x₂ y : EuclideanSpace ℝ (Fin 3)) :
      β ![x₁ + x₂, y] = β ![x₁, y] + β ![x₂, y] :=
    β.toAlternatingMap.map_vecCons_add ![y] x₁ x₂
  have hsmul₁ (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
      β ![c • x, y] = c * β ![x, y] :=
    β.toAlternatingMap.map_vecCons_smul ![y] c x
  have hadd₂ (x y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
      β ![x, y₁ + y₂] = β ![x, y₁] + β ![x, y₂] :=
    (β.curryLeft x).toAlternatingMap.map_vecCons_add ![] y₁ y₂
  have hsmul₂ (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
      β ![x, c • y] = c * β ![x, y] :=
    (β.curryLeft x).toAlternatingMap.map_vecCons_smul ![] c y
  have hdiag (i : Fin 3) : β ![e3 i, e3 i] = 0 :=
    β.map_eq_zero_of_eq ![e3 i, e3 i] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have hswap (i j : Fin 3) : β ![e3 i, e3 j] = -β ![e3 j, e3 i] := by
    simpa using β.map_swap ![e3 j, e3 i] (i := 0) (j := 1) Fin.zero_ne_one
  have hu := basis_expand3 u
  have hv := basis_expand3 v
  conv_lhs => rw [hu, hv]
  simp only [hadd₁, hadd₂, hsmul₁, hsmul₂, hdiag, mul_zero, add_zero, zero_add]
  rw [hswap 0 2, hswap 1 0, hswap 2 1]
  ring

/-- Canonical continuous linear equivalence identifying constant $2$-forms on $\mathbb{R}^3$
with `EuclideanSpace ℝ (Fin 3)` via `β ↦ (β(e₁, e₂), β(e₂, e₀), β(e₀, e₁))`. -/
def twoFormEquiv3D :
    (EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun β ↦
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![β ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1],
            β ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1],
            β ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]]
      invFun := fun b ↦
        b 0 • (oneFormEquiv3D.symm (EuclideanSpace.single 1 1)).wedge
            (oneFormEquiv3D.symm (EuclideanSpace.single 2 1)) +
          b 1 • (oneFormEquiv3D.symm (EuclideanSpace.single 2 1)).wedge
              (oneFormEquiv3D.symm (EuclideanSpace.single 0 1)) +
          b 2 • (oneFormEquiv3D.symm (EuclideanSpace.single 0 1)).wedge
              (oneFormEquiv3D.symm (EuclideanSpace.single 1 1))
      left_inv := fun β ↦ by
        ext v
        have hv : v = ![v 0, v 1] := by
          ext i
          fin_cases i <;> rfl
        rw [hv]
        change (β ![e3 1, e3 2] • (dx3 1).wedge (dx3 2) +
          β ![e3 2, e3 0] • (dx3 2).wedge (dx3 0) +
          β ![e3 0, e3 1] • (dx3 0).wedge (dx3 1)) ![v 0, v 1] = β ![v 0, v 1]
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, wedge_apply_one_one, dx3_apply]
        rw [twoForm_eq_bilinear_sum β (v 0) (v 1)]
        ring
      right_inv := fun b ↦ by
        ext i
        fin_cases i <;> simp [PiLp.inner_apply, PiLp.single_apply]
      map_add' := fun β₁ β₂ ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c β ↦ by
        ext i
        fin_cases i <;> simp }
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![e3 1, e3 2]).continuous
    · exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![e3 2, e3 0]).continuous
    · exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![e3 0, e3 1]).continuous
  continuous_invFun := by
    have h0 : Continuous (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : Continuous (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
    have h2 : Continuous (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add
      (h2.smul continuous_const)

/-- Definitional unfolding of `twoFormEquiv3D`. -/
theorem twoFormEquiv3D_def (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormEquiv3D β =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![β ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1],
          β ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1],
          β ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]] := rfl

/-- Component formula for `twoFormEquiv3D`. -/
theorem twoFormEquiv3D_apply (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 3) :
    twoFormEquiv3D β i =
      ![β ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1],
        β ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1],
        β ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]] i := rfl

@[simp, grind =]
theorem twoFormEquiv3D_apply_zero (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormEquiv3D β 0 = β ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := rfl

@[simp, grind =]
theorem twoFormEquiv3D_apply_one (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormEquiv3D β 1 = β ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1] := rfl

@[simp, grind =]
theorem twoFormEquiv3D_apply_two (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormEquiv3D β 2 = β ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := rfl

/-- The inverse of `twoFormEquiv3D` expresses a $2$-form in the cyclic coordinate basis
`dx₁ ∧ dx₂`, `dx₂ ∧ dx₀`, `dx₀ ∧ dx₁`. -/
theorem twoFormEquiv3D_symm_eq (b : EuclideanSpace ℝ (Fin 3)) :
    twoFormEquiv3D.symm b =
      b 0 • (oneFormEquiv3D.symm (EuclideanSpace.single 1 1)).wedge
          (oneFormEquiv3D.symm (EuclideanSpace.single 2 1)) +
        b 1 • (oneFormEquiv3D.symm (EuclideanSpace.single 2 1)).wedge
            (oneFormEquiv3D.symm (EuclideanSpace.single 0 1)) +
        b 2 • (oneFormEquiv3D.symm (EuclideanSpace.single 0 1)).wedge
            (oneFormEquiv3D.symm (EuclideanSpace.single 1 1)) := rfl

@[simp, grind =]
theorem twoFormEquiv3D_symm_apply (b : EuclideanSpace ℝ (Fin 3))
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    twoFormEquiv3D.symm b v = inner ℝ b (cross3D (v 0) (v 1)) := by
  have h : twoFormEquiv3D.symm b v =
      b 0 * (v 0 1 * v 1 2 - v 1 1 * v 0 2) +
        b 1 * (v 0 2 * v 1 0 - v 1 2 * v 0 0) +
        b 2 * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
    rw [twoFormEquiv3D_symm_eq]
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    simp [PiLp.inner_apply, PiLp.single_apply]
  rw [h, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- Canonical continuous linear equivalence identifying constant $3$-forms on $\mathbb{R}^3$
with $\mathbb{R}$ by evaluation on the standard orthonormal basis. -/
def threeFormEquiv3D :
    (EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) ≃L[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.topFormEquiv

/-- Definitional unfolding of `threeFormEquiv3D`. -/
theorem threeFormEquiv3D_def :
    threeFormEquiv3D = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.topFormEquiv := rfl

@[simp, grind =]
theorem threeFormEquiv3D_apply (γ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) :
    threeFormEquiv3D γ = γ (EuclideanSpace.basisFun (Fin 3) ℝ) := by
  rw [threeFormEquiv3D_def, Module.Basis.topFormEquiv_apply, OrthonormalBasis.coe_toBasis]

/-- The inverse of `threeFormEquiv3D` multiplies the continuous determinant form of the standard
orthonormal basis. -/
theorem threeFormEquiv3D_symm_eq (c : ℝ) :
    threeFormEquiv3D.symm c =
      c • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.continuousDet :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.topFormEquiv_symm_eq_smul c

@[simp, grind =]
theorem threeFormEquiv3D_symm_apply (c : ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeFormEquiv3D.symm c v =
      c * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.topFormEquiv_symm_apply c v

/-- Under `zeroFormEquiv3D` and `oneFormEquiv3D`, wedging a $0$-form `c` with `ω` corresponds
to scalar multiplication `c • ω`. -/
theorem oneFormEquiv3D_covectorWedge_zero (ω : EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) :
    oneFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 0 c) = zeroFormEquiv3D c • ω := by
  ext i
  rw [oneFormEquiv3D_apply, covectorWedge_apply, wedge_def, pairedWedge_apply_zero_right]
  have h1 : (![EuclideanSpace.single i (1 : ℝ)] ∘ Fin.cast (Nat.add_comm 1 0)) =
      ![EuclideanSpace.single i (1 : ℝ)] := by
    ext j
    fin_cases j
    rfl
  have h0 : (0 : Fin 0 → EuclideanSpace ℝ (Fin 3)) = ![] := Subsingleton.elim _ _
  rw [h1, h0, oneFormEquiv3D_symm_apply, Matrix.cons_val_zero, ContinuousLinearMap.mul_apply',
    PiLp.inner_apply]
  simp [PiLp.single_apply]
  ring

/-- Under `oneFormEquiv3D` and `twoFormEquiv3D`, wedging a $1$-form `α` with `ω` corresponds
to the cross product `cross3D ω (oneFormEquiv3D α)`. -/
theorem twoFormEquiv3D_covectorWedge_one (ω : EuclideanSpace ℝ (Fin 3))
    (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) :
    twoFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 1 α) =
      cross3D ω (oneFormEquiv3D α) := by
  have h0 : twoFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 1 α) 0 =
      cross3D ω (oneFormEquiv3D α) 0 := by
    rw [twoFormEquiv3D_apply_zero, cross3D_apply_zero, covectorWedge_apply]
    change ((oneFormEquiv3D.symm ω).wedge α)
        ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      ω 1 * oneFormEquiv3D α 2 - ω 2 * oneFormEquiv3D α 1
    rw [wedge_apply_one_one]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have h1 : twoFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 1 α) 1 =
      cross3D ω (oneFormEquiv3D α) 1 := by
    rw [twoFormEquiv3D_apply_one, cross3D_apply_one, covectorWedge_apply]
    change ((oneFormEquiv3D.symm ω).wedge α)
        ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1] =
      ω 2 * oneFormEquiv3D α 0 - ω 0 * oneFormEquiv3D α 2
    rw [wedge_apply_one_one]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have h2 : twoFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 1 α) 2 =
      cross3D ω (oneFormEquiv3D α) 2 := by
    rw [twoFormEquiv3D_apply_two, cross3D_apply_two, covectorWedge_apply]
    change ((oneFormEquiv3D.symm ω).wedge α)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
      ω 0 * oneFormEquiv3D α 1 - ω 1 * oneFormEquiv3D α 0
    rw [wedge_apply_one_one]
    simp [PiLp.inner_apply, PiLp.single_apply]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma covectorWedge_two_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 1]→L[ℝ] ℝ) (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 3 → E) :
    covectorWedge η 2 β u =
      η ![u 0] * β ![u 1, u 2] + η ![u 1] * β ![u 2, u 0] + η ![u 2] * β ![u 0, u 1] := by
  have h₂ {n : ℕ} (e : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 3)) :
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
    rw [← Fin.succ_one_eq_two, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hswap (x y : E) : β ![y, x] = -β ![x, y] := by
    simpa using β.map_swap ![x, y] (i := 0) (j := 1) Fin.zero_ne_one
  have h1 (σ : Equiv.Perm (Fin 3)) :
      (fun i : Fin 1 ↦ u (Fin.cast (Nat.add_comm 1 2) (σ (Fin.castAdd 2 i)))) =
        ![u (σ 0)] := by
    ext i
    fin_cases i
    rfl
  have h2 (σ : Equiv.Perm (Fin 3)) :
      (fun j : Fin 2 ↦ u (Fin.cast (Nat.add_comm 1 2) (σ (Fin.natAdd 1 j)))) =
        ![u (σ 1), u (σ 2)] := by
    ext j
    fin_cases j <;> rfl
  rw [covectorWedge_apply, wedge_def, pairedWedge_apply]
  simp only [Function.comp_def, h1, h2]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Equiv.toEmbedding_apply,
    Equiv.Perm.decomposeFin.symm_sign, Fintype.sum_unique]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one, h₂,
    Equiv.swap_apply_def, Fin.isValue]
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, one_mul,
    Fin.default_eq_zero, Equiv.Perm.default_eq, Equiv.Perm.sign_one, mul_one,
    Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte, Fin.reduceEq, Fin.succ_one_eq_two,
    ContinuousLinearMap.mul_apply', one_smul, mul_neg, Units.neg_smul,
    neg_neg, smul_eq_mul]
  rw [hswap (u 1) (u 2), hswap (u 0) (u 2), hswap (u 0) (u 1)]
  ring

/-- Under `twoFormEquiv3D` and `threeFormEquiv3D`, wedging a $2$-form `β` with `ω` corresponds
to the inner product `inner ℝ ω (twoFormEquiv3D β)`. -/
theorem threeFormEquiv3D_covectorWedge_two (ω : EuclideanSpace ℝ (Fin 3))
    (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) :
    threeFormEquiv3D (covectorWedge (oneFormEquiv3D.symm ω) 2 β) =
      inner ℝ ω (twoFormEquiv3D β) := by
  rw [threeFormEquiv3D_apply, covectorWedge_two_apply]
  simp only [EuclideanSpace.basisFun_apply, oneFormEquiv3D_symm_apply, Matrix.cons_val_zero,
    PiLp.inner_apply, PiLp.single_apply, Fin.sum_univ_three]
  simp
  ring

/-- For a nonzero vector `ω` in $\mathbb{R}^3$, `cross3D ω a = 0` iff `a` is a scalar multiple
of `ω`. -/
theorem cross3D_eq_zero_iff {ω a : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) :
    cross3D ω a = 0 ↔ ∃ c : ℝ, a = c • ω := by
  constructor
  · intro ha
    have hnorm2 : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
    have h0 : ω 1 * a 2 - ω 2 * a 1 = 0 := by simpa using congrArg (fun x ↦ x 0) ha
    have h1 : ω 2 * a 0 - ω 0 * a 2 = 0 := by simpa using congrArg (fun x ↦ x 1) ha
    have h2 : ω 0 * a 1 - ω 1 * a 0 = 0 := by simpa using congrArg (fun x ↦ x 2) ha
    have hsq : ‖ω‖ ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    set c : ℝ := (ω 0 * a 0 + ω 1 * a 1 + ω 2 * a 2) / ‖ω‖ ^ 2
    have hc0 : a 0 = c * ω 0 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hnorm2, hsq]
      linear_combination -ω 1 * h2 + ω 2 * h1
    have hc1 : a 1 = c * ω 1 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hnorm2, hsq]
      linear_combination -ω 2 * h0 + ω 0 * h2
    have hc2 : a 2 = c * ω 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hnorm2, hsq]
      linear_combination -ω 0 * h1 + ω 1 * h0
    refine ⟨c, ?_⟩
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp <;> ring

/-- For a nonzero vector `ω` in $\mathbb{R}^3$, `inner ℝ ω b = 0` iff `b` lies in the range
of `cross3D ω`. -/
theorem inner_eq_zero_iff_mem_range_cross3D {ω b : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) :
    inner ℝ ω b = 0 ↔ ∃ a : EuclideanSpace ℝ (Fin 3), cross3D ω a = b := by
  constructor
  · intro hb
    have hnorm2 : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
    have hdot : ω 0 * b 0 + ω 1 * b 1 + ω 2 * b 2 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hb
      simpa [real_inner_eq_re_inner, mul_comm] using hb
    have hsq : ‖ω‖ ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    set a : EuclideanSpace ℝ (Fin 3) := (‖ω‖ ^ 2)⁻¹ • cross3D b ω
    have ha0 : cross3D ω a 0 = b 0 := by
      rw [cross3D_apply_zero]
      dsimp only [a, PiLp.smul_apply, smul_eq_mul, cross3D_apply_one, cross3D_apply_two]
      field_simp [hnorm2]
      rw [hsq]
      linear_combination -ω 0 * hdot
    have ha1 : cross3D ω a 1 = b 1 := by
      rw [cross3D_apply_one]
      dsimp only [a, PiLp.smul_apply, smul_eq_mul, cross3D_apply_zero, cross3D_apply_two]
      field_simp [hnorm2]
      rw [hsq]
      linear_combination -ω 1 * hdot
    have ha2 : cross3D ω a 2 = b 2 := by
      rw [cross3D_apply_two]
      dsimp only [a, PiLp.smul_apply, smul_eq_mul, cross3D_apply_zero, cross3D_apply_one]
      field_simp [hnorm2]
      rw [hsq]
      linear_combination -ω 2 * hdot
    refine ⟨a, ?_⟩
    ext i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
  · rintro ⟨a, rfl⟩
    exact inner_cross3D_self ω a

/-- For any nonzero vector `ω` in $\mathbb{R}^3$ and scalar `c`, there exists `b` with
`inner ℝ ω b = c`. -/
theorem exists_inner_eq_of_ne_zero {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) (c : ℝ) :
    ∃ b : EuclideanSpace ℝ (Fin 3), inner ℝ ω b = c := by
  have hnorm2 : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
  refine ⟨(c / ‖ω‖ ^ 2) • ω, ?_⟩
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hnorm2]

end ThreeDim

end Papers.arxiv_2607_22478
