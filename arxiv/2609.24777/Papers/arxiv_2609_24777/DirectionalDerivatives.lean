module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Tâm Quang Trinh, "Free Immersions in
   Critical Dimension from Lie Groups", arXiv:2609.24777, https://arxiv.org/abs/2609.24777.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24777.OsculatingFreeness
public import Papers.arxiv_2609_24777.LieRepresentations
import all Papers.arxiv_2609_24777.LieRepresentations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Directional Derivatives and Osculating Freeness Criteria for Group Representations

This module formalizes directional derivatives along one-parameter subgroups and the osculating
freeness criteria for matrix representations `R : G →* GL (Fin q) ℝ` and equivariant maps
`F(g, z) = R(g) *ᵥ v(z)`:

1. **Directional derivatives along left-invariant vector fields**: first- and second-order partial
   derivatives of `t ↦ R(g * orderedFinProd (fun α => γ α (t α)))` at `t = 0` in ordered product
   coordinates, evaluating to `R(g) * X_α` and `R(g) * (X_α * X_β)` for `α ≤ β`.
2. **Osculating freeness criteria**: linear independence characterizations for the osculating
   families of `R` and `F(g, z) = R(g) *ᵥ v(z)` in terms of `repOsculatingMatrices X` and
   `prodOsculatingVectors X v v' v''`, together with the hereditary implication from `F` to `R`
   and the `dim V^G ≤ 2` bound in critical dimension `q_{d+1}` via Haar integration.
3. **Torus and `SO(3)` applications**: the quadratic form injectivity criterion, direct-sum torus
   representations `torusSumRep`, and `d ≤ 4` dimension bound (along with weight spanning), and
   osculating freeness of `ρ_1 : SO(3) → GL_3(ℝ) ⊂ gl_3(ℝ) ≃ ℝ^9` in critical dimension `q_3 = 9`.

See `README.md` (`## Formalization Notes`) for notes on Remark 12 (`ex_quadratic_weights_span`,
`ex_quadratic_weights_not_linearIndependent_counterexample`).

All results are proven under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_24777

open Set Function Topology Filter Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator

section DirectionalDerivatives

/-- Ordered product `f 0 * f 1 * ... * f (d - 1)` of a `Fin d`-indexed family in a monoid. -/
def orderedFinProd {M : Type*} [Monoid M] : ∀ {d : ℕ}, (Fin d → M) → M
  | 0, _ => 1
  | _ + 1, f => f 0 * orderedFinProd (fun i => f i.succ)

@[simp]
theorem orderedFinProd_zero {M : Type*} [Monoid M] (f : Fin 0 → M) : orderedFinProd f = 1 := rfl

@[simp]
theorem orderedFinProd_succ {M : Type*} [Monoid M] {d : ℕ} (f : Fin (d + 1) → M) :
    orderedFinProd f = f 0 * orderedFinProd (fun i => f i.succ) := rfl

theorem orderedFinProd_one {M : Type*} [Monoid M] :
    ∀ {d : ℕ}, orderedFinProd (fun _ : Fin d => (1 : M)) = 1
  | 0 => rfl
  | _ + 1 => by simp [orderedFinProd_one]

theorem orderedFinProd_map {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) :
    ∀ {d : ℕ} (f : Fin d → M), φ (orderedFinProd f) = orderedFinProd (fun i => φ (f i))
  | 0, _ => map_one φ
  | _ + 1, f => by simp [map_mul, orderedFinProd_map φ]

private lemma orderedFinProd_single {M : Type*} [Monoid M] :
    ∀ {d : ℕ} (α : Fin d) (x : M),
      orderedFinProd (fun i : Fin d => if i = α then x else 1) = x
  | 0, α, _ => Fin.elim0 α
  | _ + 1, ⟨0, _⟩, _ => by simp [orderedFinProd_one]
  | _ + 1, ⟨n + 1, h⟩, x => by
    let α' : Fin _ := ⟨n, Nat.lt_of_succ_lt_succ h⟩
    change orderedFinProd (fun i : Fin _ => if i = α'.succ then x else 1) = x
    simp only [orderedFinProd_succ, (Fin.succ_ne_zero α').symm, ↓reduceIte, Fin.succ_inj, one_mul]
    exact orderedFinProd_single α' x

private lemma orderedFinProd_pair {M : Type*} [Monoid M] :
    ∀ {d : ℕ} {α β : Fin d} (_ : α < β) (x y : M),
      orderedFinProd (fun i : Fin d => if i = α then x else if i = β then y else 1) = x * y
  | 0, α, _, _, _, _ => Fin.elim0 α
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, hlt, _, _ => absurd hlt (lt_irrefl _)
  | _ + 1, ⟨0, _⟩, ⟨b + 1, hb⟩, _, x, y => by
    let β' : Fin _ := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    change orderedFinProd (fun i : Fin _ => if i = 0 then x else if i = β'.succ then y else 1) =
      x * y
    simp only [orderedFinProd_succ, ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj]
    exact congrArg (x * ·) (orderedFinProd_single β' y)
  | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, hlt, _, _ => absurd hlt (Fin.not_lt_zero _)
  | _ + 1, ⟨a + 1, ha⟩, ⟨b + 1, hb⟩, hlt, x, y => by
    let α' : Fin _ := ⟨a, Nat.lt_of_succ_lt_succ ha⟩
    let β' : Fin _ := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    change orderedFinProd
      (fun i : Fin _ => if i = α'.succ then x else if i = β'.succ then y else 1) = x * y
    simp only [orderedFinProd_succ, (Fin.succ_ne_zero α').symm, (Fin.succ_ne_zero β').symm,
      ↓reduceIte, Fin.succ_inj, one_mul]
    exact orderedFinProd_pair (Nat.lt_of_succ_lt_succ hlt) x y

/-- Equivalence identifying `q × q` real matrices with vectors in `ℝ^(q * q)`. -/
def matToVecEquiv (q : ℕ) : Matrix (Fin q) (Fin q) ℝ ≃ₗ[ℝ] (Fin (q * q) → ℝ) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by ext i j; simp
  right_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)

private noncomputable def matToVecCLE (q : ℕ) : Matrix (Fin q) (Fin q) ℝ ≃L[ℝ] (Fin (q * q) → ℝ) :=
  (matToVecEquiv q).toContinuousLinearEquiv

private noncomputable def leftMulMatCLM (q : ℕ) (A : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ →L[ℝ] Matrix (Fin q) (Fin q) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := (A * ·), map_add' := mul_add A, map_smul' := fun r M => mul_smul_comm r A M }

private noncomputable def rightMulMatCLM (q : ℕ) (B : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ →L[ℝ] Matrix (Fin q) (Fin q) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := (· * B), map_add' := fun M N => add_mul M N B,
      map_smul' := fun r M => smul_mul_assoc r M B }

private noncomputable def mulMatBilin (q : ℕ) :
    Matrix (Fin q) (Fin q) ℝ →L[ℝ] Matrix (Fin q) (Fin q) ℝ →L[ℝ] Matrix (Fin q) (Fin q) ℝ :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin q) (Fin q) ℝ)

private noncomputable def mulVecBilin (q : ℕ) :
    Matrix (Fin q) (Fin q) ℝ →L[ℝ] (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := (A *ᵥ ·), map_add' := Matrix.mulVec_add A,
          map_smul' := fun r v => Matrix.mulVec_smul A r v }
      map_add' := fun A B => LinearMap.ext fun v => Matrix.add_mulVec A B v
      map_smul' := fun r A => LinearMap.ext fun v => Matrix.smul_mulVec r A v }
    1 (fun A v => by simpa [one_mul] using Matrix.linfty_opNorm_mulVec A v)

private lemma smul_single_one {d : ℕ} (α : Fin d) (s : ℝ) :
    s • (Pi.single α 1 : Fin d → ℝ) = Pi.single α s := by
  funext i; by_cases hi : i = α <;> simp [hi, Pi.single_eq_of_ne]

private lemma differentiableAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiff ℝ 2 f) (v : E) : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y v) x :=
  ((hf.contDiffAt (x := x)).fderiv_right le_rfl).differentiableAt one_ne_zero
    |>.clm_apply (differentiableAt_const v)

/-- First-order directional derivative of a matrix representation `R : G →* GL (Fin q) ℝ` along a
left-translated curve `t ↦ g * γ t`. -/
theorem hasDerivAt_rep_mul_curve {G : Type*} [Group G] {q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : ℝ → G} {X : Matrix (Fin q) (Fin q) ℝ}
    (hX : HasDerivAt (fun t => (R (γ t) : Matrix (Fin q) (Fin q) ℝ)) X 0) (g : G) :
    HasDerivAt (fun t => (R (g * γ t) : Matrix (Fin q) (Fin q) ℝ))
      ((R g : Matrix (Fin q) (Fin q) ℝ) * X) 0 := by
  rw [show (fun t => (R (g * γ t) : Matrix (Fin q) (Fin q) ℝ)) =
      fun t => leftMulMatCLM q (R g : Matrix (Fin q) (Fin q) ℝ)
        (R (γ t) : Matrix (Fin q) (Fin q) ℝ) from funext fun t => by simp [leftMulMatCLM]]
  exact (leftMulMatCLM q (R g : Matrix (Fin q) (Fin q) ℝ)).hasFDerivAt.comp_hasDerivAt 0 hX

private def repCurveMat {G : Type*} [Group G] {q : ℕ}
    (R : G →* GL (Fin q) ℝ) (γ : ℝ → G) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (R (γ t) : Matrix (Fin q) (Fin q) ℝ)

private lemma hasDerivAt_repCurveMat {G : Type*} [Group G] {q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : ℝ → G} {X : Matrix (Fin q) (Fin q) ℝ}
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hX : HasDerivAt (fun t => (R (γ t) : Matrix (Fin q) (Fin q) ℝ)) X 0) (s : ℝ) :
    HasDerivAt (repCurveMat R γ) (repCurveMat R γ s * X) s := by
  have hf : HasDerivAt (fun t : ℝ => t - s) 1 s := by
    simpa using (hasDerivAt_id s).sub_const s
  have h0 : HasDerivAt (fun u => repCurveMat R γ (s + u))
      (repCurveMat R γ s * X) ((fun t : ℝ => t - s) s) := by
    simpa [repCurveMat, hadd, sub_self] using hasDerivAt_rep_mul_curve R hX (γ s)
  have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - s) s h0 hf
  convert hcomp using 2
  · rfl
  · funext t; simp [add_sub_cancel]
  · simp

private lemma contDiff_repCurveMat {G : Type*} [Group G] {q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : ℝ → G} {X : Matrix (Fin q) (Fin q) ℝ}
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hX : HasDerivAt (fun t => (R (γ t) : Matrix (Fin q) (Fin q) ℝ)) X 0) :
    ContDiff ℝ 2 (repCurveMat R γ) := by
  have hd1 : Differentiable ℝ (repCurveMat R γ) := fun s =>
    (hasDerivAt_repCurveMat R hadd hX s).differentiableAt
  have hderiv1 (s : ℝ) : deriv (repCurveMat R γ) s = rightMulMatCLM q X (repCurveMat R γ s) :=
    (hasDerivAt_repCurveMat R hadd hX s).deriv
  have hcd1 : ContDiff ℝ 1 (repCurveMat R γ) := contDiff_one_iff_deriv.mpr
    ⟨hd1, ((rightMulMatCLM q X).continuous.comp hd1.continuous).congr fun s => (hderiv1 s).symm⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨hd1, fun h => absurd h (by decide), funext hderiv1 ▸
      (show ContDiff ℝ 1 (fun s => rightMulMatCLM q X (repCurveMat R γ s)) from
        (rightMulMatCLM q X).contDiff.comp hcd1)⟩

private noncomputable def orderedProdMat {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) (γ : Fin d → ℝ → G) (g : G) (t : Fin d → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (R (g * orderedFinProd fun α : Fin d => γ α (t α)) : Matrix (Fin q) (Fin q) ℝ)

private lemma orderedProdMat_eq_prod {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) (γ : Fin d → ℝ → G) (g : G) (t : Fin d → ℝ) :
    orderedProdMat R γ g t =
      (R g : Matrix (Fin q) (Fin q) ℝ) *
        orderedFinProd fun α : Fin d => repCurveMat R (γ α) (t α) := by
  let φ : G →* Matrix (Fin q) (Fin q) ℝ := (Units.coeHom (Matrix (Fin q) (Fin q) ℝ)).comp R
  change φ (g * orderedFinProd fun α : Fin d => γ α (t α)) =
    φ g * orderedFinProd fun α : Fin d => φ (γ α (t α))
  rw [map_mul, orderedFinProd_map φ]

private lemma contDiff_orderedFinProd {d q : ℕ}
    (M : Fin d → ℝ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ α, ContDiff ℝ 2 (M α)) :
    ContDiff ℝ 2 (fun t : Fin d → ℝ => orderedFinProd fun α : Fin d => M α (t α)) := by
  induction d with
  | zero => simpa using contDiff_const
  | succ d ih =>
    simp only [orderedFinProd_succ]
    refine (mulMatBilin q).isBoundedBilinearMap.contDiff.comp₂
      ((hM 0).comp (contDiff_apply (𝕜 := ℝ) (ι := Fin (d + 1)) (F' := fun _ => ℝ) 0))
      ((ih (fun i => M i.succ) (fun i => hM i.succ)).comp (contDiff_pi.mpr fun i =>
        contDiff_apply (𝕜 := ℝ) (ι := Fin (d + 1)) (F' := fun _ => ℝ) i.succ))

private lemma contDiff_orderedProdMat {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) : ContDiff ℝ 2 (orderedProdMat R γ g) := by
  rw [show orderedProdMat R γ g = fun t => leftMulMatCLM q (R g : Matrix (Fin q) (Fin q) ℝ)
      (orderedFinProd fun α : Fin d => repCurveMat R (γ α) (t α)) from
    funext fun t => orderedProdMat_eq_prod R γ g t]
  exact (leftMulMatCLM q _).contDiff.comp
    (contDiff_orderedFinProd _ fun α => contDiff_repCurveMat R (hadd α) (hX α))

private lemma orderedProdMat_single {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} (h0 : ∀ α, γ α 0 = 1)
    (g : G) (α : Fin d) (s : ℝ) :
    orderedProdMat R γ g (Pi.single α s) =
      (R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s := by
  rw [orderedProdMat_eq_prod]; congr 1
  rw [show (fun i : Fin d => repCurveMat R (γ i) ((Pi.single α s : Fin d → ℝ) i)) =
      fun i : Fin d => if i = α then repCurveMat R (γ α) s else 1 from
    funext fun i => by by_cases hi : i = α <;> simp [hi, repCurveMat, h0],
    orderedFinProd_single α]

private lemma orderedProdMat_single_add_single {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (g : G) {α β : Fin d} (hαβ : α ≤ β) (s u : ℝ) :
    orderedProdMat R γ g ((Pi.single α s : Fin d → ℝ) + u • (Pi.single β 1 : Fin d → ℝ)) =
      (R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s * repCurveMat R (γ β) u := by
  by_cases heq : α = β
  · subst heq
    rw [show (Pi.single α s : Fin d → ℝ) + u • (Pi.single α 1 : Fin d → ℝ) = Pi.single α (s + u)
      from funext fun i => by by_cases hi : i = α <;> simp [hi, Pi.single_eq_of_ne],
      orderedProdMat_single R h0 g α (s + u), mul_assoc]; simp [repCurveMat, hadd]
  · rw [orderedProdMat_eq_prod, mul_assoc]; congr 1
    rw [show (fun i : Fin d =>
        repCurveMat R (γ i) (((Pi.single α s : Fin d → ℝ) + u • (Pi.single β 1 : Fin d → ℝ)) i)) =
        fun i : Fin d => if i = α then repCurveMat R (γ α) s
          else if i = β then repCurveMat R (γ β) u else 1 from funext fun i => by
        by_cases hiα : i = α
        · subst hiα; simp [heq, Pi.single_eq_of_ne]
        · by_cases hiβ : i = β
          · subst hiβ; simp [hiα, Pi.single_eq_of_ne]
          · simp [hiα, hiβ, Pi.single_eq_of_ne, repCurveMat, h0],
      orderedFinProd_pair (lt_of_le_of_ne hαβ heq)]

private lemma hasDerivAt_orderedProd_axis {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) (α : Fin d) :
    HasDerivAt (fun s : ℝ => orderedProdMat R γ g (s • (Pi.single α 1 : Fin d → ℝ)))
      ((R g : Matrix (Fin q) (Fin q) ℝ) * X α) 0 := by
  rw [show (fun s : ℝ => orderedProdMat R γ g (s • (Pi.single α 1 : Fin d → ℝ))) =
      fun s : ℝ => (R (g * γ α s) : Matrix (Fin q) (Fin q) ℝ) from
    funext fun s => by simp [smul_single_one, orderedProdMat_single R h0 g α s, repCurveMat]]
  exact hasDerivAt_rep_mul_curve R (hX α) g

/-- First-order directional derivative of `t ↦ R(g * orderedFinProd (fun i => γ i (t i)))` at
`t = 0`. -/
theorem fderiv_rep_orderedProd_zero {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) (α : Fin d) :
    fderiv ℝ (fun t : Fin d → ℝ =>
      (R (g * orderedFinProd fun i : Fin d => γ i (t i)) : Matrix (Fin q) (Fin q) ℝ))
      0 (Pi.single α (1 : ℝ)) = (R g : Matrix (Fin q) (Fin q) ℝ) * X α := by
  let eα : Fin d → ℝ := Pi.single α 1
  have hline : HasDerivAt (fun s : ℝ => s • eα) eα (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const eα
  have hd : HasFDerivAt (orderedProdMat R γ g)
      (fderiv ℝ (orderedProdMat R γ g) 0) ((0 : ℝ) • eα) := by
    rw [zero_smul]
    exact ((contDiff_orderedProdMat R hadd hX g).differentiable two_ne_zero 0).hasFDerivAt
  have hcomp : HasDerivAt (orderedProdMat R γ g ∘ fun s : ℝ => s • eα)
      (fderiv ℝ (orderedProdMat R γ g) 0 eα) (0 : ℝ) :=
    hd.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique (hasDerivAt_orderedProd_axis R h0 hX g α)

/-- Second-order directional derivative of `t ↦ R(g * orderedFinProd (fun i => γ i (t i)))` at
`t = 0` for `α ≤ β`. -/
theorem second_fderiv_rep_orderedProd_zero {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) {α β : Fin d} (hαβ : α ≤ β) :
    fderiv ℝ (fun y : Fin d → ℝ =>
      fderiv ℝ (fun t : Fin d → ℝ =>
        (R (g * orderedFinProd fun i : Fin d => γ i (t i)) : Matrix (Fin q) (Fin q) ℝ))
        y (Pi.single β (1 : ℝ))) 0 (Pi.single α (1 : ℝ)) =
      (R g : Matrix (Fin q) (Fin q) ℝ) * (X α * X β) := by
  let eα : Fin d → ℝ := Pi.single α 1
  let eβ : Fin d → ℝ := Pi.single β 1
  have hcd := contDiff_orderedProdMat R hadd hX g
  have hline_s : HasDerivAt (fun s : ℝ => s • eα) eα (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const eα
  have hd2 : HasFDerivAt (fun y : Fin d → ℝ => fderiv ℝ (orderedProdMat R γ g) y eβ)
      (fderiv ℝ (fun y : Fin d → ℝ => fderiv ℝ (orderedProdMat R γ g) y eβ) 0) ((0 : ℝ) • eα) := by
    rw [zero_smul]; exact (differentiableAt_fderiv_apply hcd eβ).hasFDerivAt
  have hcomp := hd2.comp_hasDerivAt (0 : ℝ) hline_s
  have hslice : (fun s : ℝ => fderiv ℝ (orderedProdMat R γ g) (s • eα) eβ) =
      fun s : ℝ => ((R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s) * X β := by
    funext s; rw [show s • eα = Pi.single α s from smul_single_one α s]
    have hdu : HasFDerivAt (orderedProdMat R γ g) (fderiv ℝ (orderedProdMat R γ g) (Pi.single α s))
        ((Pi.single α s : Fin d → ℝ) + (0 : ℝ) • eβ) := by
      rw [zero_smul, add_zero]; exact (hcd.differentiable two_ne_zero _).hasFDerivAt
    have hline_u : HasDerivAt (fun u : ℝ => (Pi.single α s : Fin d → ℝ) + u • eβ) eβ (0 : ℝ) := by
      simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) (Pi.single α s : Fin d → ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const eβ)
    have hcurve_u : HasDerivAt
        (fun u : ℝ => orderedProdMat R γ g ((Pi.single α s : Fin d → ℝ) + u • eβ))
        (((R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s) * X β) (0 : ℝ) := by
      rw [show (fun u : ℝ => orderedProdMat R γ g ((Pi.single α s : Fin d → ℝ) + u • eβ)) =
          fun u : ℝ => leftMulMatCLM q ((R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s)
            (repCurveMat R (γ β) u) from
        funext fun u => orderedProdMat_single_add_single R h0 hadd g hαβ s u]
      exact (leftMulMatCLM q _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hX β)
    have hcomp_u : HasDerivAt
        (orderedProdMat R γ g ∘ fun u : ℝ => (Pi.single α s : Fin d → ℝ) + u • eβ)
        (fderiv ℝ (orderedProdMat R γ g) (Pi.single α s) eβ) (0 : ℝ) :=
      hdu.comp_hasDerivAt (0 : ℝ) hline_u
    exact hcomp_u.unique hcurve_u
  have hcurve_s : HasDerivAt (fun s : ℝ => fderiv ℝ (orderedProdMat R γ g) (s • eα) eβ)
      ((R g : Matrix (Fin q) (Fin q) ℝ) * (X α * X β)) (0 : ℝ) := by
    rw [hslice]
    have h1 : HasDerivAt (fun s : ℝ => (R g : Matrix (Fin q) (Fin q) ℝ) * repCurveMat R (γ α) s)
        ((R g : Matrix (Fin q) (Fin q) ℝ) * X α) (0 : ℝ) := by
      simpa [repCurveMat] using hasDerivAt_rep_mul_curve R (hX α) g
    exact ((rightMulMatCLM q (X β)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_deriv
      (by dsimp [rightMulMatCLM]; exact mul_assoc _ _ _)
  exact hcomp.unique hcurve_s

end DirectionalDerivatives

section FreenessCriteria

/-- The family of first-order matrices `X α` and upper-triangular second-order products
`X α * X β` (`α ≤ β`) indexed by `OscIndex d`. -/
def repOsculatingMatrices {d q : ℕ} (X : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    OscIndex d → Matrix (Fin q) (Fin q) ℝ
  | Sum.inl α => X α
  | Sum.inr p => X p.1.1 * X p.1.2

@[simp]
theorem repOsculatingMatrices_inl {d q : ℕ} (X : Fin d → Matrix (Fin q) (Fin q) ℝ) (α : Fin d) :
    repOsculatingMatrices X (Sum.inl α) = X α := rfl

@[simp]
theorem repOsculatingMatrices_inr {d q : ℕ} (X : Fin d → Matrix (Fin q) (Fin q) ℝ) (p : SymPair d) :
    repOsculatingMatrices X (Sum.inr p) = X p.1.1 * X p.1.2 := rfl

/-- The family of `criticalDim (d + 1)` osculating vectors `v'`, `v''`, `X_α *ᵥ v`, `X_α *ᵥ v'`,
and `(X_α * X_β) *ᵥ v` (`α ≤ β`) indexed by `OscIndex (d + 1)`. -/
def prodOsculatingVectors {d q : ℕ} (X : Fin d → Matrix (Fin q) (Fin q) ℝ)
    (v v' v'' : Fin q → ℝ) : OscIndex (d + 1) → (Fin q → ℝ)
  | Sum.inl ⟨0, _⟩ => v'
  | Sum.inl ⟨α + 1, h⟩ => X ⟨α, Nat.lt_of_succ_lt_succ h⟩ *ᵥ v
  | Sum.inr ⟨(⟨0, _⟩, ⟨0, _⟩), _⟩ => v''
  | Sum.inr ⟨(⟨0, _⟩, ⟨α + 1, h⟩), _⟩ => X ⟨α, Nat.lt_of_succ_lt_succ h⟩ *ᵥ v'
  | Sum.inr ⟨(⟨_ + 1, _⟩, ⟨0, _⟩), h⟩ => absurd h (Nat.not_succ_le_zero _)
  | Sum.inr ⟨(⟨α + 1, hα⟩, ⟨β + 1, hβ⟩), _⟩ =>
      (X ⟨α, Nat.lt_of_succ_lt_succ hα⟩ * X ⟨β, Nat.lt_of_succ_lt_succ hβ⟩) *ᵥ v

private lemma osculatingFamily_rep_eq {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) (k : OscIndex d) :
    osculatingFamily (matToVecEquiv q ∘ orderedProdMat R γ g) 0 k =
      matToVecCLE q ((R g : Matrix (Fin q) (Fin q) ℝ) * repOsculatingMatrices X k) := by
  change osculatingFamily (⇑(matToVecCLE q) ∘ orderedProdMat R γ g) 0 k = _
  have hcd := contDiff_orderedProdMat R hadd hX g
  rcases k with α | p
  · simp only [osculatingFamily_inl, repOsculatingMatrices_inl]
    have hcomp := (((matToVecCLE q).hasFDerivAt (x := orderedProdMat R γ g 0)).comp
      (0 : Fin d → ℝ) (hcd.differentiable two_ne_zero 0).hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun hcomp (Pi.single α 1)
    simp only [ContinuousLinearMap.comp_apply] at h1
    exact h1.trans (congrArg (⇑(matToVecCLE q)) (fderiv_rep_orderedProd_zero R h0 hadd hX g α))
  · simp only [osculatingFamily_inr, repOsculatingMatrices_inr]
    change fderiv ℝ (fun y : Fin d → ℝ =>
      fderiv ℝ (⇑(matToVecCLE q) ∘ orderedProdMat R γ g) y (Pi.single p.1.2 (1 : ℝ))) 0
      (Pi.single p.1.1 (1 : ℝ)) = _
    rw [show (fun y : Fin d → ℝ =>
        fderiv ℝ (⇑(matToVecCLE q) ∘ orderedProdMat R γ g) y (Pi.single p.1.2 (1 : ℝ))) =
        fun y : Fin d → ℝ =>
          matToVecCLE q (fderiv ℝ (orderedProdMat R γ g) y (Pi.single p.1.2 (1 : ℝ))) from
      funext fun y => DFunLike.congr_fun (((matToVecCLE q).hasFDerivAt
        (x := orderedProdMat R γ g y)).comp y
          (hcd.differentiable two_ne_zero y).hasFDerivAt).fderiv _]
    have hcomp2 := (((matToVecCLE q).hasFDerivAt
      (x := fderiv ℝ (orderedProdMat R γ g) 0 (Pi.single p.1.2 1))).comp
      (0 : Fin d → ℝ) (differentiableAt_fderiv_apply hcd _).hasFDerivAt).fderiv
    have h2 := DFunLike.congr_fun hcomp2 (Pi.single p.1.1 1)
    simp only [ContinuousLinearMap.comp_apply] at h2
    exact h2.trans
      (congrArg (⇑(matToVecCLE q)) (second_fderiv_rep_orderedProd_zero R h0 hadd hX g p.2))

/-- Osculating freeness of `t ↦ R(g * orderedFinProd (fun α => γ α (t α)))` at `t = 0` holds if
and only if the matrices `X α` and `X α * X β` (`α ≤ β`) are linearly independent. -/
theorem prop_partials_rep {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) :
    IsFreeAtEuclidean
      (matToVecEquiv q ∘ fun t : Fin d → ℝ =>
        (R (g * orderedFinProd fun α : Fin d => γ α (t α)) : Matrix (Fin q) (Fin q) ℝ)) 0 ↔
      LinearIndependent ℝ (repOsculatingMatrices X) := by
  let leftG : Matrix (Fin q) (Fin q) ℝ ≃ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ :=
    { toFun := ((R g : Matrix (Fin q) (Fin q) ℝ) * ·),
      invFun := ((((R g)⁻¹ : GL (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ) * ·),
      map_add' := mul_add _, map_smul' := fun r M => mul_smul_comm r _ M,
      left_inv := fun M => by simp [← mul_assoc], right_inv := fun M => by simp [← mul_assoc] }
  let L := (leftG.trans (matToVecEquiv q)).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ 2 (matToVecEquiv q ∘ orderedProdMat R γ g) 0 :=
    ((matToVecCLE q).contDiff.comp (contDiff_orderedProdMat R hadd hX g)).contDiffAt
  have hiff := LinearMap.linearIndependent_iff (v := repOsculatingMatrices X)
    L.toLinearMap (LinearEquiv.ker L.toLinearEquiv)
  change ContDiffAt ℝ 2 (matToVecEquiv q ∘ orderedProdMat R γ g) 0 ∧
    LinearIndependent ℝ (osculatingFamily (matToVecEquiv q ∘ orderedProdMat R γ g) 0) ↔ _
  rw [show osculatingFamily (matToVecEquiv q ∘ orderedProdMat R γ g) 0 =
    L ∘ repOsculatingMatrices X from funext fun k => osculatingFamily_rep_eq R h0 hadd hX g k]
  exact ⟨fun h => hiff.mp h.2, fun h => ⟨hcd, hiff.mpr h⟩⟩

private noncomputable def projZeroCLM (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d + 1)) (φ := fun _ => ℝ) 0

private noncomputable def tailCLM (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Fin.tail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma fderiv_prod_coord {d q : ℕ}
    {Φ : (Fin d → ℝ) → Matrix (Fin q) (Fin q) ℝ} {v : ℝ → (Fin q → ℝ)} {y : Fin (d + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (Fin.tail y)) (hv : DifferentiableAt ℝ v (y 0))
    (h : Fin (d + 1) → ℝ) :
    fderiv ℝ (fun x : Fin (d + 1) → ℝ => Φ (Fin.tail x) *ᵥ v (x 0)) y h =
      fderiv ℝ Φ (Fin.tail y) (Fin.tail h) *ᵥ v (y 0) +
        Φ (Fin.tail y) *ᵥ fderiv ℝ v (y 0) (h 0) := by
  let B := mulVecBilin q
  have hfd := (B.hasFDerivAt.comp y (hΦ.hasFDerivAt.comp y (tailCLM d).hasFDerivAt)).clm_apply
    (hv.hasFDerivAt.comp y (projZeroCLM d).hasFDerivAt)
  have hval := DFunLike.congr_fun hfd.fderiv h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, projZeroCLM, tailCLM,
    ContinuousLinearMap.proj_apply] at hval
  exact hval.trans (add_comm _ _)

private lemma fderiv_prod_zero {d q : ℕ}
    {Φ : (Fin d → ℝ) → Matrix (Fin q) (Fin q) ℝ} {v : ℝ → (Fin q → ℝ)} {y : Fin (d + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (Fin.tail y)) (hv : DifferentiableAt ℝ v (y 0)) :
    fderiv ℝ (fun x : Fin (d + 1) → ℝ => Φ (Fin.tail x) *ᵥ v (x 0)) y
      (Pi.single 0 1 : Fin (d + 1) → ℝ) = Φ (Fin.tail y) *ᵥ deriv v (y 0) := by
  rw [fderiv_prod_coord hΦ hv,
    show Fin.tail (Pi.single 0 1 : Fin (d + 1) → ℝ) = 0 from funext fun α => by simp [Fin.tail],
    map_zero, Matrix.zero_mulVec, zero_add, Pi.single_eq_same, hv.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma fderiv_prod_succ {d q : ℕ}
    {Φ : (Fin d → ℝ) → Matrix (Fin q) (Fin q) ℝ} {v : ℝ → (Fin q → ℝ)} {y : Fin (d + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (Fin.tail y)) (hv : DifferentiableAt ℝ v (y 0)) (α : Fin d) :
    fderiv ℝ (fun x : Fin (d + 1) → ℝ => Φ (Fin.tail x) *ᵥ v (x 0)) y
      (Pi.single α.succ 1 : Fin (d + 1) → ℝ) =
      (fderiv ℝ Φ (Fin.tail y) (Pi.single α 1 : Fin d → ℝ)) *ᵥ v (y 0) := by
  rw [fderiv_prod_coord hΦ hv,
    show Fin.tail (Pi.single α.succ 1 : Fin (d + 1) → ℝ) = (Pi.single α 1 : Fin d → ℝ) from
      funext fun β => by
        by_cases hβα : β = α
        · subst hβα; simp [Fin.tail]
        · simp [Fin.tail, Pi.single_eq_of_ne hβα,
            Pi.single_eq_of_ne (fun h => hβα (Fin.succ_inj.mp h))],
    Pi.single_eq_of_ne (Fin.succ_ne_zero α).symm, map_zero, Matrix.mulVec_zero, add_zero]

private lemma osculatingFamily_prod_eq {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) {v : ℝ → (Fin q → ℝ)} {z : ℝ} (hv : ContDiffAt ℝ 2 v z)
    (k : OscIndex (d + 1)) :
    osculatingFamily (fun y : Fin (d + 1) → ℝ =>
      (R (g * orderedFinProd fun α : Fin d => γ α (y α.succ)) : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        v (y 0))
      (Fin.cons z (0 : Fin d → ℝ)) k =
      (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        prodOsculatingVectors X (v z) (deriv v z) (deriv (deriv v) z) k := by
  have hΦ_cd := contDiff_orderedProdMat R hadd hX g
  set Φ := orderedProdMat R γ g
  let y₀ : Fin (d + 1) → ℝ := Fin.cons z (0 : Fin d → ℝ)
  change osculatingFamily (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y₀ k = _
  have hΦ0 : Φ 0 = (R g : Matrix (Fin q) (Fin q) ℝ) := by
    simp [Φ, orderedProdMat, h0, orderedFinProd_one]
  have hev_y : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ 2 v (y 0) :=
    (projZeroCLM d).continuous.continuousAt.eventually (hv.eventually (by simp))
  have hslice_succ (β' : Fin d) :
      (fun y : Fin (d + 1) → ℝ =>
        fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y
          (Pi.single β'.succ 1 : Fin (d + 1) → ℝ)) =ᶠ[𝓝 y₀]
        fun y : Fin (d + 1) → ℝ =>
          (fderiv ℝ Φ (Fin.tail y) (Pi.single β' 1 : Fin d → ℝ)) *ᵥ v (y 0) := by
    filter_upwards [hev_y] with y hy
    exact fderiv_prod_succ (hΦ_cd.differentiable two_ne_zero _) (hy.differentiableAt two_ne_zero) β'
  rcases k with ⟨_ | α, hα⟩ | ⟨⟨⟨_ | α, hα⟩, ⟨_ | β, hβ⟩⟩, hαβ⟩
  · simp only [osculatingFamily_inl, prodOsculatingVectors]
    change fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y₀
      (Pi.single 0 1) = _
    rw [fderiv_prod_zero (hΦ_cd.differentiable two_ne_zero _) (hv.differentiableAt two_ne_zero)]
    simp [y₀, hΦ0]
  · simp only [osculatingFamily_inl, prodOsculatingVectors]
    let α' : Fin d := ⟨α, Nat.lt_of_succ_lt_succ hα⟩
    change fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y₀
      (Pi.single α'.succ 1) = _
    rw [fderiv_prod_succ (hΦ_cd.differentiable two_ne_zero _) (hv.differentiableAt two_ne_zero) α']
    have hfd1 := fderiv_rep_orderedProd_zero R h0 hadd hX g α'
    change fderiv ℝ Φ 0 (Pi.single α' 1 : Fin d → ℝ) = _ at hfd1
    simp only [α', y₀, Fin.cons_zero, Fin.tail_cons, hfd1, Matrix.mulVec_mulVec]
  · simp only [osculatingFamily_inr, prodOsculatingVectors]
    have heq : (fun y : Fin (d + 1) → ℝ =>
        fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y
          (Pi.single 0 1 : Fin (d + 1) → ℝ))
        =ᶠ[𝓝 y₀] fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ deriv v (y 0) := by
      filter_upwards [hev_y] with y hy
      exact fderiv_prod_zero (hΦ_cd.differentiable two_ne_zero _) (hy.differentiableAt two_ne_zero)
    change fderiv ℝ (fun y : Fin (d + 1) → ℝ =>
      fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y
        (Pi.single 0 1)) y₀ (Pi.single 0 1) = _
    rw [heq.fderiv_eq,
      fderiv_prod_zero (hΦ_cd.differentiable two_ne_zero _)
        (((hv.fderiv_right le_rfl).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _))]
    simp [y₀, hΦ0]
  · simp only [osculatingFamily_inr, prodOsculatingVectors]
    let β' : Fin d := ⟨β, Nat.lt_of_succ_lt_succ hβ⟩
    change fderiv ℝ (fun y : Fin (d + 1) → ℝ =>
      fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y
        (Pi.single β'.succ 1)) y₀ (Pi.single 0 1) = _
    rw [(hslice_succ β').fderiv_eq,
      fderiv_prod_zero (Φ := fun u : Fin d → ℝ => fderiv ℝ Φ u (Pi.single β' 1)) (y := y₀)
        (differentiableAt_fderiv_apply hΦ_cd (Pi.single β' 1))
        (hv.differentiableAt two_ne_zero)]
    have hfd1 := fderiv_rep_orderedProd_zero R h0 hadd hX g β'
    change fderiv ℝ Φ 0 (Pi.single β' 1 : Fin d → ℝ) = _ at hfd1
    simp only [β', y₀, Fin.cons_zero, Fin.tail_cons, hfd1, Matrix.mulVec_mulVec]
  · exact absurd hαβ (Nat.not_succ_le_zero _)
  · simp only [osculatingFamily_inr, prodOsculatingVectors]
    let α' : Fin d := ⟨α, Nat.lt_of_succ_lt_succ hα⟩
    let β' : Fin d := ⟨β, Nat.lt_of_succ_lt_succ hβ⟩
    change fderiv ℝ (fun y : Fin (d + 1) → ℝ =>
      fderiv ℝ (fun y : Fin (d + 1) → ℝ => Φ (Fin.tail y) *ᵥ v (y 0)) y
        (Pi.single β'.succ 1)) y₀ (Pi.single α'.succ 1) = _
    rw [(hslice_succ β').fderiv_eq,
      fderiv_prod_succ (Φ := fun u : Fin d → ℝ => fderiv ℝ Φ u (Pi.single β' 1)) (y := y₀)
        (differentiableAt_fderiv_apply hΦ_cd (Pi.single β' 1))
        (hv.differentiableAt two_ne_zero) α']
    have hfd2 := second_fderiv_rep_orderedProd_zero R h0 hadd hX g (α := α') (β := β')
      (Nat.le_of_succ_le_succ (n := α) (m := β) hαβ)
    change fderiv ℝ (fun u : Fin d → ℝ => fderiv ℝ Φ u (Pi.single β' 1 : Fin d → ℝ)) 0
      (Pi.single α' 1 : Fin d → ℝ) = _ at hfd2
    simp only [α', β', y₀, Fin.cons_zero, Fin.tail_cons, hfd2, Matrix.mulVec_mulVec]

/-- Osculating freeness of
`F(g * orderedFinProd (fun α => γ α (t α)), θ) = R(g * orderedFinProd ...) *ᵥ v(θ)` at `(0, z)`
holds if and only if `v` is `C^2` at `z` and the vectors `v'(z)`, `v''(z)`, `X_α *ᵥ v(z)`,
`X_α *ᵥ v'(z)`, and `(X_α * X_β) *ᵥ v(z)` (`α ≤ β`) are linearly independent. -/
theorem prop_partials_prod {G : Type*} [Group G] {d q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hX : ∀ α, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    (g : G) (v : ℝ → (Fin q → ℝ)) (z : ℝ) :
    IsFreeAtEuclidean
      (fun y : Fin (d + 1) → ℝ =>
        (R (g * orderedFinProd fun α : Fin d => γ α (y α.succ)) : Matrix (Fin q) (Fin q) ℝ) *ᵥ
          v (y 0))
      (Fin.cons z (0 : Fin d → ℝ)) ↔
      ContDiffAt ℝ 2 v z ∧
        LinearIndependent ℝ (prodOsculatingVectors X (v z) (deriv v z) (deriv (deriv v) z)) := by
  let L : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ ·),
        invFun := ((((R g)⁻¹ : GL (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ) *ᵥ ·),
        map_add' := Matrix.mulVec_add _, map_smul' := fun r w => Matrix.mulVec_smul _ r w,
        left_inv := fun w => by simp [Matrix.mulVec_mulVec],
        right_inv := fun w => by simp [Matrix.mulVec_mulVec] }
  let F : (Fin (d + 1) → ℝ) → (Fin q → ℝ) := fun y =>
    (R (g * orderedFinProd fun α : Fin d => γ α (y α.succ)) : Matrix (Fin q) (Fin q) ℝ) *ᵥ v (y 0)
  have hfam (hv2 : ContDiffAt ℝ 2 v z) : osculatingFamily F (Fin.cons z (0 : Fin d → ℝ)) =
      L ∘ prodOsculatingVectors X (v z) (deriv v z) (deriv (deriv v) z) :=
    funext fun k => osculatingFamily_prod_eq R h0 hadd hX g hv2 k
  have hiff := LinearMap.linearIndependent_iff
    (v := prodOsculatingVectors X (v z) (deriv v z) (deriv (deriv v) z))
    L.toLinearMap (LinearEquiv.ker L.toLinearEquiv)
  constructor
  · rintro ⟨hF2, hFli⟩
    let cCurve : ℝ → (Fin (d + 1) → ℝ) := fun θ => Fin.cons θ (0 : Fin d → ℝ)
    have hv_eq : v = fun θ : ℝ => L.symm (F (cCurve θ)) := funext fun θ => by
      have hFθ : F (cCurve θ) = (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ v θ := by
        simp [F, cCurve, h0, orderedFinProd_one]
      rw [hFθ]; exact (L.symm_apply_apply (v θ)).symm
    have hv2 : ContDiffAt ℝ 2 v z := by
      rw [hv_eq]
      have hc_eq : cCurve = fun θ : ℝ => θ • (Pi.single 0 1 : Fin (d + 1) → ℝ) :=
        funext fun θ => by
          rw [smul_single_one]
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [cCurve]
          · simp [cCurve]
      have hc_cd : ContDiff ℝ 2 cCurve := by
        rw [hc_eq]; exact contDiff_id.smul contDiff_const
      change ContDiffAt ℝ 2 (L.symm ∘ (F ∘ cCurve)) z
      exact (L.symm.contDiff.contDiffAt (x := F (cCurve z))).comp z
        (hF2.comp z (hc_cd.contDiffAt (x := z)))
    refine ⟨hv2, ?_⟩; rw [hfam hv2] at hFli; exact hiff.mp hFli
  · rintro ⟨hv2, hli⟩
    have hF2 : ContDiffAt ℝ 2 F (Fin.cons z (0 : Fin d → ℝ)) := by
      change ContDiffAt ℝ 2 (fun y : Fin (d + 1) → ℝ =>
        mulVecBilin q (orderedProdMat R γ g (tailCLM d y)) (v (projZeroCLM d y)))
        (Fin.cons z (0 : Fin d → ℝ))
      exact ((mulVecBilin q).isBoundedBilinearMap.contDiff.contDiffAt
        (x := (orderedProdMat R γ g 0, v z))).comp (Fin.cons z (0 : Fin d → ℝ))
        (((contDiff_orderedProdMat R hadd hX g).comp (tailCLM d).contDiff).contDiffAt.prodMk
          (hv2.comp (Fin.cons z (0 : Fin d → ℝ)) (projZeroCLM d).contDiff.contDiffAt))
    refine ⟨hF2, ?_⟩; rw [hfam hv2]; exact hiff.mpr hli

private def embedOscIndex {d : ℕ} : OscIndex d → OscIndex (d + 1)
  | Sum.inl α => Sum.inl α.succ
  | Sum.inr p => Sum.inr ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_le_succ_iff.mpr p.2⟩

private lemma embedOscIndex_injective {d : ℕ} : Function.Injective (@embedOscIndex d) := by
  rintro (α | ⟨⟨a₁, b₁⟩, h₁⟩) (β | ⟨⟨a₂, b₂⟩, h₂⟩) h <;>
    simp only [embedOscIndex, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq,
      Fin.succ_inj, reduceCtorEq] at h
  · rw [h]
  · rcases h with ⟨rfl, rfl⟩; rfl

/-- If the product osculating vectors of `(R, v)` are linearly independent, then the representation
osculating matrices `X α` and `X α * X β` (`α ≤ β`) are linearly independent. -/
theorem cor_partials {d q : ℕ} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    {v0 v1 v2 : Fin q → ℝ}
    (hprod : LinearIndependent ℝ (prodOsculatingVectors X v0 v1 v2)) :
    LinearIndependent ℝ (repOsculatingMatrices X) := by
  have hvec : LinearIndependent ℝ (fun k : OscIndex d => repOsculatingMatrices X k *ᵥ v0) := by
    rw [show (fun k : OscIndex d => repOsculatingMatrices X k *ᵥ v0) =
        prodOsculatingVectors X v0 v1 v2 ∘ embedOscIndex from
      funext fun k => by rcases k with α | p <;> rfl]
    exact hprod.comp embedOscIndex embedOscIndex_injective
  rw [Fintype.linearIndependent_iff] at hvec ⊢; intro c hc; apply hvec c
  calc ∑ k : OscIndex d, c k • (repOsculatingMatrices X k *ᵥ v0)
      = (∑ k : OscIndex d, c k • repOsculatingMatrices X k) *ᵥ v0 := by
          rw [Matrix.sum_mulVec]
          exact Finset.sum_congr rfl fun k _ => (Matrix.smul_mulVec _ _ _).symm
    _ = 0 := by rw [hc, Matrix.zero_mulVec]

private noncomputable def rightMulVecCLM (q : ℕ) (u : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ →L[ℝ] (Fin q → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (· *ᵥ u), map_add' := fun M N => Matrix.add_mulVec M N u,
      map_smul' := fun r M => Matrix.smul_mulVec r M u }

/-- Any linear projection `p : ℝ^q →L[ℝ] W` invariant under `R(γ_α(t))` annihilates the image
of every infinitesimal generator `X_α`. -/
theorem invariantProj_annihilates {G : Type*} [Group G] {q : ℕ}
    (R : G →* GL (Fin q) ℝ) {γ : ℝ → G} {X : Matrix (Fin q) (Fin q) ℝ}
    (hX : HasDerivAt (fun t => (R (γ t) : Matrix (Fin q) (Fin q) ℝ)) X 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : (Fin q → ℝ) →L[ℝ] W)
    (hinv : ∀ t : ℝ, ∀ u : Fin q → ℝ, p ((R (γ t) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) = p u)
    (u : Fin q → ℝ) : p (X *ᵥ u) = 0 := by
  have hp1 := (p.hasFDerivAt (x := (R (γ 0) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u)).comp_hasDerivAt 0
    ((rightMulVecCLM q u).hasFDerivAt.comp_hasDerivAt 0 hX)
  have hp2 : HasDerivAt (fun t : ℝ => p ((R (γ t) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u)) 0 0 := by
    rw [show (fun t : ℝ => p ((R (γ t) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u)) = fun _ => p u from
      funext fun t => hinv t u]; exact hasDerivAt_const 0 (p u)
  exact hp1.unique hp2

/-- Subspace `V^G = {u ∈ ℝ^q | ∀ g : G, R(g) u = u}` of vectors fixed by a representation. -/
def fixedSubmodule {G : Type*} [Group G] {q : ℕ} (R : G →* GL (Fin q) ℝ) :
    Submodule ℝ (Fin q → ℝ) where
  carrier := {u | ∀ g : G, (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u = u}
  zero_mem' _ := Matrix.mulVec_zero _
  add_mem' hu hv g := by rw [Matrix.mulVec_add, hu g, hv g]
  smul_mem' c u hu g := by rw [Matrix.mulVec_smul, hu g]

private lemma finrank_le_two_of_invariantProj {d q : ℕ} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    {v0 v1 v2 : Fin q → ℝ}
    (hq : q = criticalDim (d + 1))
    (hprod : LinearIndependent ℝ (prodOsculatingVectors X v0 v1 v2))
    (V_inv : Submodule ℝ (Fin q → ℝ))
    (p : (Fin q → ℝ) →ₗ[ℝ] V_inv)
    (hp_proj : ∀ (w : Fin q → ℝ) (hw : w ∈ V_inv), p w = ⟨w, hw⟩)
    (hp_inv : ∀ α : Fin d, ∀ u : Fin q → ℝ, p (X α *ᵥ u) = 0) :
    Module.finrank ℝ V_inv ≤ 2 := by
  have hspan_top : Submodule.span ℝ (Set.range (prodOsculatingVectors X v0 v1 v2)) = ⊤ :=
    hprod.span_eq_top_of_card_eq_finrank (by rw [card_oscIndex, Module.finrank_fin_fun, hq])
  have hp_img : ∀ k : OscIndex (d + 1), p (prodOsculatingVectors X v0 v1 v2 k) ∈
      Submodule.span ℝ (({p v1, p v2} : Finset V_inv) : Set V_inv) := by
    rintro (⟨_ | α, hα⟩ | ⟨⟨⟨_ | α, hα⟩, ⟨_ | β, hβ⟩⟩, hαβ⟩)
    · exact Submodule.subset_span (by simp [prodOsculatingVectors])
    · simp only [prodOsculatingVectors, hp_inv]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (by simp [prodOsculatingVectors])
    · simp only [prodOsculatingVectors, hp_inv]; exact Submodule.zero_mem _
    · exact absurd hαβ (Nat.not_succ_le_zero _)
    · simp only [prodOsculatingVectors, ← Matrix.mulVec_mulVec, hp_inv]; exact Submodule.zero_mem _
  have hspan_sub : (⊤ : Submodule ℝ V_inv) ≤
      Submodule.span ℝ (({p v1, p v2} : Finset V_inv) : Set V_inv) := by
    rintro ⟨w, hw⟩ -; rw [← hp_proj w hw]
    have hx : w ∈ Submodule.span ℝ (Set.range (prodOsculatingVectors X v0 v1 v2)) := by
      rw [hspan_top]; trivial
    refine Submodule.span_induction (p := fun u _ =>
        p u ∈ Submodule.span ℝ (({p v1, p v2} : Finset V_inv) : Set V_inv))
      (fun u hu => by obtain ⟨k, rfl⟩ := hu; exact hp_img k) (by simp)
      (fun _ _ _ _ ih1 ih2 => by rw [map_add]; exact Submodule.add_mem _ ih1 ih2)
      (fun c _ _ ih => by rw [map_smul]; exact Submodule.smul_mem _ c ih) hx
  calc Module.finrank ℝ V_inv
      = Module.finrank ℝ (⊤ : Submodule ℝ V_inv) := (finrank_top ℝ V_inv).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (({p v1, p v2} : Finset V_inv) : Set V_inv)) :=
        Submodule.finrank_mono hspan_sub
    _ ≤ (({p v1, p v2} : Finset V_inv) : Set V_inv).toFinset.card := finrank_span_le_card _
    _ ≤ ({p v1, p v2} : Finset V_inv).card :=
        Finset.card_le_card (fun x hx => by simpa using hx)
    _ ≤ 2 := Finset.card_insert_le _ _

/-- In critical dimension `q = criticalDim (d + 1)`, if a continuous representation `R` of a
compact group `G` admits an osculatingly free equivariant map `(g, z) ↦ R(g) *ᵥ v(z)`, then
the fixed-point subspace `V^G` has dimension at most `2`. -/
theorem cor_dim_two {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d q : ℕ} (R : G →* GL (Fin q) ℝ)
    (hR_cont : Continuous (fun g : G => (R g : Matrix (Fin q) (Fin q) ℝ)))
    {γ : Fin d → ℝ → G} {X : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (hX : ∀ α : Fin d, HasDerivAt (fun t => (R (γ α t) : Matrix (Fin q) (Fin q) ℝ)) (X α) 0)
    {v0 v1 v2 : Fin q → ℝ}
    (hq : q = criticalDim (d + 1))
    (hprod : LinearIndependent ℝ (prodOsculatingVectors X v0 v1 v2)) :
    Module.finrank ℝ (fixedSubmodule R) ≤ 2 := by
  let μ : MeasureTheory.Measure G :=
    MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top]
        exact MeasureTheory.Measure.haarMeasure_self⟩
  have : μ.IsMulRightInvariant :=
    MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  have hint (u : Fin q → ℝ) :
      MeasureTheory.Integrable (fun g : G => (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) μ :=
    ((rightMulVecCLM q u).continuous.comp hR_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let p₀ : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun u => ∫ g : G, (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u ∂μ
      map_add' := fun u v => by
        simp_rw [Matrix.mulVec_add]
        exact MeasureTheory.integral_add (hint u) (hint v)
      map_smul' := fun c u => by
        simp_rw [Matrix.mulVec_smul]
        exact MeasureTheory.integral_smul c _ }
  have hp₀_mem : ∀ u : Fin q → ℝ, p₀ u ∈ fixedSubmodule R := by
    intro u h
    have hcomm := (mulVecBilin q (R h : Matrix (Fin q) (Fin q) ℝ)).integral_comp_comm (hint u)
    have hmul : (fun g : G =>
        (mulVecBilin q (R h : Matrix (Fin q) (Fin q) ℝ))
          ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u)) =
        fun g : G => (R (h * g) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u :=
      funext fun g => by
        change (R h : Matrix (Fin q) (Fin q) ℝ) *ᵥ ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) = _
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]
    change (mulVecBilin q (R h : Matrix (Fin q) (Fin q) ℝ))
      (∫ g : G, (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u ∂μ) = _
    rw [← hcomm, hmul]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun g : G => (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) h
  have hp₀_fix : ∀ (w : Fin q → ℝ), w ∈ fixedSubmodule R → p₀ w = w := by
    intro w hw
    have hfun : (fun g : G => (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ w) = fun _ => w :=
      funext fun g => hw g
    change ∫ g : G, (R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ w ∂μ = w
    rw [hfun, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hp₀_inv : ∀ (g : G) (u : Fin q → ℝ),
      p₀ ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) = p₀ u := by
    intro g u
    have hfun : (fun h : G =>
        (R h : Matrix (Fin q) (Fin q) ℝ) *ᵥ ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u)) =
        fun h : G => (R (h * g) : Matrix (Fin q) (Fin q) ℝ) *ᵥ u :=
      funext fun h => by rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]
    change ∫ h : G,
        (R h : Matrix (Fin q) (Fin q) ℝ) *ᵥ ((R g : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) ∂μ = _
    rw [hfun]
    exact MeasureTheory.integral_mul_right_eq_self
      (fun h : G => (R h : Matrix (Fin q) (Fin q) ℝ) *ᵥ u) g
  let p : (Fin q → ℝ) →ₗ[ℝ] fixedSubmodule R := p₀.codRestrict (fixedSubmodule R) hp₀_mem
  have hp_inv : ∀ α : Fin d, ∀ u : Fin q → ℝ, p (X α *ᵥ u) = 0 := fun α u =>
    invariantProj_annihilates R (hX α) p.toContinuousLinearMap
      (fun t w => Subtype.ext (hp₀_inv (γ α t) w)) u
  exact finrank_le_two_of_invariantProj hq hprod (fixedSubmodule R) p
    (fun w hw => Subtype.ext (hp₀_fix w hw)) hp_inv

end FreenessCriteria

section TorusAndSO3Examples

/-- Infinitesimal generator matrix `X_α = w^(1)_α J ⊕ ... ⊕ w^(r)_α J ⊕ 0_s` of size
`(2 * r + s) × (2 * r + s)` for a torus representation with weight vectors `w`. -/
def torusGenX {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ)) (α : Fin d) :
    Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ :=
  Matrix.of fun a b =>
    if ha : a.1 < 2 * r then
      if a.1 / 2 = b.1 / 2 then
        if a.1 % 2 = 0 ∧ b.1 % 2 = 1 then -w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ α
        else if a.1 % 2 = 1 ∧ b.1 % 2 = 0 then w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ α
        else 0
      else 0
    else 0

private def blockPartner {r s : ℕ} (a : Fin (2 * r + s)) (ha : a.1 < 2 * r) : Fin (2 * r + s) :=
  ⟨if a.1 % 2 = 0 then a.1 + 1 else a.1 - 1, by split_ifs <;> omega⟩

private lemma torusGenX_apply_eq {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ)) (α : Fin d)
    (a k : Fin (2 * r + s)) (ha : a.1 < 2 * r) :
    torusGenX s w α a k =
      if k = blockPartner a ha then
        if a.1 % 2 = 0 then -w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ α
        else w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ α
      else 0 := by
  simp only [torusGenX, Matrix.of_apply, ha, ↓reduceDIte]
  by_cases hk : k = blockPartner a ha
  · subst hk; dsimp [blockPartner]
    by_cases h0 : a.1 % 2 = 0
    · simp only [h0, ↓reduceIte]
      have hdiv : a.1 / 2 = (a.1 + 1) / 2 := by omega
      have hmod : (a.1 + 1) % 2 = 1 := by omega
      simp only [hdiv, hmod, and_self, ↓reduceIte]
    · have h1 : a.1 % 2 = 1 := by omega
      simp only [h1, one_ne_zero, ↓reduceIte]
      have hdiv : a.1 / 2 = (a.1 - 1) / 2 := by omega
      have hmod : (a.1 - 1) % 2 = 0 := by omega
      simp only [hdiv, hmod, zero_ne_one, and_self, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
    have hk_val : k.1 ≠ (blockPartner a ha).1 := fun h => hk (Fin.ext h)
    dsimp [blockPartner] at hk_val
    by_cases hdiv : a.1 / 2 = k.1 / 2
    · simp only [hdiv, ↓reduceIte]
      by_cases h0 : a.1 % 2 = 0
      · simp only [h0, ↓reduceIte] at hk_val ⊢
        have hk0 : k.1 % 2 = 0 := by omega
        simp only [hk0, zero_ne_one, and_false, false_and, ↓reduceIte]
      · have h1 : a.1 % 2 = 1 := by omega
        simp only [h1, one_ne_zero, ↓reduceIte] at hk_val ⊢
        have hk1 : k.1 % 2 = 1 := by omega
        simp only [hk1, one_ne_zero, and_false, false_and, ↓reduceIte]
    · simp only [hdiv, ↓reduceIte]

/-- Product of two torus generator matrices: `X_α * X_β` is block-diagonal with `2 × 2` scalar
blocks `-w^(i)_α w^(i)_β I_2` and zero `s × s` block. -/
theorem torusGenX_mul {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ)) (α β : Fin d) :
    torusGenX s w α * torusGenX s w β =
      Matrix.of fun a b =>
        if ha : a.1 < 2 * r then
          if (a : Fin (2 * r + s)) = b then
            -(w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ α * w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ β)
          else 0
        else 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases ha : a.1 < 2 * r
  · simp only [ha, ↓reduceDIte]
    rw [Finset.sum_eq_single (blockPartner a ha)]
    · have hp_lt : (blockPartner a ha).1 < 2 * r := by dsimp [blockPartner]; split_ifs <;> omega
      have hp_partner : blockPartner (blockPartner a ha) hp_lt = a := by
        ext; dsimp [blockPartner]; split_ifs <;> omega
      have hp_idx : (⟨(blockPartner a ha).1 / 2, Nat.div_lt_of_lt_mul hp_lt⟩ : Fin r) =
          ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩ :=
        Fin.ext (by dsimp [blockPartner]; split_ifs <;> omega)
      rw [torusGenX_apply_eq s w α a (blockPartner a ha) ha,
        torusGenX_apply_eq s w β (blockPartner a ha) b hp_lt]
      simp only [↓reduceIte, hp_partner, hp_idx]
      by_cases hab : (a : Fin (2 * r + s)) = b
      · subst hab; simp only [↓reduceIte]; dsimp [blockPartner]
        split_ifs <;> first | exfalso; omega | simp [neg_mul, mul_neg]
      · simp [hab, Ne.symm hab]
    · intro k _ hk_ne; rw [torusGenX_apply_eq s w α a k ha]; simp [hk_ne]
    · intro hk_not_mem; exact (hk_not_mem (Finset.mem_univ _)).elim
  · simp only [ha, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ => by simp [torusGenX, ha]

/-- Evaluation map sending a symmetric quadratic coefficient table `Q : SymPair d → ℝ` to the
`r`-tuple `(Q(w^(1)), ..., Q(w^(r))) ∈ ℝ^r`. -/
def quadFormEval {d r : ℕ} (w : Fin r → (Fin d → ℝ)) : (SymPair d → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun Q i := ∑ p : SymPair d, Q p * (w i p.1.1 * w i p.1.2)
  map_add' _ _ := funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by simp [Finset.mul_sum, mul_assoc]

/-- Linear independence of `repOsculatingMatrices (torusGenX s w)` implies injectivity of the
quadratic form evaluation map `Q ↦ (Q(w^(1)), ..., Q(w^(r)))`. -/
theorem ex_quadratic_eval_injective {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ))
    (hli : LinearIndependent ℝ (repOsculatingMatrices (torusGenX s w))) :
    Function.Injective (quadFormEval w) := by
  rw [injective_iff_map_eq_zero]; intro Q hQ
  have hli2 := Fintype.linearIndependent_iff.mp (hli.comp Sum.inr Sum.inr_injective)
  funext i; apply hli2 Q _ i; ext a b
  change (∑ p : SymPair d, Q p • repOsculatingMatrices (torusGenX s w) (Sum.inr p)) a b =
    (0 : Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ) a b
  simp only [repOsculatingMatrices_inr, torusGenX_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.zero_apply]
  by_cases ha : a.1 < 2 * r
  · simp only [ha, ↓reduceDIte]
    by_cases hab : (a : Fin (2 * r + s)) = b
    · subst hab; simp only [↓reduceIte, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      exact congrFun hQ ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩
    · simp [hab]
  · simp [ha]

/-- Rank bound `Nat.choose (d + 1) 2 ≤ r` and `r ≤ (2 * r + s) / 2` for osculatingly free torus
representations. -/
theorem ex_quadratic_rank_bound {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ))
    (hli : LinearIndependent ℝ (repOsculatingMatrices (torusGenX s w))) :
    Nat.choose (d + 1) 2 ≤ r ∧ r ≤ (2 * r + s) / 2 := by
  refine ⟨?_, by omega⟩
  have hfr := LinearMap.finrank_le_finrank_of_injective (ex_quadratic_eval_injective s w hli)
  rwa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, card_symPair] at hfr

/-- In critical target dimension `2 * r + s = criticalDim (d + 1)`, osculating freeness of a
torus representation forces `d ≤ 4`. -/
theorem ex_quadratic_dim_le_four {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ))
    (hq : 2 * r + s = criticalDim (d + 1))
    (hli : LinearIndependent ℝ (repOsculatingMatrices (torusGenX s w))) :
    d ≤ 4 := by
  have hr := (ex_quadratic_rank_bound s w hli).1
  have hch1 : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd
  have hch2 : 2 * Nat.choose (d + 2) 2 = (d + 2) * (d + 1) := by
    rw [Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 2)).two_dvd
  have hcrit : 2 * criticalDim (d + 1) = (d + 1) * (d + 4) := by
    have hc : criticalDim (d + 1) = (d + 1) + Nat.choose (d + 2) 2 := rfl
    nlinarith
  have hle : 2 * d ≤ d + 4 := Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.succ_pos d)
  omega

private lemma sum_symPair {d : ℕ} (g : SymPair d → ℝ) :
    (∑ p : SymPair d, g p) =
      ∑ α : Fin d, ∑ β : Fin d, if h : α ≤ β then g ⟨(α, β), h⟩ else 0 := by
  let f : Fin d × Fin d → ℝ := fun x => if h : x.1 ≤ x.2 then g ⟨x, h⟩ else 0
  have h1 : (∑ p : SymPair d, g p) =
      ∑ a ∈ Finset.univ.filter (fun x : Fin d × Fin d => x.1 ≤ x.2), f a := by
    rw [Finset.sum_subtype (p := fun x : Fin d × Fin d => x.1 ≤ x.2) _ (fun _ => by simp)]
    exact Finset.sum_congr rfl fun p _ => (dite_eq_left_iff.mpr fun h => absurd p.2 h).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases h : α ≤ β <;> simp [f, h]

/-- No nonzero linear functional on `ℝ^d` vanishes on all weight vectors `w i`. -/
theorem ex_quadratic_no_annihilating_functional {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ))
    (hli : LinearIndependent ℝ (repOsculatingMatrices (torusGenX s w)))
    (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ i : Fin r, φ (w i) = 0) :
    φ = 0 := by
  let c : Fin d → ℝ := fun α => φ (Pi.single α (1 : ℝ))
  let Q : SymPair d → ℝ := fun p =>
    if p.1.1 = p.1.2 then c p.1.1 * c p.1.2 else 2 * (c p.1.1 * c p.1.2)
  have hQ_eval : quadFormEval w Q = 0 := by
    funext i; simp only [quadFormEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hφi : ∑ α : Fin d, c α * w i α = 0 := by
      have h0 := hφ i; conv_lhs at h0 => rw [pi_eq_sum_univ' (w i)]
      simp only [map_sum, map_smul, smul_eq_mul] at h0; simpa [c, mul_comm] using h0
    let f : Fin d → Fin d → ℝ := fun α β => (c α * c β) * (w i α * w i β)
    have hsub : ∑ p : SymPair d, Q p * (w i p.1.1 * w i p.1.2) =
        ∑ α : Fin d, ∑ β : Fin d, if α ≤ β then (if α = β then f α β else 2 * f α β) else 0 := by
      rw [sum_symPair]; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      by_cases hαβ : α ≤ β <;> simp [hαβ, Q, f, mul_assoc]
    have hdbl : 2 * ∑ p : SymPair d, Q p * (w i p.1.1 * w i p.1.2) =
        2 * ∑ α : Fin d, ∑ β : Fin d, f α β := by
      rw [hsub, two_mul]; conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · simp [le_of_lt hlt, ne_of_lt hlt, not_le_of_gt hlt, two_mul]
      · simp [two_mul]
      · have hsym : f β α = f α β := by dsimp [f]; ring
        simp [not_le_of_gt hgt, le_of_lt hgt, ne_of_lt hgt, hsym, two_mul]
    have hprod : ∑ α : Fin d, ∑ β : Fin d, f α β = 0 := by
      have hmul : ∑ α : Fin d, ∑ β : Fin d, f α β =
          (∑ α : Fin d, c α * w i α) * (∑ β : Fin d, c β * w i β) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by dsimp [f]; ring
      rw [hmul, hφi, mul_zero]
    linarith [hdbl, hprod]
  have hQ0 : Q = 0 := ex_quadratic_eval_injective s w hli (hQ_eval.trans (map_zero _).symm)
  refine LinearMap.ext fun x => ?_
  rw [pi_eq_sum_univ' x, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  have hQα := congrFun hQ0 ⟨(α, α), le_rfl⟩
  simp only [Q, ↓reduceIte, Pi.zero_apply, mul_self_eq_zero] at hQα
  rw [map_smul, smul_eq_mul]; change x α * c α = 0; rw [hQα, mul_zero]

/-- The weight vectors `w : Fin r → (Fin d → ℝ)` of an osculatingly free torus representation
span `ℝ^d`. -/
theorem ex_quadratic_weights_span {d r : ℕ} (s : ℕ) (w : Fin r → (Fin d → ℝ))
    (hli : LinearIndependent ℝ (repOsculatingMatrices (torusGenX s w))) :
    Submodule.span ℝ (Set.range w) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
    Submodule.exists_le_ker_of_lt_top (Submodule.span ℝ (Set.range w)) (lt_top_iff_ne_top.mpr hne)
  exact hφ_ne (ex_quadratic_no_annihilating_functional s w hli φ fun i =>
    LinearMap.mem_ker.mp (hφ_ker (Submodule.subset_span ⟨i, rfl⟩)))

/-- Block-diagonal matrix representing `φ_{w^(1)} ⊕ ... ⊕ φ_{w^(r)} ⊕ 1_s` on `ℝ^(2*r+s)`. -/
noncomputable def torusSumMat {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ)
    (x : Multiplicative (Fin d → AddCircle (2 * Real.pi))) :
    Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ :=
  Matrix.of fun a b =>
    if ha : a.1 < 2 * r then
      if a.1 / 2 = b.1 / 2 then
        (torusRealRep (w ⟨a.1 / 2, Nat.div_lt_of_lt_mul ha⟩) x : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨a.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.1 % 2, Nat.mod_lt _ (by decide)⟩
      else 0
    else if a = b then
      (torusTrivialRep (d := d) x : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    else 0

/-- Identity law `torusSumMat s w 1 = 1`. -/
lemma torusSumMat_one {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ) :
    torusSumMat s w 1 = 1 := by
  ext a b
  simp only [torusSumMat, Matrix.of_apply, map_one, Units.val_one, Matrix.one_apply]
  by_cases ha : a.1 < 2 * r
  · simp only [ha, ↓reduceDIte]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · simp only [hdiv, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
            ⟨b.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
          intro h; apply hab; ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [hab, hne]
    · have hab : a ≠ b := fun h => hdiv (by subst h; rfl)
      simp [hdiv, hab]
  · simp [ha]

/-- Multiplicativity `torusSumMat s w (x * y) = torusSumMat s w x * torusSumMat s w y`. -/
lemma torusSumMat_mul {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ)
    (x y : Multiplicative (Fin d → AddCircle (2 * Real.pi))) :
    torusSumMat s w (x * y) = torusSumMat s w x * torusSumMat s w y := by
  ext a b
  rw [Matrix.mul_apply]
  conv_lhs => rw [torusSumMat, Matrix.of_apply]
  by_cases ha : a.1 < 2 * r
  · simp only [ha, ↓reduceDIte]
    let k₀ : Fin (2 * r + s) := ⟨2 * (a.1 / 2), by omega⟩
    let k₁ : Fin (2 * r + s) := ⟨2 * (a.1 / 2) + 1, by omega⟩
    have hkne : k₀ ≠ k₁ := fun h => by
      have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
    have hsub : (∑ k : Fin (2 * r + s), torusSumMat s w x a k * torusSumMat s w y k b) =
        torusSumMat s w x a k₀ * torusSumMat s w y k₀ b +
          torusSumMat s w x a k₁ * torusSumMat s w y k₁ b := by
      rw [← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _), Finset.sum_pair hkne]
      intro k _ hk
      have hk0 : k.1 ≠ 2 * (a.1 / 2) := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hk1 : k.1 ≠ 2 * (a.1 / 2) + 1 := fun h =>
        hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      have hdiv_ne : a.1 / 2 ≠ k.1 / 2 := by omega
      simp [torusSumMat, ha, hdiv_ne]
    rw [hsub]
    have hk₀_lt : k₀.1 < 2 * r := by dsimp [k₀]; omega
    have hk₁_lt : k₁.1 < 2 * r := by dsimp [k₁]; omega
    have hk₀_div : a.1 / 2 = k₀.1 / 2 := by dsimp [k₀]; omega
    have hk₁_div : a.1 / 2 = k₁.1 / 2 := by dsimp [k₁]; omega
    have hk₀_mod : (⟨k₀.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
      Fin.ext (by dsimp [k₀]; omega)
    have hk₁_mod : (⟨k₁.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
      Fin.ext (by dsimp [k₁]; omega)
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · have hk₀_b : k₀.1 / 2 = b.1 / 2 := hk₀_div.symm.trans hdiv
      have hk₁_b : k₁.1 / 2 = b.1 / 2 := hk₁_div.symm.trans hdiv
      simp only [↓reduceDIte, ↓reduceIte, torusSumMat, Matrix.of_apply, ha, hk₀_lt, hk₁_lt,
        hk₀_div, hk₀_b, hk₁_b, hk₀_mod, hk₁_mod, map_mul, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
    · have hk₀_b : k₀.1 / 2 ≠ b.1 / 2 := by omega
      have hk₁_b : k₁.1 / 2 ≠ b.1 / 2 := by omega
      simp only [↓reduceDIte, ↓reduceIte, torusSumMat, Matrix.of_apply, ha, hk₀_lt, hk₁_lt,
        hk₀_div, hk₀_b, hk₁_b, mul_zero, add_zero]
  · simp only [ha, ↓reduceDIte]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp only [↓reduceDIte, ↓reduceIte, torusSumMat, Matrix.of_apply, ha]
        simp [Matrix.mul_apply]
      · simp [hab, torusSumMat, ha]
    · intro k _ hka; simp [torusSumMat, ha, hka.symm]
    · intro ha_mem; exact (ha_mem (Finset.mem_univ _)).elim

/-- Direct-sum torus representation `φ_{w^(1)} ⊕ ... ⊕ φ_{w^(r)} ⊕ 1_s` of `(ℝ/2πℤ)^d` on
`ℝ^(2*r+s)` built from `torusRealRep` and `torusTrivialRep`. -/
noncomputable def torusSumRep {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ) :
    Multiplicative (Fin d → AddCircle (2 * Real.pi)) →* GL (Fin (2 * r + s)) ℝ where
  toFun x :=
    { val := torusSumMat s w x
      inv := torusSumMat s w x⁻¹
      val_inv := by rw [← torusSumMat_mul, mul_inv_cancel, torusSumMat_one]
      inv_val := by rw [← torusSumMat_mul, inv_mul_cancel, torusSumMat_one] }
  map_one' := Units.ext (torusSumMat_one s w)
  map_mul' x y := Units.ext (torusSumMat_mul s w x y)

private lemma hasDerivAt_cos_mul_zero (c : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (c * t)) 0 0 := by
  convert (Real.hasDerivAt_cos (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c) using 1
  · rfl
  · norm_num

private lemma hasDerivAt_sin_mul_zero (c : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by
  convert (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c) using 1
  · rfl
  · norm_num

/-- Along the `α`-th coordinate circle, the derivative of `torusSumRep s w` at `0` equals
`torusGenX s (fun i j => (w i j : ℝ)) α`. -/
theorem hasDerivAt_torusSumRep_coord {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ) (α : Fin d) :
    HasDerivAt
      (fun t : ℝ =>
        (torusSumRep s w (Multiplicative.ofAdd (Pi.single α (t : AddCircle (2 * Real.pi)))) :
          Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ))
      (torusGenX s (fun i j => (w i j : ℝ)) α) 0 := by
  have hsingle (t : ℝ) :
      (Pi.single α (t : AddCircle (2 * Real.pi)) : Fin d → AddCircle (2 * Real.pi)) =
        fun j : Fin d => ((Pi.single (M := fun _ => ℝ) α t j : ℝ) : AddCircle (2 * Real.pi)) := by
    funext j; by_cases hj : j = α <;> simp [hj]
  have hblock (i : Fin r) (t : ℝ) :
      (torusRealRep (w i)
          (Multiplicative.ofAdd (Pi.single α (t : AddCircle (2 * Real.pi)))) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos ((w i α : ℝ) * t), -Real.sin ((w i α : ℝ) * t);
        Real.sin ((w i α : ℝ) * t), Real.cos ((w i α : ℝ) * t)] := by
    rw [hsingle t, coe_torusRealRep_mk]
    have hsum : (∑ j : Fin d, (w i j : ℝ) * Pi.single (M := fun _ => ℝ) α t j) =
        (w i α : ℝ) * t := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro hα; exact (hα (Finset.mem_univ _)).elim
    rw [hsum]
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  simp only [torusSumRep, MonoidHom.coe_mk, OneHom.coe_mk, torusSumMat, torusGenX, Matrix.of_apply]
  by_cases ha : a.1 < 2 * r
  · simp only [ha, ↓reduceDIte]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · simp only [hdiv, ↓reduceIte, hblock, Matrix.of_apply]
      by_cases ha0 : a.1 % 2 = 0
      · by_cases hb0 : b.1 % 2 = 0
        · simp only [ha0, hb0, zero_ne_one, and_false, ↓reduceIte, Matrix.cons_val']
          exact hasDerivAt_cos_mul_zero _
        · have hb1 : b.1 % 2 = 1 := by omega
          simp only [ha0, hb1, and_self, ↓reduceIte, Matrix.cons_val']
          exact (hasDerivAt_sin_mul_zero _).neg
      · have ha1 : a.1 % 2 = 1 := by omega
        by_cases hb0 : b.1 % 2 = 0
        · simp only [ha1, hb0, one_ne_zero, and_self, ↓reduceIte, Matrix.cons_val']
          exact hasDerivAt_sin_mul_zero _
        · have hb1 : b.1 % 2 = 1 := by omega
          simp only [ha1, hb1, one_ne_zero, and_false, ↓reduceIte, Matrix.cons_val']
          exact hasDerivAt_cos_mul_zero _
    · simp only [hdiv, ↓reduceIte]; exact hasDerivAt_const 0 0
  · simp only [ha, ↓reduceDIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; exact hasDerivAt_const 0 1
    · simp only [hab, ↓reduceIte]; exact hasDerivAt_const 0 0

/-- Osculating freeness of `torusSumRep s w` in ordered coordinate curves holds if and only if
the generator matrices `torusGenX s (fun i j => (w i j : ℝ)) α` and their upper-triangular
products are linearly independent. -/
theorem isFreeAtEuclidean_torusSumRep_iff {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ)
    (g : Multiplicative (Fin d → AddCircle (2 * Real.pi))) :
    IsFreeAtEuclidean
      (matToVecEquiv (2 * r + s) ∘ fun t : Fin d → ℝ =>
        (torusSumRep s w
          (g * orderedFinProd fun α : Fin d =>
            Multiplicative.ofAdd (Pi.single α (t α : AddCircle (2 * Real.pi)))) :
          Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ)) 0 ↔
      LinearIndependent ℝ (repOsculatingMatrices (torusGenX s (fun i j => (w i j : ℝ)))) :=
  prop_partials_rep (torusSumRep s w)
    (fun α => by simp)
    (fun α u v => by simp [← ofAdd_add, Pi.single_add])
    (hasDerivAt_torusSumRep_coord s w) g

/-- In critical target dimension `2 * r + s = criticalDim (d + 1)`, osculating freeness of
`torusSumRep s w` forces `d ≤ 4`. -/
theorem ex_quadratic_torusSumRep_dim_le_four {d r : ℕ} (s : ℕ) (w : Fin r → Fin d → ℤ)
    (hq : 2 * r + s = criticalDim (d + 1))
    (hfree : IsFreeAtEuclidean
      (matToVecEquiv (2 * r + s) ∘ fun t : Fin d → ℝ =>
        (torusSumRep s w
          (orderedFinProd fun α : Fin d =>
            Multiplicative.ofAdd (Pi.single α (t α : AddCircle (2 * Real.pi)))) :
          Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ)) 0) :
    d ≤ 4 := by
  have hfree1 : IsFreeAtEuclidean
      (matToVecEquiv (2 * r + s) ∘ fun t : Fin d → ℝ =>
        (torusSumRep s w
          (1 * orderedFinProd fun α : Fin d =>
            Multiplicative.ofAdd (Pi.single α (t α : AddCircle (2 * Real.pi)))) :
          Matrix (Fin (2 * r + s)) (Fin (2 * r + s)) ℝ)) 0 := by
    simpa [one_mul] using hfree
  exact ex_quadratic_dim_le_four s (fun i j => (w i j : ℝ)) hq
    ((isFreeAtEuclidean_torusSumRep_iff s w 1).mp hfree1)

/-- Counterexample showing that osculating freeness in critical target dimension does not imply
linear independence of the weight vectors in `ℝ^d`: for `d = 2`, `r = 3`, `s = 3`, and integer
weights `![1, 0]`, `![0, 1]`, `![1, 1]`, the osculating matrices are linearly independent while
the three weight vectors are linearly dependent in `ℝ^2`. -/
theorem ex_quadratic_weights_not_linearIndependent_counterexample :
    let w : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
    let wReal : Fin 3 → Fin 2 → ℝ := fun i j => (w i j : ℝ)
    2 * 3 + 3 = criticalDim (2 + 1) ∧
      LinearIndependent ℝ (repOsculatingMatrices (torusGenX 3 wReal)) ∧
      ¬ LinearIndependent ℝ wReal := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    let p00 : SymPair 2 := ⟨(0, 0), le_rfl⟩
    let p01 : SymPair 2 := ⟨(0, 1), Fin.zero_le 1⟩
    let p11 : SymPair 2 := ⟨(1, 1), le_rfl⟩
    have hentry (a b : Fin (2 * 3 + 3)) :
        c (Sum.inl 0) * torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ)) 0 a b +
          c (Sum.inl 1) * torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ)) 1 a b +
          c (Sum.inr p00) * (torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ)) 0 *
            torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
              Fin 3 → Fin 2 → ℤ) i j : ℝ)) 0) a b +
          c (Sum.inr p01) * (torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ)) 0 *
            torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
              Fin 3 → Fin 2 → ℤ) i j : ℝ)) 1) a b +
          c (Sum.inr p11) * (torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ)) 1 *
            torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
              Fin 3 → Fin 2 → ℤ) i j : ℝ)) 1) a b = 0 := by
      have h0 : (∑ k : OscIndex 2, c k • repOsculatingMatrices
          (torusGenX 3 (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] :
            Fin 3 → Fin 2 → ℤ) i j : ℝ))) k) a b = 0 := by
        simpa using congrFun (congrFun hc a) b
      rw [Matrix.sum_apply, Fintype.sum_sum_type, sum_symPair] at h0
      simp only [Fin.sum_univ_two, le_rfl, Fin.zero_le, ↓reduceDIte,
        show ¬((1 : Fin 2) ≤ 0) by decide,
        Matrix.smul_apply, smul_eq_mul, repOsculatingMatrices_inl, repOsculatingMatrices_inr] at h0
      linarith
    have h01 := hentry 0 1
    have h23 := hentry 2 3
    have h00 := hentry 0 0
    have h22 := hentry 2 2
    have h44 := hentry 4 4
    rw [torusGenX_mul, torusGenX_mul, torusGenX_mul] at h01 h23 h00 h22 h44
    simp only [torusGenX, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      at h01 h23 h00 h22 h44
    norm_num at h01 h23 h00 h22 h44
    intro k; rcases k with α | ⟨⟨α, β⟩, hαβ⟩
    · fin_cases α <;> dsimp <;> linarith
    · fin_cases α <;> fin_cases β <;> dsimp <;> first | exact absurd hαβ (by decide) | linarith
  · intro hli
    have hsum : ∑ i : Fin 3, (![1, 1, -1] : Fin 3 → ℝ) i •
        (fun i j => ((![![1, 0], ![0, 1], ![1, 1]] : Fin 3 → Fin 2 → ℤ) i j : ℝ)) i = 0 := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, 1, -1] hsum 0
    norm_num at h0

/-- The nine matrices `dρ_1(ξ_α)` and `dρ_1(ξ_α) dρ_1(ξ_β)` (`α ≤ β`) for the `3`-dimensional
irreducible representation `ρ_1` of `SO(3)` are linearly independent in `gl_3(ℝ)`. -/
theorem linearIndependent_repOsculatingMatrices_rho1 :
    LinearIndependent ℝ (repOsculatingMatrices (dRhoMat 1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hentry : ∀ r c' : Fin 3,
      (∑ α : Fin 3, c (Sum.inl α) * dRhoMat 1 α r c') +
        ∑ α : Fin 3, ∑ β : Fin 3,
          (if h : α ≤ β then c (Sum.inr ⟨(α, β), h⟩) * (dRhoMat 1 α * dRhoMat 1 β) r c'
           else 0) = 0 := by
    intro r c'
    have h0 : (∑ k : OscIndex 3, c k • repOsculatingMatrices (dRhoMat 1) k) r c' = 0 := by
      simpa using congrFun (congrFun hc r) c'
    rw [Matrix.sum_apply, Fintype.sum_sum_type] at h0
    have h1 : ∑ α : Fin 3, (c (Sum.inl α) • repOsculatingMatrices (dRhoMat 1) (Sum.inl α)) r c' =
        ∑ α : Fin 3, c (Sum.inl α) * dRhoMat 1 α r c' :=
      Finset.sum_congr rfl fun α _ => by
        simp [Matrix.smul_apply, smul_eq_mul, repOsculatingMatrices_inl]
    have h2 : ∑ p : SymPair 3,
        (c (Sum.inr p) • repOsculatingMatrices (dRhoMat 1) (Sum.inr p)) r c' =
        ∑ α : Fin 3, ∑ β : Fin 3,
          if h : α ≤ β then c (Sum.inr ⟨(α, β), h⟩) * (dRhoMat 1 α * dRhoMat 1 β) r c' else 0 := by
      rw [sum_symPair]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      by_cases hαβ : α ≤ β <;> simp [hαβ, Matrix.smul_apply, smul_eq_mul, repOsculatingMatrices_inr]
    rw [← h1, ← h2]
    exact h0
  have h00 := hentry 0 0; have h01 := hentry 0 1; have h02 := hentry 0 2
  have h10 := hentry 1 0; have h11 := hentry 1 1; have h12 := hentry 1 2
  have h20 := hentry 2 0; have h21 := hentry 2 1; have h22 := hentry 2 2
  simp only [Fin.sum_univ_three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [↓reduceDIte, show ¬((1 : Fin 3) ≤ 0) by decide,
    show ¬((2 : Fin 3) ≤ 0) by decide, show ¬((2 : Fin 3) ≤ 1) by decide,
    dRhoMat_one_zero, dRhoMat_one_one, dRhoMat_one_two, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  norm_num at h00 h01 h02 h10 h11 h12 h20 h21 h22
  intro k; rcases k with α | ⟨⟨α, β⟩, hαβ⟩
  · fin_cases α <;> dsimp <;> linarith
  · fin_cases α <;> fin_cases β <;> dsimp <;> first | exact absurd hαβ (by decide) | linarith

private lemma coe_so3Exp (α : Fin 3) (t : ℝ) :
    (so3Exp α t : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp (t • (so3Xi α : Matrix (Fin 3) (Fin 3) ℝ)) := rfl

/-- The representation `ρ_1 : SO(3) → GL_3(ℝ) ⊂ gl_3(ℝ) ≃ ℝ^9` gives an osculatingly free
immersion of `SO(3)` into critical dimension `criticalDim 3 = 9`. -/
theorem isFreeAtEuclidean_rho1_criticalDim
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsFreeAtEuclidean
      (matToVecEquiv (2 * 1 + 1) ∘ fun t : Fin 3 → ℝ =>
        (rhoSO3 1 (g * orderedFinProd fun α : Fin 3 => so3Exp α (t α)) :
          Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ)) 0 := by
  refine (prop_partials_rep (rhoSO3 1) ?_ ?_ (hasDerivAt_rhoSO3_so3Exp 1) g).mpr
    linearIndependent_repOsculatingMatrices_rho1
  · intro α; apply Subtype.ext; rw [coe_so3Exp]; simp
  · intro α s t; apply Subtype.ext; simp only [Submonoid.coe_mul, coe_so3Exp, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

end TorusAndSO3Examples

end Papers.arxiv_2609_24777
