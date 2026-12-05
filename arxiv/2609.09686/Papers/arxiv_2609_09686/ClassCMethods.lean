module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Papers.arxiv_2609_09686.LineSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete Class $\mathcal C$ Optimization Methods

Formalization of the Section 2 membership proofs (`\label{sec:class}`, lines 135–148) of
Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`), proving that the Hestenes–Stiefel
conjugate gradient method (and PRP under exact line searches), general SPD secant quasi-Newton
updates, the Broyden positive family ($\theta \ge 0$, including BFGS at $\theta = 0$ and DFP at
$\theta = 1$), and L-BFGS of every memory $m \ge 1$ belong to Class $\mathcal C$.

## Main declarations

- **Hestenes–Stiefel conjugate gradient**: `hestenesStiefelDir`, `hestenesStiefelDir_def`,
  `hestenesStiefelDir_inner_y`, `hestenesStiefelDir_inner_gNext`,
  `hestenesStiefelDir_isClassC`, `hestenesStiefelDir_eq_prp`.
- **General SPD secant quasi-Newton**: `matApply`, `matApply_def`, `ofLp_matApply`,
  `matApply_apply`, `inner_matApply_right`, `inner_matApply_left`, `quasiNewtonDir_isClassC`.
- **Broyden positive family ($\theta \ge 0$), BFGS ($\theta = 0$), and DFP ($\theta = 1$)**:
  `broydenPositiveUpdate`, `broydenPositiveUpdate_def`, `broydenPositiveUpdate_zero`,
  `broydenPositiveUpdate_one`, `posDef_broydenPositiveUpdate`, `broydenPositiveUpdate_mulVec`,
  `inv_broydenPositiveUpdate_mulVec`, `broydenPositiveDir_isClassC`.
- **L-BFGS of every memory $m \ge 1$**: `lbfgsInvOp`, `lbfgsInvOp_nil`, `lbfgsInvOp_cons`,
  `lbfgsInvOp_append`, `lbfgsInvOp_concat`, `posDef_lbfgsInvOp`, `lbfgsInvOp_secant`,
  `lbfgsDir_isClassC`, `lbfgsDir_isClassC_of_nonempty`, `lbfgsDir_isClassC_fin`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 2):
- Section 2 membership bullets (`lines 135–148`): Hestenes–Stiefel (`hestenesStiefelDir_isClassC`,
  `hestenesStiefelDir_eq_prp`), Broyden positive family / BFGS / DFP
  (`broydenPositiveDir_isClassC`, `broydenPositiveUpdate_zero`, `broydenPositiveUpdate_one`),
  and L-BFGS for every memory $m \ge 1$ (`lbfgsDir_isClassC`, `lbfgsDir_isClassC_fin`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

open Matrix

section ConcreteMethods

variable {n : ℕ}

/-! ### 1. Hestenes–Stiefel Conjugate Gradient Method -/

/-- Hestenes–Stiefel conjugate gradient direction
`d_{k+1} = -g_{k+1} + (⟨g_{k+1}, y_k⟩ / ⟨d_k, y_k⟩) d_k`. -/
noncomputable def hestenesStiefelDir (gNext dPrev y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -gNext + (inner ℝ gNext y / inner ℝ dPrev y) • dPrev

/-- Definitional unfolding of `hestenesStiefelDir`. -/
theorem hestenesStiefelDir_def (gNext dPrev y : EuclideanSpace ℝ (Fin n)) :
    hestenesStiefelDir gNext dPrev y = -gNext + (inner ℝ gNext y / inner ℝ dPrev y) • dPrev := by
  rw [hestenesStiefelDir]

/-- Unconditional conjugacy of the Hestenes–Stiefel direction whenever `inner ℝ dPrev y ≠ 0`. -/
theorem hestenesStiefelDir_inner_y {gNext dPrev y : EuclideanSpace ℝ (Fin n)}
    (hdy : inner ℝ dPrev y ≠ 0) :
    inner ℝ (hestenesStiefelDir gNext dPrev y) y = 0 := by
  rw [hestenesStiefelDir_def, inner_add_left, inner_neg_left, inner_smul_left]
  simp only [conj_trivial, div_mul_cancel₀ _ hdy, neg_add_cancel]

/-- Under an exact step `inner ℝ gNext dPrev = 0`,
`inner ℝ (hestenesStiefelDir gNext dPrev y) gNext = -(‖gNext‖ ^ 2)`. -/
theorem hestenesStiefelDir_inner_gNext {gNext dPrev y : EuclideanSpace ℝ (Fin n)}
    (hexact : inner ℝ gNext dPrev = 0) :
    inner ℝ (hestenesStiefelDir gNext dPrev y) gNext = -(‖gNext‖ ^ 2) := by
  have hd : inner ℝ dPrev gNext = 0 := by rw [real_inner_comm, hexact]
  rw [hestenesStiefelDir_def, inner_add_left, inner_neg_left, inner_smul_left, hd,
    real_inner_self_eq_norm_sq]
  ring

/-- The Hestenes–Stiefel conjugate gradient method belongs to Class $\mathcal C$: whenever
`inner ℝ gNext dPrev = 0`, `inner ℝ dPrev y ≠ 0`, and `gNext ≠ 0`, `hestenesStiefelDir` satisfies
`IsClassCDirection y gNext`. -/
theorem hestenesStiefelDir_isClassC {gNext dPrev y : EuclideanSpace ℝ (Fin n)}
    (hexact : inner ℝ gNext dPrev = 0) (hdy : inner ℝ dPrev y ≠ 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext (hestenesStiefelDir gNext dPrev y) := by
  rw [isClassCDirection_iff]
  refine ⟨hestenesStiefelDir_inner_y hdy, ?_⟩
  rw [hestenesStiefelDir_inner_gNext hexact]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgNext))

/-- Equivalence of Hestenes–Stiefel and Polak–Ribière–Polyak directions under exact line search
(`inner ℝ gNext dPrev = 0`) and the previous exact CG relation
`inner ℝ dPrev gPrev = -(‖gPrev‖ ^ 2)`. -/
theorem hestenesStiefelDir_eq_prp {gPrev gNext dPrev : EuclideanSpace ℝ (Fin n)}
    (hexact : inner ℝ gNext dPrev = 0)
    (hprev : inner ℝ dPrev gPrev = -(‖gPrev‖ ^ 2)) :
    hestenesStiefelDir gNext dPrev (gNext - gPrev) =
      -gNext + (inner ℝ gNext (gNext - gPrev) / ‖gPrev‖ ^ 2) • dPrev := by
  have hd : inner ℝ dPrev gNext = 0 := by rw [real_inner_comm, hexact]
  have hden : inner ℝ dPrev (gNext - gPrev) = ‖gPrev‖ ^ 2 := by
    rw [inner_sub_right, hd, hprev, zero_sub, neg_neg]
  rw [hestenesStiefelDir_def, hden]

/-! ### 2. Matrix Action and General SPD Quasi-Newton Membership -/

/-- Action of a real `n × n` matrix `H` on a Euclidean vector `v : EuclideanSpace ℝ (Fin n)`. -/
def matApply (H : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (H *ᵥ v.ofLp)

/-- Definitional unfolding of `matApply`. -/
theorem matApply_def (H : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matApply H v = WithLp.toLp 2 (H *ᵥ v.ofLp) := by
  rw [matApply]; rfl

@[simp, grind =]
theorem ofLp_matApply (H : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (matApply H v).ofLp = H *ᵥ v.ofLp := by
  rw [matApply_def]

/-- Coordinatewise application of `matApply`. -/
theorem matApply_apply (H : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matApply H v i = (H *ᵥ v.ofLp) i := by
  rw [matApply_def]

/-- Inner product representation of `inner ℝ u (matApply H v)` via `dotProduct`. -/
theorem inner_matApply_right (H : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (matApply H v) = u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matApply, star_trivial, dotProduct_comm]

/-- Inner product representation of `inner ℝ (matApply H u) v` via `dotProduct`. -/
theorem inner_matApply_left (H : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matApply H u) v = v.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matApply, star_trivial]

/-- Any symmetric positive definite inverse-Hessian approximation `H` satisfying the secant
equation `matApply H y = s` produces a Class $\mathcal C$ direction `-matApply H gNext` whenever
`inner ℝ gNext s = 0` and `gNext ≠ 0`. -/
theorem quasiNewtonDir_isClassC {H : Matrix (Fin n) (Fin n) ℝ}
    {s y gNext : EuclideanSpace ℝ (Fin n)} (hH : H.PosDef) (hsec : matApply H y = s)
    (hgs : inner ℝ gNext s = 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext (-matApply H gNext) := by
  have hsym : H.IsSymm := hH.isHermitian.isSymm
  rw [isClassCDirection_iff]
  refine ⟨?_, ?_⟩
  · rw [inner_neg_left, inner_matApply_left, hsym.dotProduct_mulVec_comm,
      ← inner_matApply_right, hsec, hgs, neg_zero]
  · rw [inner_neg_left, inner_matApply_left]
    have hg_ne : gNext.ofLp ≠ 0 :=
      fun h ↦ hgNext (WithLp.ofLp_injective 2 (by simpa using h))
    have hpos : 0 < gNext.ofLp ⬝ᵥ (H *ᵥ gNext.ofLp) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_pos hg_ne
    linarith

/-! ### 3. Broyden Positive Family (`θ ≥ 0`), BFGS (`θ = 0`), and DFP (`θ = 1`) -/

/-- Broyden positive-family primal Hessian update parameterized by `θ : ℝ` (`θ = 0` gives BFGS
and `θ = 1` gives DFP). -/
noncomputable def broydenPositiveUpdate (B : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (s y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.bfgsUpdate B s y +
    (θ * (s ⬝ᵥ (B *ᵥ s))) •
      Matrix.vecMulVec
        ((1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s))
        ((1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s))

/-- Definitional unfolding of `broydenPositiveUpdate`. -/
theorem broydenPositiveUpdate_def (B : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (s y : Fin n → ℝ) :
    broydenPositiveUpdate B θ s y =
      Optimization.bfgsUpdate B s y +
        (θ * (s ⬝ᵥ (B *ᵥ s))) •
          Matrix.vecMulVec
            ((1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s))
            ((1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s)) := by
  rw [broydenPositiveUpdate]

/-- At `θ = 0`, `broydenPositiveUpdate` reduces to the primal BFGS update
`Optimization.bfgsUpdate`. -/
@[simp, grind =]
theorem broydenPositiveUpdate_zero (B : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    broydenPositiveUpdate B 0 s y = Optimization.bfgsUpdate B s y := by
  simp [broydenPositiveUpdate_def]

/-- At `θ = 1`, for symmetric `B` with `0 < s ⬝ᵥ (B *ᵥ s)` and `y ⬝ᵥ s ≠ 0`,
`broydenPositiveUpdate` coincides with the primal DFP update `Optimization.bfgsInvUpdate B y s`. -/
theorem broydenPositiveUpdate_one {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {s y : Fin n → ℝ} (hsBs : 0 < s ⬝ᵥ (B *ᵥ s)) (hys : y ⬝ᵥ s ≠ 0) :
    broydenPositiveUpdate B 1 s y = Optimization.bfgsInvUpdate B y s := by
  rw [broydenPositiveUpdate_def, Optimization.bfgsUpdate_def,
    Optimization.bfgsInvUpdate_eq_add_rankTwo]
  have hsB : s ᵥ* B = B *ᵥ s := by rw [← mulVec_transpose, hB.eq]
  have hsy : s ⬝ᵥ y = y ⬝ᵥ s := dotProduct_comm s y
  rw [hsB, hsy]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hsBs.ne', hys]
  ring

/-- Hereditary positive definiteness of the Broyden positive family for all `θ ≥ 0`. -/
theorem posDef_broydenPositiveUpdate {B : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} {s y : Fin n → ℝ}
    (hB : B.PosDef) (hθ : 0 ≤ θ) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (broydenPositiveUpdate B θ s y).PosDef := by
  have hbfgs := Optimization.posDef_bfgsUpdate hB hs hys
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  let u : Fin n → ℝ := (1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s)
  have hu_psd : Matrix.PosSemidef (Matrix.vecMulVec u u) := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hrank1_psd : Matrix.PosSemidef ((θ * (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec u u) :=
    hu_psd.smul (mul_nonneg hθ hsBs.le)
  rw [broydenPositiveUpdate_def]
  exact hbfgs.add_posSemidef hrank1_psd

/-- Primal secant equation for the Broyden positive family:
`broydenPositiveUpdate B θ s y *ᵥ s = y`. -/
theorem broydenPositiveUpdate_mulVec (B : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) {s y : Fin n → ℝ}
    (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hys : y ⬝ᵥ s ≠ 0) :
    broydenPositiveUpdate B θ s y *ᵥ s = y := by
  let u : Fin n → ℝ := (1 / (y ⬝ᵥ s)) • y - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B *ᵥ s)
  have hu : u ⬝ᵥ s = 0 := by
    dsimp [u]
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (B *ᵥ s) s, one_div_mul_cancel hys, one_div_mul_cancel hsBs, sub_self]
  rw [broydenPositiveUpdate_def, add_mulVec, Optimization.bfgsUpdate_mulVec hsBs hys,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hu, zero_smul, smul_zero, add_zero]

/-- Inverse secant equation for the Broyden positive family:
`(broydenPositiveUpdate B θ s y)⁻¹ *ᵥ y = s`. -/
theorem inv_broydenPositiveUpdate_mulVec {B : Matrix (Fin n) (Fin n) ℝ} (θ : ℝ)
    {s y : Fin n → ℝ} (hB : B.PosDef) (hθ : 0 ≤ θ) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (broydenPositiveUpdate B θ s y)⁻¹ *ᵥ y = s := by
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  have hpd := posDef_broydenPositiveUpdate hB hθ hs hys
  have hunit : IsUnit (broydenPositiveUpdate B θ s y).det :=
    isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hsec := broydenPositiveUpdate_mulVec B θ hsBs.ne' hys.ne'
  calc
    (broydenPositiveUpdate B θ s y)⁻¹ *ᵥ y
        = (broydenPositiveUpdate B θ s y)⁻¹ *ᵥ (broydenPositiveUpdate B θ s y *ᵥ s) := by
          rw [hsec]
    _ = ((broydenPositiveUpdate B θ s y)⁻¹ * broydenPositiveUpdate B θ s y) *ᵥ s := by
          rw [mulVec_mulVec]
    _ = s := by rw [nonsing_inv_mul _ hunit, one_mulVec]

/-- Every member of the Broyden positive family (`θ ≥ 0`, including BFGS at `θ = 0` and DFP at
`θ = 1`) produces a Class $\mathcal C$ direction whenever `B.PosDef`, `s ≠ 0`, `0 < inner ℝ s y`,
`inner ℝ gNext s = 0`, and `gNext ≠ 0`. -/
theorem broydenPositiveDir_isClassC {B : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    {s y gNext : EuclideanSpace ℝ (Fin n)} (hθ : 0 ≤ θ) (hB : B.PosDef) (hs : s ≠ 0)
    (hys : 0 < inner ℝ s y) (hgs : inner ℝ gNext s = 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext
      (-matApply (broydenPositiveUpdate B θ s.ofLp y.ofLp)⁻¹ gNext) := by
  have hs' : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 (by simpa using h))
  have hys' : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hys
  have hpd := (posDef_broydenPositiveUpdate hB hθ hs' hys').inv
  have hsec : matApply (broydenPositiveUpdate B θ s.ofLp y.ofLp)⁻¹ y = s := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_matApply]
    exact inv_broydenPositiveUpdate_mulVec θ hB hθ hs' hys'
  exact quasiNewtonDir_isClassC hpd hsec hgs hgNext

/-! ### 4. L-BFGS of Every Memory `m ≥ 1` -/

/-- Recursive L-BFGS inverse Hessian operator applying `Optimization.bfgsInvUpdate` along a
history list of `(s_i, y_i)` pairs ordered from oldest to newest. -/
noncomputable def lbfgsInvOp (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    List ((Fin n → ℝ) × (Fin n → ℝ)) → Matrix (Fin n) (Fin n) ℝ
  | [] => H₀
  | (s, y) :: rest => lbfgsInvOp (Optimization.bfgsInvUpdate H₀ s y) rest

@[simp, grind =]
theorem lbfgsInvOp_nil (H₀ : Matrix (Fin n) (Fin n) ℝ) : lbfgsInvOp H₀ [] = H₀ := by
  rw [lbfgsInvOp]

@[simp, grind =]
theorem lbfgsInvOp_cons (H₀ : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ)
    (rest : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    lbfgsInvOp H₀ ((s, y) :: rest) =
      lbfgsInvOp (Optimization.bfgsInvUpdate H₀ s y) rest := by
  rw [lbfgsInvOp]

/-- Appending two history windows composes `lbfgsInvOp`. -/
theorem lbfgsInvOp_append (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs₁ pairs₂ : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    lbfgsInvOp H₀ (pairs₁ ++ pairs₂) = lbfgsInvOp (lbfgsInvOp H₀ pairs₁) pairs₂ := by
  induction pairs₁ generalizing H₀ with
  | nil => simp
  | cons p ps ih => rcases p with ⟨s, y⟩; simp [ih]

/-- Extending a history window with the newest pair `(s, y)` applies `Optimization.bfgsInvUpdate`
outermost. -/
theorem lbfgsInvOp_concat (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List ((Fin n → ℝ) × (Fin n → ℝ))) (s y : Fin n → ℝ) :
    lbfgsInvOp H₀ (pairs ++ [(s, y)]) =
      Optimization.bfgsInvUpdate (lbfgsInvOp H₀ pairs) s y := by
  rw [lbfgsInvOp_append]; simp

/-- Hereditary positive definiteness of `lbfgsInvOp` when `H₀.PosDef` and every pair in the
history window satisfies the curvature condition `0 < p.2 ⬝ᵥ p.1`. -/
theorem posDef_lbfgsInvOp {H₀ : Matrix (Fin n) (Fin n) ℝ}
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))}
    (hH₀ : H₀.PosDef) (hpairs : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    (lbfgsInvOp H₀ pairs).PosDef := by
  induction pairs generalizing H₀ with
  | nil => simpa using hH₀
  | cons p ps ih =>
    have hp := hpairs p List.mem_cons_self
    have hnext := Optimization.posDef_bfgsInvUpdate hH₀ hp
    exact ih hnext fun q hq ↦ hpairs q (List.mem_cons_of_mem p hq)

/-- Secant equation for L-BFGS of every memory `m = pairs.length + 1 ≥ 1`:
`lbfgsInvOp H₀ (pairs ++ [(s, y)]) *ᵥ y = s` whenever `y ⬝ᵥ s ≠ 0`. -/
theorem lbfgsInvOp_secant (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List ((Fin n → ℝ) × (Fin n → ℝ))) {s y : Fin n → ℝ} (hys : y ⬝ᵥ s ≠ 0) :
    lbfgsInvOp H₀ (pairs ++ [(s, y)]) *ᵥ y = s := by
  rw [lbfgsInvOp_concat]
  exact Optimization.bfgsInvUpdate_mulVec (lbfgsInvOp H₀ pairs) hys

/-- L-BFGS with any positive definite background scaling `H₀`, any window `pairs` of older positive
curvature pairs (so memory `m = pairs.length + 1 ≥ 1`), `0 < inner ℝ s y`,
`inner ℝ gNext s = 0`, and `gNext ≠ 0` produces a Class $\mathcal C$ direction. -/
theorem lbfgsDir_isClassC {H₀ : Matrix (Fin n) (Fin n) ℝ}
    (pairs : List ((Fin n → ℝ) × (Fin n → ℝ))) {s y gNext : EuclideanSpace ℝ (Fin n)}
    (hH₀ : H₀.PosDef) (hpairs : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1)
    (hys : 0 < inner ℝ s y) (hgs : inner ℝ gNext s = 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext
      (-matApply (lbfgsInvOp H₀ (pairs ++ [(s.ofLp, y.ofLp)])) gNext) := by
  have hys' : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hys
  have hpairs' : ∀ p ∈ pairs ++ [(s.ofLp, y.ofLp)], 0 < p.2 ⬝ᵥ p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp_old | hp_new
    · exact hpairs p hp_old
    · rw [List.mem_singleton] at hp_new; simpa [hp_new] using hys'
  have hpd := posDef_lbfgsInvOp hH₀ hpairs'
  have hsec : matApply (lbfgsInvOp H₀ (pairs ++ [(s.ofLp, y.ofLp)])) y = s := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_matApply]
    exact lbfgsInvOp_secant H₀ pairs hys'.ne'
  exact quasiNewtonDir_isClassC hpd hsec hgs hgNext

/-- Non-empty-history variant of `lbfgsDir_isClassC`. -/
theorem lbfgsDir_isClassC_of_nonempty {H₀ : Matrix (Fin n) (Fin n) ℝ}
    {history : List ((Fin n → ℝ) × (Fin n → ℝ))} {s y gNext : EuclideanSpace ℝ (Fin n)}
    (hne : history ≠ []) (hlast : history.getLast hne = (s.ofLp, y.ofLp))
    (hH₀ : H₀.PosDef) (hcurv : ∀ p ∈ history, 0 < p.2 ⬝ᵥ p.1)
    (hgs : inner ℝ gNext s = 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext (-matApply (lbfgsInvOp H₀ history) gNext) := by
  have hmem : (s.ofLp, y.ofLp) ∈ history := hlast ▸ List.getLast_mem hne
  have hys : 0 < inner ℝ s y := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hcurv (s.ofLp, y.ofLp) hmem
  have hsplit : history.dropLast ++ [(s.ofLp, y.ofLp)] = history := by
    simpa [hlast] using List.dropLast_append_getLast hne
  rw [← hsplit]
  exact lbfgsDir_isClassC history.dropLast hH₀
    (fun p hp ↦ hcurv p (List.dropLast_subset history hp)) hys hgs hgNext

/-- Fixed-memory `m ≥ 1` variant of `lbfgsDir_isClassC` over an indexed curvature window
`window : Fin m → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem lbfgsDir_isClassC_fin {m : ℕ} (hm : 1 ≤ m) {H₀ : Matrix (Fin n) (Fin n) ℝ}
    (window : Fin m → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {s y gNext : EuclideanSpace ℝ (Fin n)}
    (hlast : window ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = (s, y))
    (hH₀ : H₀.PosDef) (hcurv : ∀ i : Fin m, 0 < inner ℝ (window i).1 (window i).2)
    (hgs : inner ℝ gNext s = 0) (hgNext : gNext ≠ 0) :
    IsClassCDirection y gNext
      (-matApply (lbfgsInvOp H₀ (List.ofFn fun i ↦ ((window i).1.ofLp, (window i).2.ofLp)))
        gNext) := by
  let history : List ((Fin n → ℝ) × (Fin n → ℝ)) :=
    List.ofFn fun i ↦ ((window i).1.ofLp, (window i).2.ofLp)
  have hne : history ≠ [] := by
    intro h0
    have hlen : history.length = m := List.length_ofFn
    rw [h0, List.length_nil] at hlen
    omega
  have hgetLast : history.getLast hne = (s.ofLp, y.ofLp) := by
    rw [List.getLast_eq_getElem]
    have hlen : history.length - 1 < m := by
      have : history.length = m := List.length_ofFn
      omega
    have hidx : (⟨history.length - 1, hlen⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
      ext; simp [history]
    simp only [history, List.getElem_ofFn, hidx, hlast]
  have hcurv' : ∀ p ∈ history, 0 < p.2 ⬝ᵥ p.1 := by
    intro p hp
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hcurv i
  exact lbfgsDir_isClassC_of_nonempty hne hgetLast hH₀ hcurv' hgs hgNext

end ConcreteMethods

end Papers.arxiv_2609_09686
