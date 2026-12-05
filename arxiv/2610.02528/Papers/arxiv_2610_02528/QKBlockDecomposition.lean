module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.InducedGeometry

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query--Key Block Rescaling and Induced Kernel Decomposition

This module proves the block-Jacobian rescaling laws and induced trajectory kernel decomposition
from Appendix E of Ouns El Harzli and Yudong Cao,
*Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`),
under standard Lean axioms:

1. **Parameter Block Packing (`packQKRestParams`, `rescaleQKRestParams`)**:
   - Flattened Euclidean parameter decomposition $(W_Q, W_K, \theta_{\mathrm{rest}})$ and
     rescaled parameters $\theta^{(c)} = (c W_Q, c^{-1} W_K, \theta_{\mathrm{rest}})$.
   - Continuous linear embeddings `inlQCLM`, `inlKCLM`, `inrRestCLM`, and the inverse scaling
     automorphism `paramInvScaleCLM`.
2. **Jacobian Block Scaling & Induced Kernel Decomposition**:
   - `inducedKernelMat_rescale_decomp`: proves $J_Q^{(c)} = c^{-1} J_Q$, $J_K^{(c)} = c J_K$,
     $J_{\mathrm{rest}}^{(c)} = J_{\mathrm{rest}}$, and
     $$K_{\theta^{(c)}} = J_{\mathrm{rest}} J_{\mathrm{rest}}^\top + c^{-2} J_Q J_Q^\top +
       c^2 J_K J_K^\top.$$
   - `exists_rescale_inducedKernelMat_ne`: proves that under attention nondegeneracy
     $J_Q \neq 0 \lor J_K \neq 0$, there exists $c > 0$
     with $c \neq 1$ such that $K_{\theta^{(c)}} \neq K_\theta$.

## Main declarations

- `packQKRestParams`, `rescaleQKRestParams`: Euclidean block packing of
  $(W_Q, W_K, \theta_{\mathrm{rest}})$.
- `inlQCLM`, `inlKCLM`, `inrRestCLM`, `paramInvScaleCLM`: block embeddings and scaling CLMs.
- `inducedKernelMat_rescale_decomp`: Theorem 3, Part 2a.
- `exists_rescale_inducedKernelMat_ne`: Theorem 3, Part 2b.

## Source correspondence

- `iclr2027_conference.tex`:
  all declarations in this module (see `TransformerSmoothness` and `UniversalTheorem3` for the
  universal causal `SequenceTransformer` Theorem 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Real Set
open scoped BigOperators

section QKBlockPacking

/-- Pack query parameters `W_Q`, key parameters `W_K`, and remaining transformer parameters
`θ_rest` into a single flattened Euclidean parameter vector. -/
noncomputable def packQKRestParams {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  WithLp.toLp 2 (Fin.append (Fin.append W_Q.ofLp W_K.ofLp) θ_rest.ofLp)

/-- Definitional unfolding of `packQKRestParams`. -/
lemma packQKRestParams_def {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams W_Q W_K θ_rest =
      WithLp.toLp 2 (Fin.append (Fin.append W_Q.ofLp W_K.ofLp) θ_rest.ofLp) := by
  unfold packQKRestParams
  rfl

/-- Rescaled parameter vector $\theta^{(c)} = (c W_Q, c^{-1} W_K, \theta_{\mathrm{rest}})$. -/
noncomputable def rescaleQKRestParams {p_Q p_K p_rest : ℕ} (c : ℝ)
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  packQKRestParams (c • W_Q) (c⁻¹ • W_K) θ_rest

/-- Definitional unfolding of `rescaleQKRestParams`. -/
lemma rescaleQKRestParams_def {p_Q p_K p_rest : ℕ} (c : ℝ)
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    rescaleQKRestParams c W_Q W_K θ_rest = packQKRestParams (c • W_Q) (c⁻¹ • W_K) θ_rest := by
  unfold rescaleQKRestParams
  rfl

/-- Continuous linear embedding of `W_Q` into the combined parameter space. -/
noncomputable def inlQCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin p_Q) →L[ℝ] EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ packQKRestParams u 0 0
      map_add' := fun u₁ u₂ ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp
      map_smul' := fun a u ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, RingHom.id_apply]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp }

/-- Evaluation of `inlQCLM`. -/
@[simp]
lemma inlQCLM_apply (p_Q p_K p_rest : ℕ) (u : EuclideanSpace ℝ (Fin p_Q)) :
    inlQCLM p_Q p_K p_rest u = packQKRestParams u 0 0 := by
  unfold inlQCLM
  rfl

/-- Continuous linear embedding of `W_K` into the combined parameter space. -/
noncomputable def inlKCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin p_K) →L[ℝ] EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ packQKRestParams 0 v 0
      map_add' := fun v₁ v₂ ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp
      map_smul' := fun a v ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, RingHom.id_apply]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp }

/-- Evaluation of `inlKCLM`. -/
@[simp]
lemma inlKCLM_apply (p_Q p_K p_rest : ℕ) (v : EuclideanSpace ℝ (Fin p_K)) :
    inlKCLM p_Q p_K p_rest v = packQKRestParams 0 v 0 := by
  unfold inlKCLM
  rfl

/-- Continuous linear embedding of `θ_rest` into the combined parameter space. -/
noncomputable def inrRestCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin p_rest) →L[ℝ] EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ packQKRestParams 0 0 w
      map_add' := fun w₁ w₂ ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp
      map_smul' := fun a w ↦ by
        apply WithLp.ofLp_injective; ext idx
        simp only [packQKRestParams_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, RingHom.id_apply]
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
        · simp }

/-- Evaluation of `inrRestCLM`. -/
@[simp]
lemma inrRestCLM_apply (p_Q p_K p_rest : ℕ) (w : EuclideanSpace ℝ (Fin p_rest)) :
    inrRestCLM p_Q p_K p_rest w = packQKRestParams 0 0 w := by
  unfold inrRestCLM
  rfl

/-- Continuous linear rescaling automorphism `(u_Q, u_K, u_rest) ↦ (c⁻¹ • u_Q, c • u_K, u_rest)`. -/
noncomputable def paramInvScaleCLM (p_Q p_K p_rest : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) →L[ℝ]
      EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (Fin.append
        (Fin.append (fun i : Fin p_Q ↦ c⁻¹ * z.ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i)))
          (fun j : Fin p_K ↦ c * z.ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j))))
        (fun k : Fin p_rest ↦ z.ofLp (Fin.natAdd (p_Q + p_K) k)))
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective; ext idx
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp [mul_add]
        · simp
      map_smul' := fun a z ↦ by
        apply WithLp.ofLp_injective; ext idx
        refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp <;> ring
        · simp }

private lemma paramInvScaleCLM_apply_Q {p_Q p_K p_rest : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))) (i : Fin p_Q) :
    (paramInvScaleCLM p_Q p_K p_rest c z).ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i)) =
      c⁻¹ * z.ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i)) := by
  simp [paramInvScaleCLM]

private lemma paramInvScaleCLM_apply_K {p_Q p_K p_rest : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))) (j : Fin p_K) :
    (paramInvScaleCLM p_Q p_K p_rest c z).ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j)) =
      c * z.ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j)) := by
  simp [paramInvScaleCLM]

private lemma paramInvScaleCLM_apply_rest {p_Q p_K p_rest : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))) (k : Fin p_rest) :
    (paramInvScaleCLM p_Q p_K p_rest c z).ofLp (Fin.natAdd (p_Q + p_K) k) =
      z.ofLp (Fin.natAdd (p_Q + p_K) k) := by
  simp [paramInvScaleCLM]

private lemma paramInvScaleCLM_pack {p_Q p_K p_rest : ℕ} {c : ℝ} (hc : c ≠ 0)
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    paramInvScaleCLM p_Q p_K p_rest c (rescaleQKRestParams c W_Q W_K θ_rest) =
      packQKRestParams W_Q W_K θ_rest := by
  apply WithLp.ofLp_injective
  ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
    · rw [paramInvScaleCLM_apply_Q, rescaleQKRestParams_def]
      simp [packQKRestParams_def, WithLp.ofLp_smul, ← mul_assoc, inv_mul_cancel₀ hc]
    · rw [paramInvScaleCLM_apply_K, rescaleQKRestParams_def]
      simp [packQKRestParams_def, WithLp.ofLp_smul, ← mul_assoc, mul_inv_cancel₀ hc]
  · rw [paramInvScaleCLM_apply_rest, rescaleQKRestParams_def]
    simp [packQKRestParams_def]

private lemma paramInvScaleCLM_general {p_Q p_K p_rest : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))) :
    paramInvScaleCLM p_Q p_K p_rest c z =
      rescaleQKRestParams c⁻¹
        (WithLp.toLp 2 fun i : Fin p_Q ↦ z.ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i)))
        (WithLp.toLp 2 fun j : Fin p_K ↦ z.ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j)))
        (WithLp.toLp 2 fun k : Fin p_rest ↦ z.ofLp (Fin.natAdd (p_Q + p_K) k)) := by
  apply WithLp.ofLp_injective
  ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
    · rw [paramInvScaleCLM_apply_Q, rescaleQKRestParams_def, packQKRestParams_def]
      simp [WithLp.ofLp_smul]
    · rw [paramInvScaleCLM_apply_K, rescaleQKRestParams_def, packQKRestParams_def]
      simp [WithLp.ofLp_smul]
  · rw [paramInvScaleCLM_apply_rest, rescaleQKRestParams_def, packQKRestParams_def]
    simp

private lemma packQKRestParams_projections {p_Q p_K p_rest : ℕ}
    (z : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))) :
    packQKRestParams
      (WithLp.toLp 2 fun i : Fin p_Q ↦ z.ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i)))
      (WithLp.toLp 2 fun j : Fin p_K ↦ z.ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j)))
      (WithLp.toLp 2 fun k : Fin p_rest ↦ z.ofLp (Fin.natAdd (p_Q + p_K) k)) = z := by
  apply WithLp.ofLp_injective
  ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp [packQKRestParams_def]
  · simp [packQKRestParams_def]

private lemma packQKRestParams_add_Q {p_Q p_K p_rest : ℕ}
    (W_Q u : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams u W_K θ_rest =
      packQKRestParams W_Q W_K θ_rest + inlQCLM p_Q p_K p_rest (u - W_Q) := by
  apply WithLp.ofLp_injective; ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij <;>
      simp [inlQCLM, packQKRestParams_def]
  · simp [inlQCLM, packQKRestParams_def]

private lemma packQKRestParams_add_K {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K v : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams W_Q v θ_rest =
      packQKRestParams W_Q W_K θ_rest + inlKCLM p_Q p_K p_rest (v - W_K) := by
  apply WithLp.ofLp_injective; ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij <;>
      simp [inlKCLM, packQKRestParams_def]
  · simp [inlKCLM, packQKRestParams_def]

private lemma packQKRestParams_add_rest {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest w : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams W_Q W_K w =
      packQKRestParams W_Q W_K θ_rest + inrRestCLM p_Q p_K p_rest (w - θ_rest) := by
  apply WithLp.ofLp_injective; ext idx
  refine Fin.addCases (fun ij ↦ ?_) (fun r ↦ ?_) idx
  · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij <;>
      simp [inrRestCLM, packQKRestParams_def]
  · simp [inrRestCLM, packQKRestParams_def]

/-- Fréchet derivative of `u ↦ packQKRestParams u W_K θ_rest` is `inlQCLM p_Q p_K p_rest`. -/
theorem hasFDerivAt_packQKRestParams_Q {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    HasFDerivAt (fun u ↦ packQKRestParams u W_K θ_rest) (inlQCLM p_Q p_K p_rest) W_Q := by
  have hmap : (fun u ↦ packQKRestParams u W_K θ_rest) =
      fun u ↦ packQKRestParams W_Q W_K θ_rest + inlQCLM p_Q p_K p_rest (u - W_Q) :=
    funext fun u ↦ packQKRestParams_add_Q W_Q u W_K θ_rest
  rw [hmap]
  simpa using ((inlQCLM p_Q p_K p_rest).hasFDerivAt.comp W_Q
    ((hasFDerivAt_id W_Q).sub_const W_Q)).const_add (packQKRestParams W_Q W_K θ_rest)

/-- Fréchet derivative of `v ↦ packQKRestParams W_Q v θ_rest` is `inlKCLM p_Q p_K p_rest`. -/
theorem hasFDerivAt_packQKRestParams_K {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    HasFDerivAt (fun v ↦ packQKRestParams W_Q v θ_rest) (inlKCLM p_Q p_K p_rest) W_K := by
  have hmap : (fun v ↦ packQKRestParams W_Q v θ_rest) =
      fun v ↦ packQKRestParams W_Q W_K θ_rest + inlKCLM p_Q p_K p_rest (v - W_K) :=
    funext fun v ↦ packQKRestParams_add_K W_Q W_K v θ_rest
  rw [hmap]
  simpa using ((inlKCLM p_Q p_K p_rest).hasFDerivAt.comp W_K
    ((hasFDerivAt_id W_K).sub_const W_K)).const_add (packQKRestParams W_Q W_K θ_rest)

/-- Fréchet derivative of `w ↦ packQKRestParams W_Q W_K w` is `inrRestCLM p_Q p_K p_rest`. -/
theorem hasFDerivAt_packQKRestParams_rest {p_Q p_K p_rest : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
    (θ_rest : EuclideanSpace ℝ (Fin p_rest)) :
    HasFDerivAt (fun w ↦ packQKRestParams W_Q W_K w) (inrRestCLM p_Q p_K p_rest) θ_rest := by
  have hmap : (fun w ↦ packQKRestParams W_Q W_K w) =
      fun w ↦ packQKRestParams W_Q W_K θ_rest + inrRestCLM p_Q p_K p_rest (w - θ_rest) :=
    funext fun w ↦ packQKRestParams_add_rest W_Q W_K θ_rest w
  rw [hmap]
  simpa using ((inrRestCLM p_Q p_K p_rest).hasFDerivAt.comp θ_rest
    ((hasFDerivAt_id θ_rest).sub_const θ_rest)).const_add (packQKRestParams W_Q W_K θ_rest)

/-- **Theorem 3, Part 2a**:
If a rollout map `rollout` on `(W_Q, W_K, θ_rest)` is differentiable at `(W_Q, W_K, θ_rest)` and
invariant under `(W_Q, W_K) ↦ (c • W_Q, c⁻¹ • W_K)` for all `c > 0`, then at
`θ^{(c)} = (c • W_Q, c⁻¹ • W_K, θ_rest)`:
1. The query, key, and remaining Jacobian blocks scale as
   $J_Q^{(c)} = c^{-1} J_Q$, $J_K^{(c)} = c J_K$, and $J_{\mathrm{rest}}^{(c)} = J_{\mathrm{rest}}$.
2. The induced kernel decomposes as
   $K_{\theta^{(c)}} = J_{\mathrm{rest}} J_{\mathrm{rest}}^\top + c^{-2} J_Q J_Q^\top +
   c^2 J_K J_K^\top$. -/
theorem inducedKernelMat_rescale_decomp {p_Q p_K p_rest n : ℕ}
    {rollout : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) → EuclideanSpace ℝ (Fin n)}
    (hinv : ∀ (c : ℝ), 0 < c →
      ∀ (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
        (θ_rest : EuclideanSpace ℝ (Fin p_rest)),
        rollout (rescaleQKRestParams c W_Q W_K θ_rest) =
          rollout (packQKRestParams W_Q W_K θ_rest))
    {W_Q : EuclideanSpace ℝ (Fin p_Q)} {W_K : EuclideanSpace ℝ (Fin p_K)}
    {θ_rest : EuclideanSpace ℝ (Fin p_rest)}
    (hdiff : DifferentiableAt ℝ rollout (packQKRestParams W_Q W_K θ_rest))
    {c : ℝ} (hc : 0 < c) :
    let zc := rescaleQKRestParams c W_Q W_K θ_rest
    let J_Q := rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q
    let J_K := rolloutJacobianMat (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K
    let J_rest := rolloutJacobianMat (fun w ↦ rollout (packQKRestParams W_Q W_K w)) θ_rest
    let J_Qc :=
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u (c⁻¹ • W_K) θ_rest)) (c • W_Q)
    let J_Kc :=
      rolloutJacobianMat (fun v ↦ rollout (packQKRestParams (c • W_Q) v θ_rest)) (c⁻¹ • W_K)
    let J_restc :=
      rolloutJacobianMat (fun w ↦ rollout (packQKRestParams (c • W_Q) (c⁻¹ • W_K) w)) θ_rest
    J_Qc = c⁻¹ • J_Q ∧ J_Kc = c • J_K ∧ J_restc = J_rest ∧
      inducedKernelMat (rolloutJacobianMat rollout zc) =
        inducedKernelMat J_rest + (c⁻¹ ^ 2) • inducedKernelMat J_Q +
          (c ^ 2) • inducedKernelMat J_K := by
  intro zc J_Q J_K J_rest J_Qc J_Kc J_restc
  let z₀ := packQKRestParams W_Q W_K θ_rest
  have hcne : c ≠ 0 := hc.ne'
  have hcomp_eq : rollout = rollout ∘ paramInvScaleCLM p_Q p_K p_rest c := by
    ext z
    simp only [Function.comp_apply, paramInvScaleCLM_general]
    rw [hinv c⁻¹ (inv_pos.mpr hc), packQKRestParams_projections]
  have hfderiv_c :
      HasFDerivAt rollout ((fderiv ℝ rollout z₀).comp (paramInvScaleCLM p_Q p_K p_rest c)) zc := by
    have h1 : HasFDerivAt (rollout ∘ paramInvScaleCLM p_Q p_K p_rest c)
        ((fderiv ℝ rollout (paramInvScaleCLM p_Q p_K p_rest c zc)).comp
          (paramInvScaleCLM p_Q p_K p_rest c)) zc := by
      refine HasFDerivAt.comp zc ?_ (paramInvScaleCLM p_Q p_K p_rest c).hasFDerivAt
      rw [paramInvScaleCLM_pack hcne]
      exact hdiff.hasFDerivAt
    rw [paramInvScaleCLM_pack hcne] at h1
    rw [← hcomp_eq] at h1
    exact h1
  have hfderiv_c_eq : fderiv ℝ rollout zc =
      (fderiv ℝ rollout z₀).comp (paramInvScaleCLM p_Q p_K p_rest c) := hfderiv_c.fderiv
  have hJQ : J_Q = Matrix.of fun i a ↦ (fderiv ℝ rollout z₀ (inlQCLM p_Q p_K p_rest
      (EuclideanSpace.single a 1))).ofLp i := by
    ext i a
    have hdf : fderiv ℝ (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q =
        (fderiv ℝ rollout z₀).comp (inlQCLM p_Q p_K p_rest) :=
      (hdiff.hasFDerivAt.comp W_Q (hasFDerivAt_packQKRestParams_Q W_Q W_K θ_rest)).fderiv
    simp [J_Q, rolloutJacobianMat_apply, hdf]
  have hJK : J_K = Matrix.of fun i b ↦ (fderiv ℝ rollout z₀ (inlKCLM p_Q p_K p_rest
      (EuclideanSpace.single b 1))).ofLp i := by
    ext i b
    have hdf : fderiv ℝ (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K =
        (fderiv ℝ rollout z₀).comp (inlKCLM p_Q p_K p_rest) :=
      (hdiff.hasFDerivAt.comp W_K (hasFDerivAt_packQKRestParams_K W_Q W_K θ_rest)).fderiv
    simp [J_K, rolloutJacobianMat_apply, hdf]
  have hJrest : J_rest = Matrix.of fun i k ↦ (fderiv ℝ rollout z₀ (inrRestCLM p_Q p_K p_rest
      (EuclideanSpace.single k 1))).ofLp i := by
    ext i k
    have hdf : fderiv ℝ (fun w ↦ rollout (packQKRestParams W_Q W_K w)) θ_rest =
        (fderiv ℝ rollout z₀).comp (inrRestCLM p_Q p_K p_rest) :=
      (hdiff.hasFDerivAt.comp θ_rest (hasFDerivAt_packQKRestParams_rest W_Q W_K θ_rest)).fderiv
    simp [J_rest, rolloutJacobianMat_apply, hdf]
  have hscale_Q : ∀ a : Fin p_Q,
      paramInvScaleCLM p_Q p_K p_rest c (inlQCLM p_Q p_K p_rest (EuclideanSpace.single a 1)) =
        c⁻¹ • inlQCLM p_Q p_K p_rest (EuclideanSpace.single a 1) := by
    intro a; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · rw [paramInvScaleCLM_apply_Q]; simp [inlQCLM, packQKRestParams_def]
      · rw [paramInvScaleCLM_apply_K]; simp [inlQCLM, packQKRestParams_def]
    · rw [paramInvScaleCLM_apply_rest]; simp [inlQCLM, packQKRestParams_def]
  have hscale_K : ∀ b : Fin p_K,
      paramInvScaleCLM p_Q p_K p_rest c (inlKCLM p_Q p_K p_rest (EuclideanSpace.single b 1)) =
        c • inlKCLM p_Q p_K p_rest (EuclideanSpace.single b 1) := by
    intro b; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · rw [paramInvScaleCLM_apply_Q]; simp [inlKCLM, packQKRestParams_def]
      · rw [paramInvScaleCLM_apply_K]; simp [inlKCLM, packQKRestParams_def]
    · rw [paramInvScaleCLM_apply_rest]; simp [inlKCLM, packQKRestParams_def]
  have hscale_rest : ∀ k : Fin p_rest,
      paramInvScaleCLM p_Q p_K p_rest c (inrRestCLM p_Q p_K p_rest (EuclideanSpace.single k 1)) =
        inrRestCLM p_Q p_K p_rest (EuclideanSpace.single k 1) := by
    intro k; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun r ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · rw [paramInvScaleCLM_apply_Q]; simp [inrRestCLM, packQKRestParams_def]
      · rw [paramInvScaleCLM_apply_K]; simp [inrRestCLM, packQKRestParams_def]
    · rw [paramInvScaleCLM_apply_rest]
  have hJQc : J_Qc = c⁻¹ • J_Q := by
    ext i a
    have hdf : fderiv ℝ (fun u ↦ rollout (packQKRestParams u (c⁻¹ • W_K) θ_rest)) (c • W_Q) =
        ((fderiv ℝ rollout z₀).comp (paramInvScaleCLM p_Q p_K p_rest c)).comp
          (inlQCLM p_Q p_K p_rest) :=
      (hfderiv_c.comp (c • W_Q)
        (hasFDerivAt_packQKRestParams_Q (c • W_Q) (c⁻¹ • W_K) θ_rest)).fderiv
    simp only [J_Qc, rolloutJacobianMat_apply, hdf, ContinuousLinearMap.comp_apply,
      hscale_Q, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hJQ,
      Matrix.smul_apply, Matrix.of_apply]
  have hJKc : J_Kc = c • J_K := by
    ext i b
    have hdf : fderiv ℝ (fun v ↦ rollout (packQKRestParams (c • W_Q) v θ_rest)) (c⁻¹ • W_K) =
        ((fderiv ℝ rollout z₀).comp (paramInvScaleCLM p_Q p_K p_rest c)).comp
          (inlKCLM p_Q p_K p_rest) :=
      (hfderiv_c.comp (c⁻¹ • W_K)
        (hasFDerivAt_packQKRestParams_K (c • W_Q) (c⁻¹ • W_K) θ_rest)).fderiv
    simp only [J_Kc, rolloutJacobianMat_apply, hdf, ContinuousLinearMap.comp_apply,
      hscale_K, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hJK,
      Matrix.smul_apply, Matrix.of_apply]
  have hJrestc : J_restc = J_rest := by
    ext i k
    have hdf : fderiv ℝ (fun w ↦ rollout (packQKRestParams (c • W_Q) (c⁻¹ • W_K) w)) θ_rest =
        ((fderiv ℝ rollout z₀).comp (paramInvScaleCLM p_Q p_K p_rest c)).comp
          (inrRestCLM p_Q p_K p_rest) :=
      (hfderiv_c.comp θ_rest
        (hasFDerivAt_packQKRestParams_rest (c • W_Q) (c⁻¹ • W_K) θ_rest)).fderiv
    simp only [J_restc, rolloutJacobianMat_apply, hdf, ContinuousLinearMap.comp_apply,
      hscale_rest, hJrest, Matrix.of_apply]
  refine ⟨hJQc, hJKc, hJrestc, ?_⟩
  ext i₁ i₂
  rw [inducedKernelMat_apply, Fin.sum_univ_add, Fin.sum_univ_add]
  have hsingle_Q : ∀ a : Fin p_Q,
      EuclideanSpace.single (Fin.castAdd p_rest (Fin.castAdd p_K a)) (1 : ℝ) =
        inlQCLM p_Q p_K p_rest (EuclideanSpace.single a 1) := by
    intro a; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · simp [EuclideanSpace.single, Pi.single_apply, inlQCLM, packQKRestParams_def, Fin.ext_iff]
      · simp [EuclideanSpace.single, inlQCLM, packQKRestParams_def, Fin.ext_iff]
        omega
    · simp [EuclideanSpace.single, inlQCLM, packQKRestParams_def, Fin.ext_iff]
      omega
  have hsingle_K : ∀ b : Fin p_K,
      EuclideanSpace.single (Fin.castAdd p_rest (Fin.natAdd p_Q b)) (1 : ℝ) =
        inlKCLM p_Q p_K p_rest (EuclideanSpace.single b 1) := by
    intro b; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · simp [EuclideanSpace.single, inlKCLM, packQKRestParams_def, Fin.ext_iff]
        omega
      · simp [EuclideanSpace.single, Pi.single_apply, inlKCLM, packQKRestParams_def, Fin.ext_iff]
    · simp [EuclideanSpace.single, inlKCLM, packQKRestParams_def, Fin.ext_iff]
      omega
  have hsingle_rest : ∀ k : Fin p_rest,
      EuclideanSpace.single (Fin.natAdd (p_Q + p_K) k) (1 : ℝ) =
        inrRestCLM p_Q p_K p_rest (EuclideanSpace.single k 1) := by
    intro k; apply WithLp.ofLp_injective; ext idx
    refine Fin.addCases (fun ij ↦ ?_) (fun r ↦ ?_) idx
    · refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) ij
      · simp [EuclideanSpace.single, inrRestCLM, packQKRestParams_def, Fin.ext_iff]
        omega
      · simp [EuclideanSpace.single, inrRestCLM, packQKRestParams_def, Fin.ext_iff]
        omega
    · simp [EuclideanSpace.single, Pi.single_apply, inrRestCLM, packQKRestParams_def, Fin.ext_iff]
  have hcol_Q : ∀ (i : Fin n) (a : Fin p_Q),
      rolloutJacobianMat rollout zc i (Fin.castAdd p_rest (Fin.castAdd p_K a)) =
        c⁻¹ * J_Q i a := by
    intro i a
    simp only [rolloutJacobianMat_apply, hsingle_Q, hfderiv_c_eq, ContinuousLinearMap.comp_apply,
      hscale_Q, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hJQ, Matrix.of_apply]
  have hcol_K : ∀ (i : Fin n) (b : Fin p_K),
      rolloutJacobianMat rollout zc i (Fin.castAdd p_rest (Fin.natAdd p_Q b)) =
        c * J_K i b := by
    intro i b
    simp only [rolloutJacobianMat_apply, hsingle_K, hfderiv_c_eq, ContinuousLinearMap.comp_apply,
      hscale_K, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hJK, Matrix.of_apply]
  have hcol_rest : ∀ (i : Fin n) (k : Fin p_rest),
      rolloutJacobianMat rollout zc i (Fin.natAdd (p_Q + p_K) k) = J_rest i k := by
    intro i k
    simp only [rolloutJacobianMat_apply, hsingle_rest, hfderiv_c_eq, ContinuousLinearMap.comp_apply,
      hscale_rest, hJrest, Matrix.of_apply]
  have hterm_Q : ∑ a : Fin p_Q,
      rolloutJacobianMat rollout zc i₁ (Fin.castAdd p_rest (Fin.castAdd p_K a)) *
      rolloutJacobianMat rollout zc i₂ (Fin.castAdd p_rest (Fin.castAdd p_K a)) =
      ((c⁻¹ ^ 2) • inducedKernelMat J_Q) i₁ i₂ := by
    simp only [hcol_Q, Matrix.smul_apply, inducedKernelMat_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hterm_K : ∑ b : Fin p_K,
      rolloutJacobianMat rollout zc i₁ (Fin.castAdd p_rest (Fin.natAdd p_Q b)) *
      rolloutJacobianMat rollout zc i₂ (Fin.castAdd p_rest (Fin.natAdd p_Q b)) =
      ((c ^ 2) • inducedKernelMat J_K) i₁ i₂ := by
    simp only [hcol_K, Matrix.smul_apply, inducedKernelMat_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hterm_rest : ∑ k : Fin p_rest,
      rolloutJacobianMat rollout zc i₁ (Fin.natAdd (p_Q + p_K) k) *
      rolloutJacobianMat rollout zc i₂ (Fin.natAdd (p_Q + p_K) k) =
      inducedKernelMat J_rest i₁ i₂ := by
    simp only [hcol_rest, inducedKernelMat_apply]
  rw [hterm_Q, hterm_K, hterm_rest]
  simp only [Matrix.add_apply]
  ring

/-- **Theorem 3, Part 2b**:
If $J_Q \neq 0 \lor J_K \neq 0$, then there exists $c > 0$
with $c \neq 1$ (specifically $c = 2$ or $c = 3$) such that $K_{\theta^{(c)}} \neq K_\theta$. -/
theorem exists_rescale_inducedKernelMat_ne {p_Q p_K p_rest n : ℕ}
    {rollout : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) → EuclideanSpace ℝ (Fin n)}
    (hinv : ∀ (c : ℝ), 0 < c →
      ∀ (W_Q : EuclideanSpace ℝ (Fin p_Q)) (W_K : EuclideanSpace ℝ (Fin p_K))
        (θ_rest : EuclideanSpace ℝ (Fin p_rest)),
        rollout (rescaleQKRestParams c W_Q W_K θ_rest) =
          rollout (packQKRestParams W_Q W_K θ_rest))
    {W_Q : EuclideanSpace ℝ (Fin p_Q)} {W_K : EuclideanSpace ℝ (Fin p_K)}
    {θ_rest : EuclideanSpace ℝ (Fin p_rest)}
    (hdiff : DifferentiableAt ℝ rollout (packQKRestParams W_Q W_K θ_rest))
    (hnondeg :
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q ≠ 0 ∨
      rolloutJacobianMat (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c ≠ 1 ∧
      inducedKernelMat (rolloutJacobianMat rollout (rescaleQKRestParams c W_Q W_K θ_rest)) ≠
        inducedKernelMat (rolloutJacobianMat rollout (packQKRestParams W_Q W_K θ_rest)) := by
  by_contra hall
  push Not at hall
  have h1 := (inducedKernelMat_rescale_decomp hinv hdiff zero_lt_one).2.2.2
  simp only [rescaleQKRestParams_def, one_smul, inv_one, one_pow] at h1
  have h2 := hall 2 (by norm_num) (by norm_num)
  have h3 := hall 3 (by norm_num) (by norm_num)
  rw [(inducedKernelMat_rescale_decomp hinv hdiff (by norm_num : (0 : ℝ) < 2)).2.2.2, h1] at h2
  rw [(inducedKernelMat_rescale_decomp hinv hdiff (by norm_num : (0 : ℝ) < 3)).2.2.2, h1] at h3
  set A := inducedKernelMat
    (rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q)
  set B := inducedKernelMat
    (rolloutJacobianMat (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K)
  have hB : B = 0 := by
    ext i j
    have hij2 := congrFun (congrFun h2 i) j
    have hij3 := congrFun (congrFun h3 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij2 hij3
    norm_num at hij2 hij3
    simp only [Matrix.zero_apply]
    linarith
  have hA : A = 0 := by
    ext i j
    have hij2 := congrFun (congrFun h2 i) j
    have hBij : B i j = 0 := by simp [hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hBij] at hij2
    norm_num at hij2
    simp only [Matrix.zero_apply]
    linarith
  have hJQ0 := (inducedKernelMat_eq_zero_iff _).mp hA
  have hJK0 := (inducedKernelMat_eq_zero_iff _).mp hB
  rcases hnondeg with hQ | hK
  · exact hQ hJQ0
  · exact hK hJK0

end QKBlockPacking

end Papers.arxiv_2610_02528
