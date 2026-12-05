module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280v2, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/
public import Papers.arxiv_2603_08280.Pgl21Embedding
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# $\mathfrak{pgl}(2|1)$-Singular Vectors and Gordan-Rankin-Cohen Star Products

Formalization of Sections 3.5–3.6 (`\label{Sres}`, eqs. `\eqref{Singfn_2}`–`\eqref{A111}`,
`Theorem \ref{ThMain}`) of V. Bovdi and D. Leites, *Gordan-Rankin-Cohen operators on the spaces of
weighted densities in superdimension $1\vert 1$* (`arXiv:2603.08280v2`), proved under standard
Lean axioms:
1. Induced module $I(V^{0;\mu})$, Koszul tensor actions of $X_+$, $s_\xi$, and $s_x = [X_+, s_\xi]$,
   and degree-$(-n)$ parameterization `degNEmbed` (`\label{Sres}`, `\eqref{Singfn_2}`).
2. Bidiagonal linear solver (`\eqref{sol1}`, `\eqref{sol2}`, `\eqref{solCase2}`): explicit
   spanning solutions, linear independence, nonvanishing, and dimension formulas.
3. Subspaces `(A)`, `(D)`, `(BC)` and `Theorem \ref{ThMain}` (`\eqref{CaseD}`–`\eqref{eqs}`):
   superdimension classification and explicit spanning generator theorems.
4. Associative star-product open problem (`\eqref{A111}`): concrete even and odd `pgl(2|1)` GRC
   bidifferential operators on `DividedPowerGrassmann R 1 1`, degree vanishing bounds, locally
   finite graded star products on `VectDensityDirectSum R = ⨁_w F_w`, and zero-order associativity.
-/
namespace Papers.arxiv_2603_08280
open Superalgebra LieSuperalgebra
open scoped TensorProduct
public section
/-! ### Section 3.5: Induced module $I(V^{0;\mu})$ and degree-$(-n)$ space -/
section InducedModule
/-- Commutator derivation of the `X_+`- and `s_ξ`-actions on `∂^k v` and `∂^k δ v` from the Witt
brackets and highest-weight conditions `X_+ v = X_- v = s_ξ v = 0`, `H_1 v = (μ / 2) • v`. -/
theorem induced_module_actions_from_brackets {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (dX dXi xM h1 xP sXiOp : M →ₗ[R] M) (halfMu : R) (v : M)
    (h_xP_dX : ∀ m, xP (dX m) = dX (xP m) - dXi m) (h_xP_dXi : ∀ m, xP (dXi m) = -dXi (xP m))
    (h_sXi_dX : ∀ m, sXiOp (dX m) = dX (sXiOp m) - xM m)
    (h_sXi_dXi : ∀ m, sXiOp (dXi m) = h1 m - dXi (sXiOp m))
    (h_xM_dX : ∀ m, xM (dX m) = dX (xM m)) (h_xM_dXi : ∀ m, xM (dXi m) = dX m - dXi (xM m))
    (h_dX_dXi : ∀ m, dX (dXi m) = dXi (dX m)) (h_dXi_dXi : ∀ m, dXi (dXi m) = 0)
    (hxPv : xP v = 0) (hxMv : xM v = 0) (hsXiv : sXiOp v = 0) (hh1v : h1 v = halfMu • v) :
    (∀ k : ℕ, xP ((dX ^ k) v) = -((k : R) • (dX ^ (k - 1)) (dXi v))) ∧
    (∀ k : ℕ, xP ((dX ^ k) (dXi v)) = 0) ∧ (∀ k : ℕ, sXiOp ((dX ^ k) v) = 0) ∧
    (∀ k : ℕ, sXiOp ((dX ^ k) (dXi v)) = (-(k : R) + halfMu) • (dX ^ k) v) := by
  have hdXi_dXk : ∀ k : ℕ, dXi ((dX ^ k) v) = (dX ^ k) (dXi v) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← h_dX_dXi, ih, ← mul_apply_eq_comp, ← pow_succ']
  have hxMdX : ∀ k : ℕ, xM ((dX ^ k) v) = 0 := fun k ↦ by
    induction k with | zero => exact hxMv | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, h_xM_dX, ih, map_zero]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with | zero => simp [hxPv] | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, h_xP_dX, ih, map_neg, map_smul, Nat.add_sub_cancel]
      cases k with | zero => simp | succ k =>
        rw [Nat.add_sub_cancel, ← mul_apply_eq_comp, ← pow_succ', hdXi_dXk, Nat.cast_add,
          Nat.cast_one]; module
  · induction k with | zero => simp [h_xP_dXi, hxPv] | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, h_xP_dX, ih, map_zero, zero_sub, ← hdXi_dXk, h_dXi_dXi,
        neg_zero]
  · induction k with | zero => exact hsXiv | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, h_sXi_dX, ih, hxMdX k, map_zero, sub_zero]
  · induction k with | zero => simp [h_sXi_dXi, hsXiv, hh1v] | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, h_sXi_dX, ih, map_smul, ← hdXi_dXk k, h_xM_dXi,
        hxMdX k, map_zero, sub_zero, sub_eq_add_neg, ← neg_one_smul R (dX ((dX ^ k) v)),
        ← add_smul, ← mul_apply_eq_comp, ← pow_succ', Nat.cast_add, Nat.cast_one]; congr 1; ring
/-- Action of `∂_x` on `I(V^{0;μ}) ≃ R[∂, δ] ⊗ V^{0;μ}` modeled on `Polynomial R × Polynomial R`. -/
noncomputable def indDelX (R : Type*) [CommRing R] :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p := (Polynomial.X * p.1, Polynomial.X * p.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' _ _ := Prod.ext (by simp) (by simp)
/-- Action of `∂_ξ` on `I(V^{0;μ}) ≃ R[∂, δ] ⊗ V^{0;μ}`. -/
noncomputable def indDelXi (R : Type*) [CommRing R] :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p := (0, p.1)
  map_add' _ _ := Prod.ext (by simp) rfl; map_smul' _ _ := Prod.ext (by simp) rfl
/-- Action of `X_-` on `I(V^{0;μ})`. -/
noncomputable def indXMinus (R : Type*) [CommRing R] :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p := (Polynomial.X * p.2, 0)
  map_add' _ _ := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' _ _ := Prod.ext (by simp) (by simp)
/-- Action of `H_1` on `I(V^{0;μ})`. -/
noncomputable def indH1 (R : Type*) [Field R] [NeZero (2 : R)] (mu : R) :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    (Polynomial.C (mu / two) * p.1 - Polynomial.X * Polynomial.derivative p.1,
     Polynomial.C (mu / two) * p.2 - Polynomial.X * Polynomial.derivative p.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]; ring) (by simp [mul_add]; ring)
  map_smul' _ _ := Prod.ext
    (by simp [Algebra.smul_def, mul_sub]; ring) (by simp [Algebra.smul_def, mul_sub]; ring)
/-- Action of `X_+` on `I(V^{0;μ})`: `X_+(p(∂)v + q(∂)δv) = -p'(∂)δv`. -/
noncomputable def indXPlus (R : Type*) [CommRing R] :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p := (0, -Polynomial.derivative p.1)
  map_add' _ _ := Prod.ext (by simp) (by simp; ring)
  map_smul' _ _ := Prod.ext (by simp) (by simp [smul_neg])
/-- Action of `s_ξ` on `I(V^{0;μ})`: `s_ξ(p(∂)v + q(∂)δv) = ((μ/2) q(∂) - ∂ q'(∂))v`. -/
noncomputable def indSXi (R : Type*) [Field R] [NeZero (2 : R)] (mu : R) :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    (Polynomial.C (mu / two) * p.2 - Polynomial.X * Polynomial.derivative p.2, 0)
  map_add' _ _ := Prod.ext (by simp [mul_add]; ring) (by simp)
  map_smul' _ _ := Prod.ext (by simp [Algebra.smul_def, mul_sub]; ring) (by simp)
/-- Action of `s_x = [X_+, s_ξ]` on `I(V^{0;μ})`. -/
noncomputable def indSX (R : Type*) [Field R] [NeZero (2 : R)] (mu : R) :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) :=
  supercommutator 1 1 (indXPlus R) (indSXi R mu)
/-- Even basis element `∂^k v` of `I(V^{0;μ})`. -/
noncomputable def indEvenMonomial (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R × Polynomial R := (Polynomial.monomial k 1, 0)
/-- Odd basis element `∂^k δ v` of `I(V^{0;μ})`. -/
noncomputable def indOddMonomial (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R × Polynomial R := (0, Polynomial.monomial k 1)
/-- Parity-sign involution `(p, q) ↦ (p, -q)` on `I(V^{0;μ})`. -/
noncomputable def vectIndParitySign (R : Type*) [CommRing R] :
    (Polynomial R × Polynomial R) →ₗ[R] (Polynomial R × Polynomial R) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := Prod.ext rfl (neg_add _ _); map_smul' _ _ := Prod.ext rfl (by simp [smul_neg])
/-- Monomial actions of `X_+` and `s_ξ` on `I(V^{0;μ})` verified via the Witt commutator laws. -/
theorem ind_monomial_actions {R : Type*} [Field R] [NeZero (2 : R)] (mu : R) :
    (∀ k : ℕ, indXPlus R (indEvenMonomial R k) = -((k : R) • indOddMonomial R (k - 1))) ∧
    (∀ k : ℕ, indXPlus R (indOddMonomial R k) = 0) ∧
    (∀ k : ℕ, indSXi R mu (indEvenMonomial R k) = 0) ∧
    (∀ k : ℕ, indSXi R mu (indOddMonomial R k) = (-(k : R) + mu / 2) • indEvenMonomial R k) := by
  have hpow : ∀ k : ℕ, (indDelX R ^ k) (indEvenMonomial R 0) = indEvenMonomial R k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, indDelX]
      exact Prod.ext (by simp [indEvenMonomial, Polynomial.X_mul_monomial])
        (by simp [indEvenMonomial])
  have hpow_odd : ∀ k : ℕ,
      (indDelX R ^ k) (indDelXi R (indEvenMonomial R 0)) = indOddMonomial R k := fun k ↦ by
    induction k with | zero => simp [indDelXi, indEvenMonomial, indOddMonomial] | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, indDelX]
      exact Prod.ext (by simp [indOddMonomial])
        (by simp [indOddMonomial, Polynomial.X_mul_monomial])
  have hres := induced_module_actions_from_brackets (indDelX R) (indDelXi R) (indXMinus R)
    (indH1 R mu) (indXPlus R) (indSXi R mu) (mu / 2) (indEvenMonomial R 0)
    (fun _ ↦ Prod.ext (by simp [indXPlus, indDelX, indDelXi])
      (by simp [indXPlus, indDelX, indDelXi, Polynomial.derivative_mul]; ring))
    (fun _ ↦ by simp [indXPlus, indDelXi])
    (fun _ ↦ Prod.ext (by simp [indSXi, indDelX, indXMinus, Polynomial.derivative_mul]; ring)
      (by simp [indSXi, indDelX, indXMinus])) (fun _ ↦ by simp [indSXi, indDelXi, indH1])
    (fun _ ↦ Prod.ext (by simp [indXMinus, indDelX]) (by simp [indXMinus, indDelX]))
    (fun _ ↦ by simp [indXMinus, indDelXi, indDelX]) (fun _ ↦ by simp [indDelX, indDelXi])
    (fun _ ↦ rfl) (Prod.ext rfl (by simp [indXPlus, indEvenMonomial]))
    (by simp [indXMinus, indEvenMonomial]) (by simp [indSXi, indEvenMonomial])
    (by simp [indH1, indEvenMonomial, Algebra.smul_def])
  exact ⟨fun k ↦ by have h := hres.1 k; rwa [hpow k, hpow_odd (k - 1)] at h,
    fun k ↦ by have h := hres.2.1 k; rwa [hpow_odd k] at h,
    fun k ↦ by have h := hres.2.2.1 k; rwa [hpow k] at h,
    fun k ↦ by have h := hres.2.2.2 k; rwa [hpow_odd k, hpow k] at h⟩
/-- Action of `X_+` on the even basis element `∂^k v`. -/
@[simp] theorem indXPlus_evenMonomial {R : Type*} [CommRing R] (k : ℕ) :
    indXPlus R (indEvenMonomial R k) = -((k : R) • indOddMonomial R (k - 1)) := by
  cases k with
  | zero => simp [indXPlus, indEvenMonomial, indOddMonomial]
  | succ k =>
    refine Prod.ext (by simp [indXPlus, indEvenMonomial, indOddMonomial]) ?_
    simp [indXPlus, indEvenMonomial, indOddMonomial, Polynomial.smul_monomial]
/-- Action of `X_+` on the odd basis element `∂^k δ v`. -/
@[simp] theorem indXPlus_oddMonomial {R : Type*} [CommRing R] (k : ℕ) :
    indXPlus R (indOddMonomial R k) = 0 :=
  Prod.ext (by simp [indXPlus, indOddMonomial]) (by simp [indXPlus, indOddMonomial])
/-- Action of `s_ξ` on the even basis element `∂^k v`. -/
@[simp] theorem indSXi_evenMonomial {R : Type*} [Field R] [NeZero (2 : R)] (mu : R) (k : ℕ) :
    indSXi R mu (indEvenMonomial R k) = 0 := (ind_monomial_actions mu).2.2.1 k
/-- Action of `s_ξ` on the odd basis element `∂^k δ v`. -/
@[simp] theorem indSXi_oddMonomial {R : Type*} [Field R] [NeZero (2 : R)] (mu : R) (k : ℕ) :
    indSXi R mu (indOddMonomial R k) = (-(k : R) + mu / 2) • indEvenMonomial R k :=
  (ind_monomial_actions mu).2.2.2 k
/-! #### Koszul tensor-product action and degree-`(-n)` decomposition (`\eqref{Singfn_2}`) -/
/-- Koszul-signed `X_+`-action on `I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})`. -/
noncomputable def tensorXPlus (R : Type*) [CommRing R] :
    ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) →ₗ[R]
      ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) :=
  TensorProduct.map (indXPlus R) LinearMap.id + TensorProduct.map (vectIndParitySign R) (indXPlus R)
/-- Koszul-signed `s_ξ`-action on `I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})`. -/
noncomputable def tensorSXi (R : Type*) [Field R] [NeZero (2 : R)] (mu1 mu2 : R) :
    ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) →ₗ[R]
      ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) :=
  TensorProduct.map (indSXi R mu1) LinearMap.id +
    TensorProduct.map (vectIndParitySign R) (indSXi R mu2)
/-- Even tensor-product action of `s_x = [X_+, s_ξ]` on `I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})`. -/
noncomputable def tensorSX (R : Type*) [Field R] [NeZero (2 : R)] (mu1 mu2 : R) :
    ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) →ₗ[R]
      ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) :=
  TensorProduct.map (indSX R mu1) LinearMap.id + TensorProduct.map LinearMap.id (indSX R mu2)
/-- On `I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})`, the Koszul odd actions satisfy `[X_+, s_ξ] = s_x`. -/
theorem tensorSX_eq_supercommutator {R : Type*} [Field R] [NeZero (2 : R)] (mu1 mu2 : R) :
    tensorSX R mu1 mu2 = supercommutator 1 1 (tensorXPlus R) (tensorSXi R mu1 mu2) := by
  refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
  have hPP : vectIndParitySign R (vectIndParitySign R m₁) = m₁ := Prod.ext rfl (neg_neg _)
  have hPX : vectIndParitySign R (indXPlus R m₁) = -indXPlus R (vectIndParitySign R m₁) :=
    Prod.ext (by simp [vectIndParitySign, indXPlus]) (by simp [vectIndParitySign, indXPlus])
  have hPS : vectIndParitySign R (indSXi R mu1 m₁) = -indSXi R mu1 (vectIndParitySign R m₁) :=
    Prod.ext (by simp [vectIndParitySign, indSXi, mul_neg]; ring)
      (by simp [vectIndParitySign, indSXi])
  rw [Superalgebra.supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul,
    one_smul, sub_neg_eq_add]
  simp only [tensorSX, indSX, Superalgebra.supercommutator_linearMap_apply, koszulSign_one_one,
    Units.neg_smul, one_smul, sub_neg_eq_add, tensorXPlus, tensorSXi, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, TensorProduct.add_tmul,
    TensorProduct.tmul_add, hPP, hPX, hPS, TensorProduct.neg_tmul]; abel
private lemma vectIndParitySign_oddMonomial {R : Type*} [CommRing R] (k : ℕ) :
    vectIndParitySign R (indOddMonomial R k) = -indOddMonomial R k :=
  Prod.ext (by simp [vectIndParitySign, indOddMonomial])
    (by simp [vectIndParitySign, indOddMonomial])
private lemma tensorXPlus_even_tmul {R : Type*} [CommRing R] (k : ℕ)
    (m₂ : Polynomial R × Polynomial R) : tensorXPlus R (indEvenMonomial R k ⊗ₜ[R] m₂) =
      indXPlus R (indEvenMonomial R k) ⊗ₜ[R] m₂ + indEvenMonomial R k ⊗ₜ[R] indXPlus R m₂ := by
  simp [tensorXPlus, vectIndParitySign, indEvenMonomial]
private lemma tensorXPlus_odd_tmul {R : Type*} [CommRing R] (k : ℕ)
    (m₂ : Polynomial R × Polynomial R) : tensorXPlus R (indOddMonomial R k ⊗ₜ[R] m₂) =
      indXPlus R (indOddMonomial R k) ⊗ₜ[R] m₂ - indOddMonomial R k ⊗ₜ[R] indXPlus R m₂ := by
  simp [tensorXPlus, vectIndParitySign_oddMonomial, TensorProduct.neg_tmul, sub_eq_add_neg]
private lemma tensorSXi_even_tmul {R : Type*} [Field R] [NeZero (2 : R)] (mu1 mu2 : R) (k : ℕ)
    (m₂ : Polynomial R × Polynomial R) : tensorSXi R mu1 mu2 (indEvenMonomial R k ⊗ₜ[R] m₂) =
      indSXi R mu1 (indEvenMonomial R k) ⊗ₜ[R] m₂ + indEvenMonomial R k ⊗ₜ[R] indSXi R mu2 m₂ := by
  simp [tensorSXi, vectIndParitySign, indEvenMonomial]
private lemma tensorSXi_odd_tmul {R : Type*} [Field R] [NeZero (2 : R)] (mu1 mu2 : R) (k : ℕ)
    (m₂ : Polynomial R × Polynomial R) : tensorSXi R mu1 mu2 (indOddMonomial R k ⊗ₜ[R] m₂) =
      indSXi R mu1 (indOddMonomial R k) ⊗ₜ[R] m₂ - indOddMonomial R k ⊗ₜ[R] indSXi R mu2 m₂ := by
  simp [tensorSXi, vectIndParitySign_oddMonomial, TensorProduct.neg_tmul, sub_eq_add_neg]
/-- Coordinate space `(A, B, C, D)` parameterizing degree-`(-n)` vectors. -/
abbrev TensorDegData (n : ℕ) (R : Type*) :=
  (Fin (n + 1) → R) × (Fin n → R) × (Fin n → R) × (Fin (n - 1) → R)
/-- Embedding of `(A, B, C, D)` into `I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})`. -/
noncomputable def degNEmbed (R : Type*) [CommRing R] (n : ℕ) :
    TensorDegData n R →ₗ[R]
      ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) where
  toFun x :=
    (∑ k : Fin (n + 1), x.1 k • (indEvenMonomial R k.1 ⊗ₜ[R] indEvenMonomial R (n - k.1))) +
    (∑ k : Fin n, x.2.1 k • (indOddMonomial R k.1 ⊗ₜ[R] indEvenMonomial R (n - 1 - k.1))) +
    (∑ k : Fin n, x.2.2.1 k • (indEvenMonomial R k.1 ⊗ₜ[R] indOddMonomial R (n - 1 - k.1))) +
    (∑ k : Fin (n - 1), x.2.2.2 k • (indOddMonomial R k.1 ⊗ₜ[R] indOddMonomial R (n - 2 - k.1)))
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply, smul_add]
private noncomputable def polyCoeffForm (R : Type*) [CommRing R] (i j : ℕ) (a b : ZMod 2) :
    ((Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun q ↦ (if a = 0 then p.1.coeff i else p.2.coeff i) *
            (if b = 0 then q.1.coeff j else q.2.coeff j)
          map_add' := fun _ _ ↦ by split_ifs <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by split_ifs <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by split_ifs <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by split_ifs <;> simp [mul_assoc] }
/-- `degNEmbed R n` is injective on `TensorDegData n R`. -/
theorem degNEmbed_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (degNEmbed R n) := by
  rw [injective_iff_map_eq_zero]; intro ⟨A, B, C, D⟩ hx
  have hcoeff : ∀ {m : ℕ} (f : Fin m → R) (d : ℕ) (a b : ZMod 2),
      (∀ k : Fin m, polyCoeffForm R k.1 (d - k.1) a b (degNEmbed R n (A, B, C, D)) =
        ∑ r : Fin m, if r.1 = k.1 then if d - r.1 = d - k.1 then f r else 0 else 0) →
      f = 0 := fun f d a b hform ↦ funext fun k ↦ by
    have hk := hform k; rw [hx, map_zero, Finset.sum_eq_single k
      (fun r _ hr ↦ by simp [Fin.val_ne_of_ne hr]) (fun h ↦ absurd (Finset.mem_univ k) h)] at hk
    simpa using hk.symm
  have hA := hcoeff A n 0 0 fun _ ↦ by
    simp [degNEmbed, polyCoeffForm, indEvenMonomial, indOddMonomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
  have hB := hcoeff B (n - 1) 1 0 fun _ ↦ by
    simp [degNEmbed, polyCoeffForm, indEvenMonomial, indOddMonomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
  have hC := hcoeff C (n - 1) 0 1 fun _ ↦ by
    simp [degNEmbed, polyCoeffForm, indEvenMonomial, indOddMonomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
  have hD := hcoeff D (n - 2) 1 1 fun _ ↦ by
    simp [degNEmbed, polyCoeffForm, indEvenMonomial, indOddMonomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
  simp [hA, hB, hC, hD]
/-- Explicit coordinate action of `X_+` on degree-`(-n)` vectors `(A, B, C, D)`. -/
def tensorXPlusAction (R : Type*) [CommRing R] (n : ℕ) :
    TensorDegData n R →ₗ[R] TensorDegData n R where
  toFun x := (0, fun k ↦ -((k.1 + 1 : ℕ) : R) * x.1 k.succ,
    fun k ↦ -((n - k.1 : ℕ) : R) * x.1 k.castSucc,
    fun k ↦ ((n - 1 - k.1 : ℕ) : R) * x.2.1 ⟨k.1, by omega⟩ -
      ((k.1 + 1 : ℕ) : R) * x.2.2.1 ⟨k.1 + 1, by omega⟩)
  map_add' _ _ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply] <;> ring
  map_smul' _ _ := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring
/-- Explicit coordinate action of `s_ξ` on degree-`(-n)` vectors (`n ≥ 1`), mapping into
degree-`(-(n - 1))`. -/
noncomputable def tensorSXiAction (R : Type*) [Field R] [NeZero (2 : R)] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) :
    TensorDegData n R →ₗ[R] TensorDegData (n - 1) R where
  toFun x :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    (fun k ↦ (-(k.1 : R) + mu1 / two) * x.2.1 ⟨k.1, by omega⟩ +
      (-((n - 1 - k.1 : ℕ) : R) + mu2 / two) * x.2.2.1 ⟨k.1, by omega⟩,
     fun k ↦ -((-((n - 2 - k.1 : ℕ) : R) + mu2 / two) * x.2.2.2 ⟨k.1, by omega⟩),
     fun k ↦ (-(k.1 : R) + mu1 / two) * x.2.2.2 ⟨k.1, by omega⟩, 0)
  map_add' _ _ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply] <;> ring
  map_smul' _ _ := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring
/-- `tensorXPlusAction` intertwines `degNEmbed R n` with `tensorXPlus R`. -/
theorem tensorXPlus_degNEmbed {R : Type*} [CommRing R] (n : ℕ) (x : TensorDegData n R) :
    tensorXPlus R (degNEmbed R n x) = degNEmbed R n (tensorXPlusAction R n x) := by
  rcases x with ⟨A, B, C, D⟩; cases n with
  | zero => simp [degNEmbed, tensorXPlusAction, tensorXPlus_even_tmul]
  | succ m =>
    simp only [degNEmbed, tensorXPlusAction, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum,
      map_smul, tensorXPlus_even_tmul, tensorXPlus_odd_tmul, indXPlus_evenMonomial,
      indXPlus_oddMonomial, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_sub, smul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      mul_comm (A _), mul_comm (B _), mul_comm (C _), ← neg_smul, neg_mul, neg_neg,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero, add_assoc,
      Finset.sum_add_distrib]
    have hA1 : ∑ k : Fin (m + 2), (-((k.1 : ℕ) : R) * A k) •
        (indOddMonomial R (k.1 - 1) ⊗ₜ[R] indEvenMonomial R (m + 1 - k.1)) =
        ∑ k : Fin (m + 1), (-((k.1 + 1 : ℕ) : R) * A k.succ) •
          (indOddMonomial R k.1 ⊗ₜ[R] indEvenMonomial R (m + 1 - 1 - k.1)) := by
      rw [Fin.sum_univ_succ]; simp
    have hA2 : ∑ k : Fin (m + 2), (-((m + 1 - k.1 : ℕ) : R) * A k) •
        (indEvenMonomial R k.1 ⊗ₜ[R] indOddMonomial R (m + 1 - k.1 - 1)) =
        ∑ k : Fin (m + 1), (-((m + 1 - k.1 : ℕ) : R) * A k.castSucc) •
          (indEvenMonomial R k.1 ⊗ₜ[R] indOddMonomial R (m + 1 - 1 - k.1)) := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self,
        Nat.cast_zero, neg_zero, zero_mul, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show m + 1 - k.1 - 1 = m + 1 - 1 - k.1 by omega]
    have hB : ∑ k : Fin (m + 1), (((m + 1 - 1 - k.1 : ℕ) : R) * B k) •
        (indOddMonomial R k.1 ⊗ₜ[R] indOddMonomial R (m + 1 - 1 - k.1 - 1)) =
        ∑ k : Fin m, (((m + 1 - 1 - k.1 : ℕ) : R) * B ⟨k.1, by omega⟩) •
          (indOddMonomial R k.1 ⊗ₜ[R] indOddMonomial R (m + 1 - 2 - k.1)) := by
      rw [Fin.sum_univ_castSucc]; simp only [add_tsub_cancel_right, Fin.val_castSucc, Fin.is_le',
        Nat.cast_sub, Fin.val_last, tsub_self, Nat.cast_zero, zero_mul, zero_tsub, zero_smul,
        add_zero, Nat.reduceSubDiff]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show m - k.1 - 1 = m - 1 - k.1 by omega]; rfl
    have hC : ∑ k : Fin (m + 1), (-((k.1 : ℕ) : R) * C k) •
        (indOddMonomial R (k.1 - 1) ⊗ₜ[R] indOddMonomial R (m + 1 - 1 - k.1)) =
        ∑ k : Fin m, (-(((k.1 + 1 : ℕ) : R) * C ⟨k.1 + 1, by omega⟩)) •
          (indOddMonomial R k.1 ⊗ₜ[R] indOddMonomial R (m + 1 - 2 - k.1)) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, neg_zero, zero_mul,
        zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show m - (k.1 + 1) = m + 1 - 2 - k.1 by omega, neg_mul]; rfl
    simp only [neg_mul] at hA1 hA2 hB hC; rw [hA1, hA2, hB, hC]; congr 2
    simp only [neg_zero, smul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_eq_add_neg, add_smul]
/-- `tensorSXiAction` intertwines `degNEmbed R n` with `tensorSXi R`. -/
theorem tensorSXi_degNEmbed {R : Type*} [Field R] [NeZero (2 : R)] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) (x : TensorDegData n R) : tensorSXi R mu1 mu2 (degNEmbed R n x) =
      degNEmbed R (n - 1) (tensorSXiAction R hn mu1 mu2 x) := by
  rcases x with ⟨A, B, C, D⟩
  have hbij : ∀ (f : Fin n → (Polynomial R × Polynomial R) ⊗[R] (Polynomial R × Polynomial R)),
      (∑ k : Fin n, f k) = ∑ k : Fin ((n - 1) + 1), f ⟨k.1, by omega⟩ := fun f ↦
    Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl
  simp only [degNEmbed, tensorSXiAction, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, map_add,
    map_sum, map_smul, tensorSXi_even_tmul, tensorSXi_odd_tmul, indSXi_evenMonomial,
    indSXi_oddMonomial,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, smul_sub, smul_zero, sub_zero,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm (B _),
    mul_comm (C _), mul_comm (D _), Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [hbij (fun k ↦ ((-(k.1 : R) + mu1 / 2) * B k) •
        (indEvenMonomial R k.1 ⊗ₜ[R] indEvenMonomial R (n - 1 - k.1))),
      hbij (fun k ↦ ((-((n - 1 - k.1 : ℕ) : R) + mu2 / 2) * C k) •
        (indEvenMonomial R k.1 ⊗ₜ[R] indEvenMonomial R (n - 1 - k.1))),
      ← Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_eq_add_neg, add_assoc]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ ↦
    (add_smul ((-(k.1 : R) + mu1 / 2) * B _) ((-((n - 1 - k.1 : ℕ) : R) + mu2 / 2) * C _) _).symm)
    ?_
  rw [add_comm, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← neg_smul, show n - 1 - 1 - k.1 = n - 2 - k.1 by omega]
/-- Coordinate mask submodule of degree-`(-n)` tensors `(A, B, C, D)`. -/
def degNMaskSubmodule (R : Type*) [CommRing R] (n : ℕ) (pA pB pC pD : Bool) :
    Submodule R (TensorDegData n R) where
  carrier := {x | (pA → x.1 = 0) ∧ (pB → x.2.1 = 0) ∧ (pC → x.2.2.1 = 0) ∧ (pD → x.2.2.2 = 0)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' a b := ⟨fun h ↦ by simp [a.1 h, b.1 h], fun h ↦ by simp [a.2.1 h, b.2.1 h],
    fun h ↦ by simp [a.2.2.1 h, b.2.2.1 h], fun h ↦ by simp [a.2.2.2 h, b.2.2.2 h]⟩
  smul_mem' _ _ x := ⟨fun h ↦ by simp [x.1 h], fun h ↦ by simp [x.2.1 h],
    fun h ↦ by simp [x.2.2.1 h], fun h ↦ by simp [x.2.2.2 h]⟩
/-- Subspace `(A)` of degree-`(-n)` vectors `(A, 0, 0, 0)`. -/
def subspaceA (R : Type*) [CommRing R] (n : ℕ) : Submodule R (TensorDegData n R) :=
  degNMaskSubmodule R n false true true true
/-- Subspace `(D)` of degree-`(-n)` vectors `(0, 0, 0, D)`. -/
def subspaceD (R : Type*) [CommRing R] (n : ℕ) : Submodule R (TensorDegData n R) :=
  degNMaskSubmodule R n true true true false
/-- Odd subspace `(BC)` of degree-`(-n)` vectors `(0, B, C, 0)`. -/
def oddDegNSubmodule (R : Type*) [CommRing R] (n : ℕ) : Submodule R (TensorDegData n R) :=
  degNMaskSubmodule R n true false false true
/-- Even subspace `(A) ⊕ (D)` of degree-`(-n)` vectors `(A, 0, 0, D)`. -/
def evenDegNSubmodule (R : Type*) [CommRing R] (n : ℕ) : Submodule R (TensorDegData n R) :=
  degNMaskSubmodule R n false true true false
/-- Full space of `pgl(2|1)`-singular vectors at degree `-n`: `ker X_+ ∩ ker s_ξ`. -/
noncomputable def pgl21SingularSubmodule (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ)
    (mu1 mu2 : R) : Submodule R (TensorDegData n R) :=
  if hn : 1 ≤ n then
    LinearMap.ker (tensorXPlusAction R n) ⊓ LinearMap.ker (tensorSXiAction R hn mu1 mu2)
  else LinearMap.ker (tensorXPlusAction R n)
/-- Every singular vector `x ∈ pgl21SingularSubmodule R n mu1 mu2` (`1 ≤ n`) is annihilated in
`I(V^{0;μ₁}) ⊗_R I(V^{0;μ₂})` by `X_+`, `s_ξ`, and `s_x = [X_+, s_ξ]`. -/
theorem tensorSX_degNEmbed_eq_zero_of_mem_singular {R : Type*} [Field R] [NeZero (2 : R)]
    {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R} {x : TensorDegData n R} (hx : x ∈ pgl21SingularSubmodule R n mu1 mu2) :
    tensorXPlus R (degNEmbed R n x) = 0 ∧ tensorSXi R mu1 mu2 (degNEmbed R n x) = 0 ∧
      tensorSX R mu1 mu2 (degNEmbed R n x) = 0 := by
  simp only [pgl21SingularSubmodule, dite_eq_left hn, Submodule.mem_inf, LinearMap.mem_ker] at hx
  have hXp : tensorXPlus R (degNEmbed R n x) = 0 := by rw [tensorXPlus_degNEmbed, hx.1, map_zero]
  have hsXi : tensorSXi R mu1 mu2 (degNEmbed R n x) = 0 := by
    rw [tensorSXi_degNEmbed hn, hx.2, map_zero]
  refine ⟨hXp, hsXi, ?_⟩; rw [tensorSX_eq_supercommutator,
    Superalgebra.supercommutator_linearMap_apply, hXp, hsXi, map_zero, map_zero, smul_zero,
    sub_zero]
/-- Even `pgl(2|1)`-singular vectors at degree `-n`. -/
noncomputable def evenSingularSubspace (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ)
    (mu1 mu2 : R) :
    Submodule R (TensorDegData n R) := evenDegNSubmodule R n ⊓ pgl21SingularSubmodule R n mu1 mu2
/-- Odd `pgl(2|1)`-singular vectors at degree `-n`. -/
noncomputable def oddSingularSubspace (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ)
    (mu1 mu2 : R) :
    Submodule R (TensorDegData n R) := oddDegNSubmodule R n ⊓ pgl21SingularSubmodule R n mu1 mu2
/-- Singular vectors in subspace `(A)`. -/
noncomputable def singSubspaceA (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (mu1 mu2 : R) :
    Submodule R (TensorDegData n R) := subspaceA R n ⊓ pgl21SingularSubmodule R n mu1 mu2
/-- Singular vectors in subspace `(D)`. -/
noncomputable def singSubspaceD (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (mu1 mu2 : R) :
    Submodule R (TensorDegData n R) := subspaceD R n ⊓ pgl21SingularSubmodule R n mu1 mu2
/-- Singular vectors in subspace `(BC)`. -/
noncomputable def singSubspaceBC (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (mu1 mu2 : R) :
    Submodule R (TensorDegData n R) := oddDegNSubmodule R n ⊓ pgl21SingularSubmodule R n mu1 mu2
/-- Decomposition of the even singular vector space into `singSubspaceA ⊔ singSubspaceD`. -/
theorem evenSingularSubspace_eq_sup {R : Type*} [Field R] [NeZero (2 : R)] (n : ℕ)
    (mu1 mu2 : R) :
    evenSingularSubspace R n mu1 mu2 = singSubspaceA R n mu1 mu2 ⊔ singSubspaceD R n mu1 mu2 := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ fun _ h ↦ ⟨by simp, h.2.1, h.2.2.1, by simp⟩)
    (inf_le_inf_right _ fun _ h ↦ ⟨by simp, h.2.1, h.2.2.1, by simp⟩))
  rintro ⟨A, B, C, D⟩ ⟨⟨_, hB, hC, _⟩, hsing⟩
  have hB0 : B = 0 := hB rfl; have hC0 : C = 0 := hC rfl; subst hB0; subst hC0
  have hsplit : (A, (0 : Fin n → R), (0 : Fin n → R), (0 : Fin (n - 1) → R)) ∈
      pgl21SingularSubmodule R n mu1 mu2 ∧ (0, 0, 0, D) ∈ pgl21SingularSubmodule R n mu1 mu2 := by
    by_cases hn : 1 ≤ n
    · simp only [pgl21SingularSubmodule, dite_eq_left hn, Submodule.mem_inf,
        LinearMap.mem_ker] at hsing ⊢
      exact ⟨⟨hsing.1, by ext i <;> simp [tensorSXiAction]⟩,
        ⟨by ext i <;> simp [tensorXPlusAction], hsing.2⟩⟩
    · simp only [pgl21SingularSubmodule, dite_eq_right hn, LinearMap.mem_ker] at hsing ⊢
      exact ⟨hsing, by ext i <;> simp [tensorXPlusAction]⟩
  exact Submodule.mem_sup.mpr ⟨(A, 0, 0, 0),
    ⟨⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, hsplit.1⟩, (0, 0, 0, D),
    ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, by simp⟩, hsplit.2⟩, by ext <;> simp⟩
/-- Disjointness of `singSubspaceA` and `singSubspaceD`. -/
theorem disjoint_singSubspaceA_singSubspaceD {R : Type*} [Field R] [NeZero (2 : R)] (n : ℕ)
    (mu1 mu2 : R) :
    Disjoint (singSubspaceA R n mu1 mu2) (singSubspaceD R n mu1 mu2) :=
  Submodule.disjoint_def.mpr fun _ hxA hxD ↦ by
    ext <;> simp [hxD.1.1 rfl, hxA.1.2.1 rfl, hxA.1.2.2.1 rfl, hxA.1.2.2.2 rfl]
end InducedModule
/-! ### Section 3.5: Bidiagonal solver (`\eqref{sol1}`, `\eqref{sol2}`, `\eqref{solCase2}`) -/
section BidiagonalSolver
/-- Solution space of `A_i b_i + B_i b_{i+1} = 0` (`i = 0, ..., n - 1`). -/
def bidiagonalSolSubmodule (R : Type*) [CommRing R] (n : ℕ) (A B : Fin n → R) :
    Submodule R (Fin (n + 1) → R) where
  carrier := {b | ∀ i : Fin n, A i * b (Fin.castSucc i) + B i * b (Fin.succ i) = 0}
  zero_mem' _ := by simp
  add_mem' {a b} h₁ h₂ i := by
    change A i * (a i.castSucc + b i.castSucc) + B i * (a i.succ + b i.succ) = 0
    linear_combination h₁ i + h₂ i
  smul_mem' c {b} h i := by
    change A i * (c • b i.castSucc) + B i * (c • b i.succ) = 0
    simp only [smul_eq_mul]; linear_combination c * h i
/-- Case 1 first basis solution supported on `m ≤ i`. -/
def bidiagonalSol1 {R : Type*} [CommRing R] (n : ℕ) (A B : Fin n → R) (i : Fin n)
    (m : Fin (n + 1)) : R :=
  if m.1 ≤ i.1 then ((-1 : R) ^ m.1) * (∏ k : Fin n, if k.1 < m.1 then A k else 1) *
    (∏ k : Fin n, if m.1 ≤ k.1 ∧ k.1 < i.1 then B k else 1) else 0
/-- Case 1 second basis solution supported on `m > j`. -/
def bidiagonalSol2 {R : Type*} [CommRing R] (n : ℕ) (A B : Fin n → R) (j : Fin n)
    (m : Fin (n + 1)) : R :=
  if j.1 < m.1 then ((-1 : R) ^ m.1) * (∏ k : Fin n, if j.1 + 1 ≤ k.1 ∧ k.1 < m.1 then A k else 1) *
    (∏ k : Fin n, if m.1 ≤ k.1 then B k else 1) else 0
/-- Case 2 basis solution for the bidiagonal homogeneous system. -/
def bidiagonalSolCase2 {R : Type*} [CommRing R] (n : ℕ) (A B : Fin n → R) (m : Fin (n + 1)) : R :=
  ((-1 : R) ^ m.1) * (∏ k : Fin n, if k.1 < m.1 then A k else 1) *
    (∏ k : Fin n, if m.1 ≤ k.1 then B k else 1)
private lemma prod_fin_split {R : Type*} [CommRing R] {n : ℕ} (P Q : Fin n → Prop)
    [DecidablePred P] [DecidablePred Q] (f : Fin n → R) (r : Fin n) (hrP : P r) (hrQ : ¬ Q r)
    (hPQ : ∀ k : Fin n, k.1 ≠ r.1 → (P k ↔ Q k)) :
    (∏ k : Fin n, if P k then f k else 1) = f r * (∏ k : Fin n, if Q k then f k else 1) := by
  conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ite_eq_left hrP]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ite_eq_right hrQ, one_mul]
  exact congrArg (f r * ·) (Finset.prod_congr rfl fun k hk ↦ by
    simp [hPQ k (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk))])
/-- When `A i = 0`, `bidiagonalSol1 n A B i` solves the bidiagonal system. -/
theorem bidiagonalSol1_mem {R : Type*} [CommRing R] {n : ℕ} {A B : Fin n → R}
    {i : Fin n} (hAi : A i = 0) : bidiagonalSol1 n A B i ∈ bidiagonalSolSubmodule R n A B := by
  intro r; simp only [bidiagonalSol1, Fin.val_castSucc, Fin.val_succ]
  by_cases hri : r.1 < i.1
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      prod_fin_split (fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < i.1)
        (fun k : Fin n ↦ r.1 + 1 ≤ k.1 ∧ k.1 < i.1) B r ⟨le_refl _, hri⟩ (by omega)
        (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega),
      prod_fin_split (fun k : Fin n ↦ k.1 < r.1 + 1) (fun k : Fin n ↦ k.1 < r.1) A r (by omega)
        (by omega) (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega), pow_succ]; ring
  · by_cases hreq : r.1 = i.1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show r = i from Fin.ext hreq, hAi]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
/-- When `B j = 0`, `bidiagonalSol2 n A B j` solves the bidiagonal system. -/
theorem bidiagonalSol2_mem {R : Type*} [CommRing R] {n : ℕ} {A B : Fin n → R}
    {j : Fin n} (hBj : B j = 0) : bidiagonalSol2 n A B j ∈ bidiagonalSolSubmodule R n A B := by
  intro r; simp only [bidiagonalSol2, Fin.val_castSucc, Fin.val_succ]
  by_cases hjr : j.1 < r.1
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      prod_fin_split (fun k : Fin n ↦ r.1 ≤ k.1) (fun k : Fin n ↦ r.1 + 1 ≤ k.1) B r (le_refl _)
        (by omega) (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega),
      prod_fin_split (fun k : Fin n ↦ j.1 + 1 ≤ k.1 ∧ k.1 < r.1 + 1)
        (fun k : Fin n ↦ j.1 + 1 ≤ k.1 ∧ k.1 < r.1) A r ⟨by omega, by omega⟩ (by omega)
        (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega), pow_succ]; ring
  · by_cases hreq : r.1 = j.1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show r = j from Fin.ext hreq, hBj]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
/-- `bidiagonalSolCase2 n A B` always solves the bidiagonal system. -/
theorem bidiagonalSolCase2_mem (R : Type*) [CommRing R] (n : ℕ) (A B : Fin n → R) :
    bidiagonalSolCase2 n A B ∈ bidiagonalSolSubmodule R n A B := by
  intro r; simp only [bidiagonalSolCase2, Fin.val_castSucc, Fin.val_succ]
  rw [prod_fin_split (fun k : Fin n ↦ r.1 ≤ k.1) (fun k : Fin n ↦ r.1 + 1 ≤ k.1) B r (le_refl _)
      (by omega) (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega),
    prod_fin_split (fun k : Fin n ↦ k.1 < r.1 + 1) (fun k : Fin n ↦ k.1 < r.1) A r (by omega)
      (by omega) (fun k (_ : k.1 ≠ r.1) ↦ by constructor <;> intro _ <;> omega), pow_succ]; ring
private lemma bidiagonal_zero_left {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (b : bidiagonalSolSubmodule F n A B) {u : ℕ} (hu : u ≤ n) (hbu : b.1 ⟨u, by omega⟩ = 0)
    (hA : ∀ r : Fin n, r.1 < u → A r ≠ 0) {k : ℕ} (hk : k ≤ u) : b.1 ⟨k, by omega⟩ = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, u - d = k := ⟨u - k, by omega⟩
  induction d with | zero => simpa using hbu | succ d ih =>
    by_cases hd : u - d = 0
    · have h0 : u - (d + 1) = 0 := by omega
      simp only [h0]; simp only [hd] at ih; exact ih (by omega)
    · have heq := b.2 ⟨u - (d + 1), by omega⟩
      rw [show (⟨u - (d + 1), by omega⟩ : Fin n).succ = ⟨u - d, by omega⟩ from
        Fin.ext (by simp only [Fin.val_succ]; omega),
        show (⟨u - (d + 1), by omega⟩ : Fin n).castSucc = ⟨u - (d + 1), by omega⟩ from rfl,
        ih (by omega), mul_zero, add_zero, mul_eq_zero] at heq
      exact heq.resolve_left (hA ⟨u - (d + 1), by omega⟩ (by dsimp; omega))
private lemma bidiagonal_zero_right {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (b : bidiagonalSolSubmodule F n A B) {l u : ℕ} (hu : u ≤ n) (hlu : l ≤ u)
    (hbl : b.1 ⟨l, by omega⟩ = 0) (hB : ∀ r : Fin n, l ≤ r.1 → r.1 < u → B r ≠ 0)
    {k : ℕ} (hlk : l ≤ k) (hku : k ≤ u) : b.1 ⟨k, by omega⟩ = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, l + d = k := ⟨k - l, by omega⟩
  induction d with | zero => simpa using hbl | succ d ih =>
    have heq := b.2 ⟨l + d, by omega⟩
    rw [show (⟨l + d, by omega⟩ : Fin n).castSucc = ⟨l + d, by omega⟩ from rfl,
      show (⟨l + d, by omega⟩ : Fin n).succ = ⟨l + (d + 1), by omega⟩ from
        Fin.ext (by simp only [Fin.val_succ]; omega),
      ih (by omega) (by omega), mul_zero, zero_add, mul_eq_zero] at heq
    exact heq.resolve_left (hB ⟨l + d, by omega⟩ (by dsimp; omega) (by dsimp; omega))
private lemma fin_prod_ite_ne_zero {F : Type*} [Field F] {n : ℕ} {P : Fin n → Prop}
    [DecidablePred P] {f : Fin n → F} (hf : ∀ k : Fin n, P k → f k ≠ 0) :
    (∏ k : Fin n, if P k then f k else 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ by split_ifs with hP; exacts [hf k hP, one_ne_zero]
private lemma bidiagonal_case1_evals {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    {i j : Fin n} (hAi : A i = 0) (hBj : B j = 0) (hij : i ≤ j) :
    bidiagonalSol1 n A B i i.castSucc ≠ 0 ∧ bidiagonalSol2 n A B j j.succ ≠ 0 ∧
    bidiagonalSol1 n A B i j.succ = 0 ∧ bidiagonalSol2 n A B j i.castSucc = 0 := by
  refine ⟨?_, ?_, ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_of_le hij)),
    ite_eq_right (not_lt_of_ge hij)⟩
  · simp only [bidiagonalSol1, ite_eq_left (le_refl _), Fin.val_castSucc]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (fin_prod_ite_ne_zero fun k _ hAk ↦ by have := hA_uniq k i hAk hAi; omega))
      (fin_prod_ite_ne_zero fun k ⟨_, _⟩ _ ↦ by omega)
  · simp only [bidiagonalSol2, Fin.val_succ, ite_eq_left (Nat.lt_succ_self _)]
    rw [Finset.prod_eq_one (fun k _ ↦ ite_eq_right (by omega)), mul_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (fin_prod_ite_ne_zero fun k _ hBk ↦ by have := hB_uniq k j hBk hBj; omega)
private lemma bidiagonalSolSubmodule_case1_decomp {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂, B j₁ = 0 → B j₂ = 0 → j₁ = j₂) {i j : Fin n} (hAi : A i = 0)
    (hBj : B j = 0) (hij : i ≤ j) (b : bidiagonalSolSubmodule F n A B) :
    b.1 = (b.1 i.castSucc / bidiagonalSol1 n A B i i.castSucc) • bidiagonalSol1 n A B i +
      (b.1 j.succ / bidiagonalSol2 n A B j j.succ) • bidiagonalSol2 n A B j := by
  obtain ⟨hs1_ne, hs2_ne, hs1_0, hs2_0⟩ := bidiagonal_case1_evals hA_uniq hB_uniq hAi hBj hij
  set s1 : bidiagonalSolSubmodule F n A B := ⟨bidiagonalSol1 n A B i, bidiagonalSol1_mem hAi⟩
  set s2 : bidiagonalSolSubmodule F n A B := ⟨bidiagonalSol2 n A B j, bidiagonalSol2_mem hBj⟩
  set d : bidiagonalSolSubmodule F n A B :=
    (b.1 i.castSucc / s1.1 i.castSucc) • s1 + (b.1 j.succ / s2.1 j.succ) • s2 - b
  refine (sub_eq_zero.mp (funext fun m ↦ ?_ : d.1 = 0)).symm
  have hdi : d.1 i.castSucc = 0 := by simp [d, s1, s2, hs2_0, div_mul_cancel₀ _ hs1_ne]
  have hdj : d.1 j.succ = 0 := by simp [d, s1, s2, hs1_0, div_mul_cancel₀ _ hs2_ne]
  by_cases hm1 : m.1 ≤ i.1
  · exact bidiagonal_zero_left d i.isLt.le hdi
      (fun r _ hAr ↦ by have := hA_uniq r i hAr hAi; omega) hm1
  · by_cases hm2 : m.1 ≤ j.1
    · exact bidiagonal_zero_right d j.isLt.le (by omega) hdi
        (fun r _ _ hBr ↦ by have := hB_uniq r j hBr hBj; omega) (by omega) hm2
    · exact bidiagonal_zero_right d (Nat.le_of_lt_succ m.isLt) (by omega) hdj
        (fun r _ _ hBr ↦ by have := hB_uniq r j hBr hBj; omega) (by omega) (le_refl _)
/-- Linear independence of `(bidiagonalSol1 n A B i, bidiagonalSol2 n A B j)` in Case 1. -/
theorem linearIndependent_bidiagonalSol1_sol2 {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂ : Fin n, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂ : Fin n, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    {i j : Fin n} (hAi : A i = 0) (hBj : B j = 0) (hij : i ≤ j) :
    LinearIndependent F ![bidiagonalSol1 n A B i, bidiagonalSol2 n A B j] := by
  obtain ⟨hs1_ne, hs2_ne, hs1_0, hs2_0⟩ := bidiagonal_case1_evals hA_uniq hB_uniq hAi hBj hij
  rw [Fintype.linearIndependent_iff]; intro g hg k; rw [Fin.sum_univ_two] at hg
  fin_cases k
  · have hi := congrFun hg i.castSucc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hs2_0, mul_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_right hs1_ne
  · have hj := congrFun hg j.succ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hs1_0, mul_zero, zero_add] at hj
    exact (mul_eq_zero.mp hj).resolve_right hs2_ne
/-- In Case 1 (`A_i = 0`, `B_j = 0`, `i ≤ j`), `finrank (bidiagonalSolSubmodule F n A B) = 2`. -/
theorem finrank_bidiagonalSolSubmodule_case1 {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂ : Fin n, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂ : Fin n, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    {i j : Fin n} (hAi : A i = 0) (hBj : B j = 0) (hij : i ≤ j) :
    Module.finrank F (bidiagonalSolSubmodule F n A B) = 2 := by
  obtain ⟨hs1_ne, hs2_ne, hs1_0, hs2_0⟩ := bidiagonal_case1_evals hA_uniq hB_uniq hAi hBj hij
  set s1 : bidiagonalSolSubmodule F n A B := ⟨bidiagonalSol1 n A B i, bidiagonalSol1_mem hAi⟩
  set s2 : bidiagonalSolSubmodule F n A B := ⟨bidiagonalSol2 n A B j, bidiagonalSol2_mem hBj⟩
  let e : bidiagonalSolSubmodule F n A B ≃ₗ[F] (F × F) :=
    { toFun := fun b ↦ (b.1 i.castSucc, b.1 j.succ)
      invFun := fun p ↦ (p.1 / s1.1 i.castSucc) • s1 + (p.2 / s2.1 j.succ) • s2
      left_inv := fun b ↦ Subtype.ext
        (bidiagonalSolSubmodule_case1_decomp hA_uniq hB_uniq hAi hBj hij b).symm
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [s1, s2, hs2_0, div_mul_cancel₀ _ hs1_ne])
        (by simp [s1, s2, hs1_0, div_mul_cancel₀ _ hs2_ne])
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
private lemma bidiagonal_case2_exists_pivot {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    (hnot_case1 : ¬ ∃ i j : Fin n, A i = 0 ∧ B j = 0 ∧ i ≤ j) :
    ∃ m₀ : Fin (n + 1), bidiagonalSolCase2 n A B m₀ ≠ 0 ∧
      (∀ r : Fin n, r.1 < m₀.1 → A r ≠ 0) ∧ (∀ r : Fin n, m₀.1 ≤ r.1 → B r ≠ 0) := by
  by_cases hA : ∃ i : Fin n, A i = 0
  · obtain ⟨i₀, hAi₀⟩ := hA
    have hB_ge : ∀ r : Fin n, i₀.1 ≤ r.1 → B r ≠ 0 := fun r hir hBr ↦
      hnot_case1 ⟨i₀, r, hAi₀, hBr, hir⟩
    by_cases hB : ∃ j : Fin n, B j = 0
    · obtain ⟨j₀, hBj₀⟩ := hB
      have hjlt : j₀.1 < i₀.1 := Nat.lt_of_not_ge fun hge ↦ hB_ge j₀ hge hBj₀
      refine ⟨i₀.castSucc, ?_, fun r hr hAr ↦ ?_, fun r hr ↦ hB_ge r hr⟩
      · simp only [bidiagonalSolCase2, Fin.val_castSucc]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (fin_prod_ite_ne_zero fun k _ hAk ↦ by have := hA_uniq k i₀ hAk hAi₀; omega))
          (fin_prod_ite_ne_zero fun k _ hBk ↦ by have := hB_uniq k j₀ hBk hBj₀; omega)
      · have := hA_uniq r i₀ hAr hAi₀; simp only [Fin.val_castSucc] at hr; omega
    · push Not at hB; refine ⟨0, ?_, fun r hr ↦ by simp at hr, fun r _ ↦ hB r⟩
      simp only [bidiagonalSolCase2, Fin.val_zero, pow_zero, one_mul, Nat.not_lt_zero, ite_false,
        Finset.prod_const_one]; exact fin_prod_ite_ne_zero fun k _ ↦ hB k
  · push Not at hA; by_cases hB : ∃ j : Fin n, B j = 0
    · obtain ⟨j₀, hBj₀⟩ := hB; refine ⟨j₀.succ, ?_, fun r _ ↦ hA r, fun r hr hBr ↦ ?_⟩
      · simp only [bidiagonalSolCase2, Fin.val_succ]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (fin_prod_ite_ne_zero fun k _ ↦ hA k))
          (fin_prod_ite_ne_zero fun k _ hBk ↦ by have := hB_uniq k j₀ hBk hBj₀; omega)
      · have := hB_uniq r j₀ hBr hBj₀; simp only [Fin.val_succ] at hr; omega
    · push Not at hB
      refine ⟨Fin.last n, ?_, fun r _ ↦ hA r, fun r hr ↦ by simp only [Fin.val_last] at hr; omega⟩
      simp only [bidiagonalSolCase2, Fin.val_last]
      rw [Finset.prod_eq_one (fun k _ ↦ ite_eq_right (Nat.not_le.mpr k.isLt)), mul_one]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (fin_prod_ite_ne_zero fun k _ ↦ hA k)
private lemma bidiagonalSolSubmodule_case2_decomp {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    {m₀ : Fin (n + 1)} (hm₀_ne : bidiagonalSolCase2 n A B m₀ ≠ 0)
    (hA_left : ∀ r : Fin n, r.1 < m₀.1 → A r ≠ 0) (hB_right : ∀ r : Fin n, m₀.1 ≤ r.1 → B r ≠ 0)
    (b : bidiagonalSolSubmodule F n A B) :
    b.1 = (b.1 m₀ / bidiagonalSolCase2 n A B m₀) • bidiagonalSolCase2 n A B := by
  set s0 : bidiagonalSolSubmodule F n A B :=
    ⟨bidiagonalSolCase2 n A B, bidiagonalSolCase2_mem F n A B⟩
  set d : bidiagonalSolSubmodule F n A B := (b.1 m₀ / s0.1 m₀) • s0 - b
  refine (sub_eq_zero.mp (funext fun m ↦ ?_ : d.1 = 0)).symm
  have hdm₀ : d.1 m₀ = 0 := by simp [d, s0, div_mul_cancel₀ _ hm₀_ne]
  by_cases hm : m.1 ≤ m₀.1
  · exact bidiagonal_zero_left d (Nat.le_of_lt_succ m₀.isLt) hdm₀ hA_left hm
  · exact bidiagonal_zero_right d (Nat.le_of_lt_succ m.isLt) (by omega) hdm₀
      (fun r hrm _ ↦ hB_right r hrm) (by omega) (le_refl _)
/-- Nonvanishing of `bidiagonalSolCase2 n A B` in Case 2. -/
theorem bidiagonalSolCase2_ne_zero {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂ : Fin n, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂ : Fin n, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    (hnot_case1 : ¬ ∃ i j : Fin n, A i = 0 ∧ B j = 0 ∧ i ≤ j) :
    bidiagonalSolCase2 n A B ≠ 0 := by
  obtain ⟨m₀, hm₀, _, _⟩ := bidiagonal_case2_exists_pivot hA_uniq hB_uniq hnot_case1
  exact fun h0 ↦ hm₀ (congrFun h0 m₀)
/-- In Case 2 (`¬ ∃ i j, A i = 0 ∧ B j = 0 ∧ i ≤ j`), `finrank = 1`. -/
theorem finrank_bidiagonalSolSubmodule_case2 {F : Type*} [Field F] {n : ℕ} {A B : Fin n → F}
    (hA_uniq : ∀ i₁ i₂ : Fin n, A i₁ = 0 → A i₂ = 0 → i₁ = i₂)
    (hB_uniq : ∀ j₁ j₂ : Fin n, B j₁ = 0 → B j₂ = 0 → j₁ = j₂)
    (hnot_case1 : ¬ ∃ i j : Fin n, A i = 0 ∧ B j = 0 ∧ i ≤ j) :
    Module.finrank F (bidiagonalSolSubmodule F n A B) = 1 := by
  obtain ⟨m₀, hm₀_ne, hA_left, hB_right⟩ :=
    bidiagonal_case2_exists_pivot hA_uniq hB_uniq hnot_case1
  set s0 : bidiagonalSolSubmodule F n A B :=
    ⟨bidiagonalSolCase2 n A B, bidiagonalSolCase2_mem F n A B⟩
  let e : bidiagonalSolSubmodule F n A B ≃ₗ[F] F :=
    { toFun := fun b ↦ b.1 m₀, invFun := fun c ↦ (c / s0.1 m₀) • s0
      left_inv := fun b ↦ Subtype.ext
        (bidiagonalSolSubmodule_case2_decomp hm₀_ne hA_left hB_right b).symm
      right_inv := fun _ ↦ by simp [s0, div_mul_cancel₀ _ hm₀_ne]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]
end BidiagonalSolver
/-! ### Section 3.5–3.6: Subspaces `(A)`, `(D)`, `(BC)` and `Theorem \ref{ThMain}` -/
section SubspaceAnalysis
attribute [local instance] Classical.propDecidable
/-- Diagonal coefficients `A_i = (n - i)(μ₂ - 2(n - i - 1))` of the `(BC)` singular system. -/
def bcDiagA (R : Type*) [CommRing R] (n : ℕ) (mu2 : R) (i : Fin n) : R :=
  ((n - i.1 : ℕ) : R) * (mu2 - 2 * ((n - i.1 - 1 : ℕ) : R))
/-- Superdiagonal coefficients `B_i = (i + 1)(μ₁ - 2i)` of the `(BC)` singular system. -/
def bcDiagB (R : Type*) [CommRing R] (n : ℕ) (mu1 : R) (i : Fin n) : R :=
  ((i.1 + 1 : ℕ) : R) * (mu1 - 2 * (i.1 : R))
/-- Basis vector `e_k` of `ker(X_+) ∩ (BC)` for `k = 0, ..., n`. -/
def bcKernelElem (R : Type*) [CommRing R] (n : ℕ) (k : Fin (n + 1)) : TensorDegData n R :=
  (0, fun r ↦ if r.1 + 1 = k.1 then (k.1 : R) else 0,
   fun r ↦ if r.1 = k.1 then ((n - k.1 : ℕ) : R) else 0, 0)
/-- Linear combination `∑_{k=0}^n b_k e_k` in `ker(X_+) ∩ (BC)`. -/
def bcKernelLinCombo (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) →ₗ[R] TensorDegData n R where
  toFun b := (0, fun r ↦ ((r.1 + 1 : ℕ) : R) * b r.succ,
    fun r ↦ ((n - r.1 : ℕ) : R) * b r.castSucc, 0)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [smul_eq_mul, mul_left_comm]
/-- For `n ≥ 1` in characteristic zero, `bcKernelLinCombo R n` is injective. -/
theorem bcKernelLinCombo_injective {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (bcKernelLinCombo R n) := by
  rw [injective_iff_map_eq_zero]; intro b hb; funext k; by_cases hlt : k.1 < n
  · have h0 := congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.2.1) hb) ⟨k.1, hlt⟩
    simp only [bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Prod.fst_zero,
      Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · have hk_eq : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); subst hk_eq
    have h0 := congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.1) hb) ⟨n - 1, by omega⟩
    simp only [bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Prod.fst_zero,
      Pi.zero_apply, show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
/-- `singSubspaceA R n mu1 mu2 = ⊥` for all `n ≥ 1`. -/
theorem singSubspaceA_eq_bot_of_pos {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) : singSubspaceA R n mu1 mu2 = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro x ⟨⟨hB, hC, hD⟩, hsing⟩
  simp only [pgl21SingularSubmodule, dite_eq_left hn] at hsing
  have hA : x.1 = 0 := funext fun k ↦ by
    have hklt := k.isLt; by_cases hkn : k.1 < n
    · have h0 := congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.2.1) hsing.1) ⟨k.1, hkn⟩
      simp only [tensorXPlusAction, LinearMap.coe_mk, AddHom.coe_mk] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    · have hk_eq : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); subst hk_eq
      have h0 := congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.1) hsing.1) ⟨n - 1, by omega⟩
      simp only [tensorXPlusAction, LinearMap.coe_mk, AddHom.coe_mk,
        show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
  ext <;> simp [hA, hC, hD]
/-- At `n = 0`, `singSubspaceA R 0 mu1 mu2` has dimension `1` (spanned by `u = v₁ ⊗ v₂`). -/
theorem finrank_singSubspaceA_zero {R : Type*} [Field R] [NeZero (2 : R)] (mu1 mu2 : R) :
    Module.finrank R (singSubspaceA R 0 mu1 mu2) = 1 := by
  let e : singSubspaceA R 0 mu1 mu2 ≃ₗ[R] R :=
    { toFun := fun x ↦ x.1.1 0
      invFun := fun c ↦ ⟨(fun _ ↦ c, 0, 0, 0),
        ⟨⟨fun h ↦ by simp at h, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, by
          simp only [pgl21SingularSubmodule, dite_eq_right (by omega : ¬ 1 ≤ 0)]
          ext ⟨k, hk⟩ <;> simp only [tensorXPlusAction, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;> omega⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by
        ext ⟨k, hk⟩ <;> simp only [Pi.zero_apply] <;> [exact congrArg _ (Fin.ext (by omega));
          omega; omega; omega])
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]
private lemma d_eq_zero_of_sXi_ker {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R} {x : TensorDegData n R} (hsing : x ∈ pgl21SingularSubmodule R n mu1 mu2)
    (k : Fin (n - 1)) (hnot : ¬ (mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R))) :
    x.2.2.2 k = 0 := by
  simp only [pgl21SingularSubmodule, dite_eq_left hn, Submodule.mem_inf, LinearMap.mem_ker] at hsing
  by_contra hDk
  have hs1 := congrFun (congrArg (fun z : TensorDegData (n - 1) R ↦ z.2.2.1) hsing.2)
    ⟨k.1, by omega⟩
  have hs2 := congrFun (congrArg (fun z : TensorDegData (n - 1) R ↦ z.2.1) hsing.2) ⟨k.1, by omega⟩
  simp only [tensorSXiAction, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, Prod.snd_zero,
    Prod.fst_zero, Pi.zero_apply, neg_eq_zero, mul_eq_zero] at hs1 hs2
  exact hnot ⟨by linear_combination 2 * hs1.resolve_right hDk,
    by linear_combination 2 * hs2.resolve_right hDk⟩
private lemma single_mem_singSubspaceD {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R} (k₀ : Fin (n - 1)) (hmu1 : mu1 = 2 * (k₀.1 : R))
    (hmu2 : mu2 = 2 * ((n - 2 - k₀.1 : ℕ) : R)) (c : R) :
    ((0, 0, 0, Pi.single k₀ c) : TensorDegData n R) ∈ singSubspaceD R n mu1 mu2 := by
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ by simp at h⟩, ?_⟩
  simp only [pgl21SingularSubmodule, dite_eq_left hn]
  refine ⟨by ext i <;> simp [tensorXPlusAction], Prod.ext (funext fun _ ↦ by simp [tensorSXiAction])
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ rfl)))⟩
  · simp only [tensorSXiAction, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, Pi.zero_apply,
      Pi.single_apply]
    split_ifs with hi
    · rw [show n - 2 - i.1 = n - 2 - k₀.1 by rw [congrArg Fin.val hi], hmu2,
        mul_div_cancel_left₀ _ (two_ne_zero : (2 : R) ≠ 0)]; change _ = (0 : R); ring
    · simp
  · simp only [tensorSXiAction, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, Pi.zero_apply,
      Pi.single_apply]
    split_ifs with hi
    · rw [congrArg (fun z : Fin (n - 1) ↦ (z.1 : R)) hi, hmu1,
        mul_div_cancel_left₀ _ (two_ne_zero : (2 : R) ≠ 0)]; change _ = (0 : R); ring
    · simp
private lemma eq_single_of_mem_singSubspaceD {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R} (k₀ : Fin (n - 1)) (hmu1 : mu1 = 2 * (k₀.1 : R)) {x : TensorDegData n R}
    (hx : x ∈ singSubspaceD R n mu1 mu2) : x = (0, 0, 0, Pi.single k₀ (x.2.2.2 k₀)) :=
  Prod.ext (hx.1.1 rfl) (Prod.ext (hx.1.2.1 rfl) (Prod.ext (hx.1.2.2.1 rfl) (funext fun i ↦ by
    by_cases hi : i = k₀
    · subst hi; simp
    · simp only [Pi.single_eq_of_ne hi]
      exact d_eq_zero_of_sXi_ker hn hx.2 i fun ⟨h1, _⟩ ↦ hi (Fin.ext
        (Nat.cast_injective (R := R) (by linear_combination (1 / 2 : R) * (hmu1 - h1)))))))
/-- Dimension formula for the even singular subspace `(D)` (`n ≥ 1`). -/
theorem finrank_singSubspaceD {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) : Module.finrank R (singSubspaceD R n mu1 mu2) =
      if ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)
      then 1 else 0 := by
  classical
  by_cases hres : ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)
  · rw [ite_eq_left hres]; obtain ⟨k₀, hmu1, hmu2⟩ := hres
    let e : singSubspaceD R n mu1 mu2 ≃ₗ[R] R :=
      { toFun := fun x ↦ x.1.2.2.2 k₀
        invFun := fun c ↦ ⟨(0, 0, 0, Pi.single k₀ c), single_mem_singSubspaceD hn k₀ hmu1 hmu2 c⟩
        left_inv := fun x ↦ Subtype.ext (eq_single_of_mem_singSubspaceD hn k₀ hmu1 x.2).symm
        right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · rw [ite_eq_right hres]
    have hbot : singSubspaceD R n mu1 mu2 = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hm, hs⟩ ↦
      Prod.ext (funext fun i ↦ congrFun (hm.1 rfl) i) (Prod.ext
        (funext fun i ↦ congrFun (hm.2.1 rfl) i) (Prod.ext
          (funext fun i ↦ congrFun (hm.2.2.1 rfl) i)
          (funext fun i ↦ d_eq_zero_of_sXi_ker hn hs i fun h ↦ hres ⟨i, h⟩)))
    rw [hbot, finrank_bot]
/-- Nonvanishing of the even singular vector generator `(0, 0, 0, Pi.single k 1)`. -/
theorem evenSingularGenerator_ne_zero {R : Type*} [Field R] {n : ℕ} (k : Fin (n - 1)) :
    ((0, 0, 0, Pi.single k (1 : R)) : TensorDegData n R) ≠ 0 := fun h ↦
  (one_ne_zero : (1 : R) ≠ 0)
    (by simpa using congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.2.2) h) k)
/-- Explicit spanning generator of `evenSingularSubspace` in Case `(i)`. -/
theorem evenSingularSubspace_eq_span_case_i {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R} (k : Fin (n - 1)) (hmu1 : mu1 = 2 * (k.1 : R))
    (hmu2 : mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)) :
    evenSingularSubspace R n mu1 mu2 = R ∙ ((0, 0, 0, Pi.single k 1) : TensorDegData n R) := by
  rw [evenSingularSubspace_eq_sup, singSubspaceA_eq_bot_of_pos hn, bot_sup_eq]
  refine le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr ⟨x.2.2.2 k, ?_⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (single_mem_singSubspaceD hn k hmu1 hmu2 1))
  conv_rhs => rw [eq_single_of_mem_singSubspaceD hn k hmu1 hx]
  exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
    (funext fun i ↦ by simp [Pi.single_apply])))
/-- Equivalence between `∃ k : Fin (n - 1), μ₁ = 2k ∧ μ₂ = 2(n - 2 - k)` and
`2 ≤ n`, `μ₁, μ₂ ∈ 2ℕ`, `μ₁ + μ₂ = 2n - 4`. -/
theorem exists_even_resonance_iff {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) :
    (∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)) ↔
      (2 ≤ n ∧ (∃ a b : ℕ, mu1 = 2 * (a : R) ∧ mu2 = 2 * (b : R)) ∧
        mu1 + mu2 = 2 * (n : R) - 4) := by
  constructor
  · rintro ⟨k, h1, h2⟩; have hk := k.isLt; have hn2 : 2 ≤ n := by omega
    refine ⟨hn2, ⟨k.1, n - 2 - k.1, h1, h2⟩, ?_⟩
    rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_sub hn2]; push_cast; ring
  · rintro ⟨hn2, ⟨a, b, h1, h2⟩, hsum⟩
    have hsum_nat : (a + b : ℕ) = n - 2 := Nat.cast_injective (R := R) (by
      rw [Nat.cast_add, Nat.cast_sub hn2]; push_cast
      linear_combination (1 / 2 : R) * (hsum - h1 - h2))
    refine ⟨⟨a, by omega⟩, h1, ?_⟩; dsimp only; rw [h2, show b = n - 2 - a by omega]
private lemma xPlus_ker_bc_rel {R : Type*} [CommRing R] {n : ℕ} {x : TensorDegData n R}
    (hXp : tensorXPlusAction R n x = 0) {i : ℕ} (hi2 : i + 1 < n) :
    ((i + 1 : ℕ) : R) * x.2.2.1 ⟨i + 1, hi2⟩ = ((n - 1 - i : ℕ) : R) * x.2.1 ⟨i, by omega⟩ := by
  have h := congrFun (congrArg (fun z : TensorDegData n R ↦ z.2.2.2) hXp) ⟨i, by omega⟩
  simp only [tensorXPlusAction, LinearMap.coe_mk, AddHom.coe_mk] at h; change _ = (0 : R) at h
  linear_combination -h
/-- Characterization of `singSubspaceBC` as `bidiagonalSolSubmodule`. -/
noncomputable def singSubspaceBCEquivBidiagonal {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (mu1 mu2 : R) : singSubspaceBC R n mu1 mu2 ≃ₗ[R]
      bidiagonalSolSubmodule R n (bcDiagA R n mu2) (bcDiagB R n mu1) where
  toFun x := ⟨fun k ↦ if hk : k.1 < n then x.1.2.2.1 ⟨k.1, hk⟩ / ((n - k.1 : ℕ) : R)
    else x.1.2.1 ⟨n - 1, by omega⟩ / (n : R), fun i ↦ by
    have hn0 : n ≠ 0 := by omega
    have hsing := x.2.2; simp only [pgl21SingularSubmodule, dite_eq_left hn] at hsing
    have hsXi_i := congrFun (congrArg (fun z : TensorDegData (n - 1) R ↦ z.1) hsing.2)
      ⟨i.1, by omega⟩
    simp only [tensorSXiAction, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0] at hsXi_i
    change _ = (0 : R) at hsXi_i
    have hni : ((n - i.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hlast : i.1 + 1 = n
    · have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hi_eq' : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      simp only [dite_eq_left i.2, Fin.val_succ, dite_eq_right (show ¬ i.1 + 1 < n by omega),
        Fin.val_castSucc, hi_eq, bcDiagA, bcDiagB]
      rw [hi_eq'] at hsXi_i
      rw [mul_right_comm, mul_div_cancel₀ _ hni, show ((i.1 + 1 : ℕ) : R) = (n : R) by
          exact_mod_cast hlast, mul_right_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn0),
        show n - 1 - i.1 = n - i.1 - 1 by omega] at *; linear_combination (2 : R) * hsXi_i
    · have hi2 : i.1 + 1 < n := by omega
      have hni1 : ((n - (i.1 + 1) : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [dite_eq_left i.2, Fin.val_castSucc, Fin.val_succ, dite_eq_left hi2,
        bcDiagA, bcDiagB]; rw [mul_right_comm, mul_div_cancel₀ _ hni]
      have hstep : ((i.1 + 1 : ℕ) : R) * (mu1 - 2 * (i.1 : R)) *
          (x.1.2.2.1 ⟨i.1 + 1, hi2⟩ / ((n - (i.1 + 1) : ℕ) : R)) =
          (mu1 - 2 * (i.1 : R)) * x.1.2.1 ⟨i.1, by omega⟩ := by
        rw [mul_right_comm, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hni1,
          xPlus_ker_bc_rel hsing.1 hi2, show n - (i.1 + 1) = n - 1 - i.1 by omega]; ring
      rw [hstep, show n - 1 - i.1 = n - i.1 - 1 by omega] at *
      linear_combination (2 : R) * hsXi_i⟩
  invFun b := ⟨bcKernelLinCombo R n b.1,
    ⟨⟨fun _ ↦ rfl, fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ ↦ rfl⟩, by
      simp only [pgl21SingularSubmodule, dite_eq_left hn]
      refine ⟨Prod.ext (funext fun _ ↦ rfl) (Prod.ext
        (funext fun _ ↦ by simp [tensorXPlusAction, bcKernelLinCombo]) (Prod.ext
          (funext fun _ ↦ by simp [tensorXPlusAction, bcKernelLinCombo]) (funext fun i ↦ ?_))),
        Prod.ext (funext fun i ↦ ?_) (Prod.ext
          (funext fun _ ↦ by simp [tensorSXiAction, bcKernelLinCombo]) (Prod.ext
            (funext fun _ ↦ by simp [tensorSXiAction, bcKernelLinCombo]) (funext fun _ ↦ rfl)))⟩
      · simp only [tensorXPlusAction, bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply]; change _ = (0 : R)
        rw [show (⟨i.1, by omega⟩ : Fin n).succ = (⟨i.1 + 1, by omega⟩ : Fin n).castSucc from
          Fin.ext rfl, show n - 1 - i.1 = n - (i.1 + 1) by omega]; ring
      · simp only [tensorSXiAction, bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk,
          Units.val_mk0, Pi.zero_apply]; change _ = (0 : R)
        have heq := b.2 ⟨i.1, by omega⟩; simp only [bcDiagA, bcDiagB] at heq
        rw [show n - 1 - i.1 = n - i.1 - 1 by omega]; linear_combination (1 / 2 : R) * heq⟩⟩
  left_inv x := Subtype.ext <| by
    have hn0 : n ≠ 0 := by omega
    have hsing := x.2.2; simp only [pgl21SingularSubmodule, dite_eq_left hn] at hsing
    ext i <;> simp only [bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ,
      Fin.val_castSucc, x.2.1.1 rfl, x.2.1.2.2.2 rfl]
    · by_cases hlast : i.1 + 1 = n
      · have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp [dite_eq_right (show ¬ i.1 + 1 < n by omega), hi_eq,
          show ((i.1 + 1 : ℕ) : R) = (n : R) by exact_mod_cast hlast,
          mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := R)).mpr hn0)]
      · have hlt : i.1 + 1 < n := by omega
        have hrel : ((i.1 + 1 : ℕ) : R) * x.1.2.2.1 ⟨i.1 + 1, hlt⟩ =
            ((n - 1 - i.1 : ℕ) : R) * x.1.2.1 i := by
          simpa using xPlus_ker_bc_rel hsing.1 hlt
        simp only [dite_eq_left hlt]
        rw [mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr (by omega)),
          show n - (i.1 + 1) = n - 1 - i.1 by omega, hrel, mul_comm]
    · simp only [dite_eq_left i.2]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  right_inv b := Subtype.ext <| funext fun k ↦ by
    change (if hk : k.1 < n then (bcKernelLinCombo R n b.1).2.2.1 ⟨k.1, hk⟩ / ((n - k.1 : ℕ) : R)
      else (bcKernelLinCombo R n b.1).2.1 ⟨n - 1, by omega⟩ / (n : R)) = b.1 k
    simp only [bcKernelLinCombo, LinearMap.coe_mk, AddHom.coe_mk]
    have hklt := k.isLt; by_cases hlt : k.1 < n
    · rw [dite_eq_left hlt]
      exact mul_div_cancel_left₀ _ ((Nat.cast_ne_zero (R := R)).mpr (by omega))
    · have hk_eq : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); subst hk_eq
      rw [dite_eq_right (by simp), show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega),
        show ((n - 1 + 1 : ℕ) : R) = (n : R) by exact_mod_cast Nat.sub_add_cancel hn]
      exact mul_div_cancel_left₀ _ ((Nat.cast_ne_zero (R := R)).mpr (by omega))
  map_add' _ _ := Subtype.ext <| funext fun k ↦ by by_cases hlt : k.1 < n <;> simp [hlt, add_div]
  map_smul' _ _ := Subtype.ext <| funext fun k ↦ by
    by_cases hlt : k.1 < n <;> simp [hlt, smul_eq_mul, mul_div_assoc]
private lemma bcDiagA_unique_zero {R : Type*} [Field R] [CharZero R] (n : ℕ) (mu2 : R)
    (i₁ i₂ : Fin n) (h1 : bcDiagA R n mu2 i₁ = 0) (h2 : bcDiagA R n mu2 i₂ = 0) : i₁ = i₂ := by
  simp only [bcDiagA, mul_eq_zero, Nat.cast_eq_zero] at h1 h2
  have heq : n - i₁.1 - 1 = n - i₂.1 - 1 := Nat.cast_injective (R := R)
    (by linear_combination (1 / 2 : R) * (h2.resolve_left (by omega) - h1.resolve_left (by omega)))
  have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)
private lemma bcDiagB_unique_zero {R : Type*} [Field R] [CharZero R] (n : ℕ) (mu1 : R)
    (j₁ j₂ : Fin n) (h1 : bcDiagB R n mu1 j₁ = 0) (h2 : bcDiagB R n mu1 j₂ = 0) : j₁ = j₂ := by
  simp only [bcDiagB, mul_eq_zero, Nat.cast_eq_zero] at h1 h2
  exact Fin.ext (Nat.cast_injective (R := R)
    (by linear_combination (1 / 2 : R) * (h2.resolve_left (by omega) - h1.resolve_left (by omega))))
private lemma bcDiag_case1_iff {R : Type*} [Field R] [CharZero R] (n : ℕ) (mu1 mu2 : R) :
    (∃ i j : Fin n, bcDiagA R n mu2 i = 0 ∧ bcDiagB R n mu1 j = 0 ∧ i ≤ j) ↔
      (∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1) := by
  constructor
  · rintro ⟨i, j, hAi, hBj, _⟩; simp only [bcDiagA, bcDiagB, mul_eq_zero, Nat.cast_eq_zero] at *
    refine ⟨j, ⟨n - i.1 - 1, by omega⟩, by linear_combination hBj.resolve_left (by omega),
      by linear_combination hAi.resolve_left (by omega), by dsimp; omega⟩
  · rintro ⟨a, b, hmu1, hmu2, hab⟩; have hb := b.isLt
    refine ⟨⟨n - 1 - b.1, by omega⟩, a, ?_, by simp only [bcDiagB, hmu1]; ring,
      Fin.mk_le_mk.mpr (by omega)⟩
    simp only [bcDiagA, hmu2]; rw [show n - (n - 1 - b.1) - 1 = b.1 by omega]; ring
/-- Dimension formula for the odd singular subspace `(BC)` (`n ≥ 1`). -/
theorem finrank_singSubspaceBC {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) : Module.finrank R (singSubspaceBC R n mu1 mu2) =
      if ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1
      then 2 else 1 := by
  classical
  have hcase1_iff := bcDiag_case1_iff (R := R) n mu1 mu2
  rw [(singSubspaceBCEquivBidiagonal hn mu1 mu2).finrank_eq]
  by_cases hres : ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1
  · rw [ite_eq_left hres]
    exact finrank_bidiagonalSolSubmodule_case1 (bcDiagA_unique_zero n mu2)
      (bcDiagB_unique_zero n mu1) (hcase1_iff.mpr hres).choose_spec.choose_spec.1
      (hcase1_iff.mpr hres).choose_spec.choose_spec.2.1
      (hcase1_iff.mpr hres).choose_spec.choose_spec.2.2
  · rw [ite_eq_right hres]
    exact finrank_bidiagonalSolSubmodule_case2 (bcDiagA_unique_zero n mu2)
      (bcDiagB_unique_zero n mu1) fun h ↦ hres (hcase1_iff.mp h)
/-- Nonvanishing of `bcKernelLinCombo R n (bidiagonalSolCase2 ...)` in Cases `(i)` and `(iii)`. -/
theorem bcKernelLinCombo_solCase2_ne_zero {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R}
    (hnot : ¬ ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1) :
    bcKernelLinCombo R n (bidiagonalSolCase2 n (bcDiagA R n mu2) (bcDiagB R n mu1)) ≠ 0 :=
  fun h0 ↦ bidiagonalSolCase2_ne_zero (bcDiagA_unique_zero n mu2) (bcDiagB_unique_zero n mu1)
    (fun h ↦ hnot ((bcDiag_case1_iff n mu1 mu2).mp h))
    (bcKernelLinCombo_injective hn (h0.trans (map_zero _).symm))
/-- Explicit spanning generator of `oddSingularSubspace` in Cases `(i)` and `(iii)`. -/
theorem oddSingularSubspace_eq_span_solCase2 {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R}
    (hnot : ¬ ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1) :
    oddSingularSubspace R n mu1 mu2 =
      R ∙ bcKernelLinCombo R n (bidiagonalSolCase2 n (bcDiagA R n mu2) (bcDiagB R n mu1)) := by
  obtain ⟨m₀, hm₀_ne, hA_left, hB_right⟩ := bidiagonal_case2_exists_pivot
    (bcDiagA_unique_zero n mu2) (bcDiagB_unique_zero n mu1)
    fun h ↦ hnot ((bcDiag_case1_iff n mu1 mu2).mp h)
  set eBC := singSubspaceBCEquivBidiagonal hn mu1 mu2
  set s0 := bidiagonalSolCase2 n (bcDiagA R n mu2) (bcDiagB R n mu1)
  change singSubspaceBC R n mu1 mu2 = R ∙ bcKernelLinCombo R n s0
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (eBC.symm ⟨s0, bidiagonalSolCase2_mem R n _ _⟩).2)
  rw [Submodule.mem_span_singleton]; set b := eBC ⟨x, hx⟩
  have hinv : bcKernelLinCombo R n b.1 = x := congrArg Subtype.val (eBC.symm_apply_apply ⟨x, hx⟩)
  have hdec := bidiagonalSolSubmodule_case2_decomp hm₀_ne hA_left hB_right b
  exact ⟨b.1 m₀ / s0 m₀, by conv_rhs => rw [← hinv, hdec, map_smul]⟩
/-- Linear independence of the two odd singular vector generators in Case `(ii)`. -/
theorem linearIndependent_bcKernelLinCombo_sol1_sol2 {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {mu1 mu2 : R} (a b : Fin n) (hmu1 : mu1 = 2 * (a.1 : R))
    (hmu2 : mu2 = 2 * (b.1 : R)) (hab : n - 1 ≤ a.1 + b.1) :
    LinearIndependent R
      ![bcKernelLinCombo R n (bidiagonalSol1 n (bcDiagA R n mu2) (bcDiagB R n mu1)
          ⟨n - 1 - b.1, by omega⟩),
        bcKernelLinCombo R n (bidiagonalSol2 n (bcDiagA R n mu2) (bcDiagB R n mu1) a)] := by
  have hb := b.isLt
  have hAi : bcDiagA R n mu2 ⟨n - 1 - b.1, by omega⟩ = 0 := by
    simp only [bcDiagA, hmu2]; rw [show n - (n - 1 - b.1) - 1 = b.1 by omega]; ring
  have hBj : bcDiagB R n mu1 a = 0 := by simp only [bcDiagB, hmu1]; ring
  have hli := (linearIndependent_bidiagonalSol1_sol2 (bcDiagA_unique_zero n mu2)
    (bcDiagB_unique_zero n mu1) hAi hBj (Fin.mk_le_mk.mpr (by omega))).map'
    (bcKernelLinCombo R n) (LinearMap.ker_eq_bot.mpr (bcKernelLinCombo_injective hn))
  have hfun : (bcKernelLinCombo R n) ∘
      ![bidiagonalSol1 n (bcDiagA R n mu2) (bcDiagB R n mu1) ⟨n - 1 - b.1, by omega⟩,
        bidiagonalSol2 n (bcDiagA R n mu2) (bcDiagB R n mu1) a] =
      ![bcKernelLinCombo R n (bidiagonalSol1 n (bcDiagA R n mu2) (bcDiagB R n mu1)
          ⟨n - 1 - b.1, by omega⟩),
        bcKernelLinCombo R n (bidiagonalSol2 n (bcDiagA R n mu2) (bcDiagB R n mu1) a)] :=
    funext fun k ↦ by fin_cases k <;> rfl
  rwa [hfun] at hli
/-- Explicit spanning generators of `oddSingularSubspace` in Case `(ii)`. -/
theorem oddSingularSubspace_eq_span_sol1_sol2 {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {mu1 mu2 : R} (a b : Fin n) (hmu1 : mu1 = 2 * (a.1 : R))
    (hmu2 : mu2 = 2 * (b.1 : R)) (hab : n - 1 ≤ a.1 + b.1) :
    oddSingularSubspace R n mu1 mu2 = Submodule.span R
      {bcKernelLinCombo R n (bidiagonalSol1 n (bcDiagA R n mu2) (bcDiagB R n mu1)
        ⟨n - 1 - b.1, by omega⟩),
       bcKernelLinCombo R n (bidiagonalSol2 n (bcDiagA R n mu2) (bcDiagB R n mu1) a)} := by
  have hb := b.isLt; set i₀ : Fin n := ⟨n - 1 - b.1, by omega⟩
  have hAi : bcDiagA R n mu2 i₀ = 0 := by
    simp only [bcDiagA, i₀, hmu2]; rw [show n - (n - 1 - b.1) - 1 = b.1 by omega]; ring
  have hBj : bcDiagB R n mu1 a = 0 := by simp only [bcDiagB, hmu1]; ring
  set eBC := singSubspaceBCEquivBidiagonal hn mu1 mu2
  set s1 := bidiagonalSol1 n (bcDiagA R n mu2) (bcDiagB R n mu1) i₀
  set s2 := bidiagonalSol2 n (bcDiagA R n mu2) (bcDiagB R n mu1) a
  change singSubspaceBC R n mu1 mu2 =
    Submodule.span R {bcKernelLinCombo R n s1, bcKernelLinCombo R n s2}
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · set y := eBC ⟨x, hx⟩
    have hy := bidiagonalSolSubmodule_case1_decomp (bcDiagA_unique_zero n mu2)
      (bcDiagB_unique_zero n mu1) hAi hBj (Fin.mk_le_mk.mpr (by omega)) y
    have hinv : bcKernelLinCombo R n y.1 = x := congrArg Subtype.val (eBC.symm_apply_apply ⟨x, hx⟩)
    rw [← hinv, hy, map_add, map_smul, map_smul]; dsimp only [s1, s2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro x (rfl | rfl)
    exacts [(eBC.symm ⟨s1, bidiagonalSol1_mem hAi⟩).2, (eBC.symm ⟨s2, bidiagonalSol2_mem hBj⟩).2]
/-! ### Section 3.5–3.6: Classification `Theorem \ref{ThMain}` -/
/-- Exact dimension of the even `pgl(2|1)`-singular vector space for `n ≥ 1`. -/
theorem finrank_evenSingularSubspace {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (mu1 mu2 : R) : Module.finrank R (evenSingularSubspace R n mu1 mu2) =
      if ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)
      then 1 else 0 := by
  classical
  rw [evenSingularSubspace_eq_sup, singSubspaceA_eq_bot_of_pos hn, bot_sup_eq]
  exact finrank_singSubspaceD hn mu1 mu2
private lemma not_odd_res_of_even_res {R : Type*} [Field R] [CharZero R] {n : ℕ} {mu1 mu2 : R}
    (h1 : ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)) :
    ¬ ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1 := by
  rintro ⟨a, b, hmu1', hmu2', hab⟩; obtain ⟨k, hmu1, hmu2⟩ := h1; have hk := k.isLt
  have ha : a.1 = k.1 := Nat.cast_injective (by linear_combination (1 / 2 : R) * (hmu1 - hmu1'))
  have hb : b.1 = n - 2 - k.1 := Nat.cast_injective (R := R)
    (by linear_combination (1 / 2 : R) * (hmu2 - hmu2'))
  omega
/-- Classification of $\mathfrak{pgl}(2|1)$-singular vectors for all $n \ge 1$ and
$\mu_1, \mu_2 \in R$ ($\mathrm{char}(R) = 0$): superdimension `(1|1)` in Case `(i)`, `(0|2)` in
Case `(ii)`, and `(0|1)` in Case `(iii)`. -/
theorem pgl21SingularVectors_dim_classification {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (mu1 mu2 : R) :
    (Module.finrank R (evenSingularSubspace R n mu1 mu2),
     Module.finrank R (oddSingularSubspace R n mu1 mu2)) =
      if ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R) then (1, 1)
      else if ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1
        then (0, 2) else (0, 1) := by
  classical
  change (Module.finrank R (evenSingularSubspace R n mu1 mu2),
    Module.finrank R (singSubspaceBC R n mu1 mu2)) = _
  rw [finrank_evenSingularSubspace hn, finrank_singSubspaceBC hn]
  by_cases h1 : ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R)
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (not_odd_res_of_even_res h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
/-- Case `(i)` (`μ₁, μ₂ ∈ 2ℕ`, `μ₁ + μ₂ = 2n - 4`): superdimension `(1|1)`. -/
theorem pgl21SingularVectors_dim_case_i {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {mu1 mu2 : R} (heven : ∃ a b : ℕ, mu1 = 2 * (a : R) ∧ mu2 = 2 * (b : R))
    (hsum : mu1 + mu2 = 2 * (n : R) - 4) :
    (Module.finrank R (evenSingularSubspace R n mu1 mu2),
     Module.finrank R (oddSingularSubspace R n mu1 mu2)) = (1, 1) := by
  have hn2 : 2 ≤ n := by
    obtain ⟨a, b, h1, h2⟩ := heven; by_contra hlt
    have hn1 : (n : R) = 1 := by exact_mod_cast (show n = 1 by omega)
    have : a + b + 1 = 0 := Nat.cast_injective
      (by push_cast; linear_combination (1 / 2 : R) * (hsum - h1 - h2) + hn1)
    omega
  rw [pgl21SingularVectors_dim_classification hn mu1 mu2,
    ite_eq_left ((exists_even_resonance_iff hn mu1 mu2).mpr ⟨hn2, heven, hsum⟩)]
/-- Case `(ii)` (`μ₁ = 2a`, `μ₂ = 2b`, `0 ≤ a, b ≤ n - 1`, `n - 1 ≤ a + b`): `(0|2)`. -/
theorem pgl21SingularVectors_dim_case_ii {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R}
    (hres2 : ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1) :
    (Module.finrank R (evenSingularSubspace R n mu1 mu2),
     Module.finrank R (oddSingularSubspace R n mu1 mu2)) = (0, 2) := by
  rw [pgl21SingularVectors_dim_classification hn mu1 mu2,
    ite_eq_right fun h1 ↦ not_odd_res_of_even_res h1 hres2, ite_eq_left hres2]
/-- Case `(iii)`: outside Cases `(i)` and `(ii)` (`n ≥ 1`), superdimension `(0|1)`. -/
theorem pgl21SingularVectors_dim_case_iii {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {mu1 mu2 : R}
    (hnot1 : ¬ ∃ k : Fin (n - 1), mu1 = 2 * (k.1 : R) ∧ mu2 = 2 * ((n - 2 - k.1 : ℕ) : R))
    (hnot2 : ¬ ∃ a b : Fin n, mu1 = 2 * (a.1 : R) ∧ mu2 = 2 * (b.1 : R) ∧ n - 1 ≤ a.1 + b.1) :
    (Module.finrank R (evenSingularSubspace R n mu1 mu2),
     Module.finrank R (oddSingularSubspace R n mu1 mu2)) = (0, 1) := by
  rw [pgl21SingularVectors_dim_classification hn mu1 mu2, ite_eq_right hnot1, ite_eq_right hnot2]
/-- Boundary case `n = 0`: superdimension `(1|0)` (spanned by `u = v₁ ⊗ v₂`). -/
theorem pgl21SingularVectors_dim_zero {R : Type*} [Field R] [NeZero (2 : R)] (mu1 mu2 : R) :
    (Module.finrank R (evenSingularSubspace R 0 mu1 mu2),
     Module.finrank R (oddSingularSubspace R 0 mu1 mu2)) = (1, 0) := by
  have hz : ∀ x : TensorDegData 0 R, x.1 = 0 → x = 0 := fun x hA ↦
    Prod.ext (funext fun _ ↦ congrFun hA _) (Prod.ext (funext fun i ↦ Fin.elim0 i)
      (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)))
  have hD0 : singSubspaceD R 0 mu1 mu2 = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ hz x ((Submodule.mem_inf.mp hx).1.1 rfl)
  have hodd : oddSingularSubspace R 0 mu1 mu2 = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ hz x ((Submodule.mem_inf.mp hx).1.1 rfl)
  rw [evenSingularSubspace_eq_sup, hD0, sup_bot_eq, finrank_singSubspaceA_zero, hodd, finrank_bot]
/-- Concrete Case `(i)` specialization at `(n, μ₁, μ₂) = (3, 2, 0)`: superdimension `(1|1)`. -/
theorem pgl21SingularVectors_dim_example_three_two_zero :
    (Module.finrank ℚ (evenSingularSubspace ℚ 3 2 0),
     Module.finrank ℚ (oddSingularSubspace ℚ 3 2 0)) = (1, 1) :=
  pgl21SingularVectors_dim_case_i (by omega) ⟨1, 0, by norm_num, by norm_num⟩ (by norm_num)
/-- Concrete Case `(iii)` specialization at `(n, μ₁, μ₂) = (3, 0, 0)`: superdimension `(0|1)`. -/
theorem pgl21SingularVectors_dim_example_three_zero_zero :
    (Module.finrank ℚ (evenSingularSubspace ℚ 3 0 0),
     Module.finrank ℚ (oddSingularSubspace ℚ 3 0 0)) = (0, 1) := by
  refine pgl21SingularVectors_dim_case_iii (by omega) ?_ ?_
  · rintro ⟨⟨k, hk⟩, h1, h2⟩; interval_cases k <;> norm_num at *
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h1, h2, hab⟩; interval_cases a <;> interval_cases b <;> norm_num at *
/-- Concrete Case `(ii)` specialization at `(n, μ₁, μ₂) = (3, 2, 2)`: superdimension `(0|2)`. -/
theorem pgl21SingularVectors_dim_example_three_two_two :
    (Module.finrank ℚ (evenSingularSubspace ℚ 3 2 2),
     Module.finrank ℚ (oddSingularSubspace ℚ 3 2 2)) = (0, 2) :=
  pgl21SingularVectors_dim_case_ii (by omega) ⟨1, 1, by norm_num, by norm_num, by omega⟩
end SubspaceAnalysis
/-! ### Section 3.6: Associative Star-Product Open Problem (`\eqref{A111}`) -/
section Pgl21StarProduct
/-- Direct sum `F_• = ⊕_{w : R} F_w` of all `vect(1|1)` weighted-density spaces (and
parity-reversed `Π(F_•)`), modeled over `DividedPowerGrassmann R 1 1`. -/
abbrev VectDensityDirectSum (R : Type*) [CommRing R] :=
  DirectSum R (fun _ : R ↦ DividedPowerGrassmann R 1 1)
private noncomputable def dpParitySign (R : Type*) [CommRing R] :
    DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  proj (dpGrassmannGrading R 1 1) 0 - proj (dpGrassmannGrading R 1 1) 1
private lemma dpParitySign_of_mem {R : Type*} [CommRing R] {a : ZMod 2}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a) :
    dpParitySign R f = koszulSign 1 a • f := by
  dsimp only [dpParitySign, LinearMap.sub_apply]; rcases eq_zero_or_eq_one a with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), sub_zero, koszulSign_zero_right,
      one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, zero_sub, koszulSign_one_one,
      Units.neg_smul, one_smul]
private lemma map_units_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (L : M →ₗ[R] N) (u : ℤˣ) (x : M) : L (u • x) = u • L x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_mul_left {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma add_add_add_comm_helper {G : Type*} [AddCommGroup G] (a₁ a₂ b₁ b₂ : G) :
    (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) := by abel
private lemma smul_sum_helper {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (c : R) (s : Finset ℕ) (f : ℕ → A) : c • (∑ k ∈ s, f k) = ∑ k ∈ s, c • f k := Finset.smul_sum
private lemma sum_add_helper {A : Type*} [AddCommGroup A] (s : Finset ℕ) (f g : ℕ → A) :
    (∑ k ∈ s, f k) + (∑ k ∈ s, g k) = ∑ k ∈ s, (f k + g k) := Finset.sum_add_distrib.symm
private lemma dp_smul_mul {R : Type*} [CommRing R] (c : R) (x y : DividedPowerGrassmann R 1 1) :
    (c • x) * y = c • (x * y) := Algebra.smul_mul_assoc c x y
private lemma dp_mul_smul {R : Type*} [CommRing R] (c : R) (x y : DividedPowerGrassmann R 1 1) :
    x * (c • y) = c • (x * y) := Algebra.mul_smul_comm c x y
/-- Even `pgl(2|1)` Gordan-Rankin-Cohen bidifferential operator `⟦f, g⟧_{g, n}` (`(A, D)`). -/
noncomputable def pgl21GRCBracketEven (R : Type*) [CommRing R] (n : ℕ) (A D : ℕ → R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  LinearMap.mk₂ R
    (fun f g ↦ (∑ k ∈ Finset.range (n + 1),
        A k • (((specialDeriv R (Sum.inl 0) ^ k) f) * ((specialDeriv R (Sum.inl 0) ^ (n - k)) g))) +
      (∑ k ∈ Finset.range (n - 1),
        D k • (((specialDeriv R (Sum.inl 0) ^ k) (specialDeriv R (Sum.inr 0) (dpParitySign R f))) *
          ((specialDeriv R (Sum.inl 0) ^ (n - 2 - k)) (specialDeriv R (Sum.inr 0) g)))))
    (fun f₁ f₂ g ↦ by
      simp only [map_add, add_mul, smul_add]
      rw [← sum_add_helper, ← sum_add_helper, add_add_add_comm_helper])
    (fun c f g ↦ by
      simp only [map_smul, dp_smul_mul, smul_add, smul_sum_helper]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm])
    (fun f g₁ g₂ ↦ by
      simp only [map_add, mul_add, smul_add]
      rw [← sum_add_helper, ← sum_add_helper, add_add_add_comm_helper])
    (fun c f g ↦ by
      simp only [map_smul, dp_mul_smul, smul_add, smul_sum_helper]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm])
/-- Odd `pgl(2|1)` Gordan-Rankin-Cohen bidifferential operator `⟦f, g⟧_{g, n}` (`(B, C)`). -/
noncomputable def pgl21GRCBracketOdd (R : Type*) [CommRing R] (n : ℕ) (B C : ℕ → R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  LinearMap.mk₂ R
    (fun f g ↦ ∑ k ∈ Finset.range n,
      (B k • (((specialDeriv R (Sum.inl 0) ^ k) (specialDeriv R (Sum.inr 0) f)) *
          ((specialDeriv R (Sum.inl 0) ^ (n - 1 - k)) g)) +
        C k • (((specialDeriv R (Sum.inl 0) ^ k) (dpParitySign R f)) *
          ((specialDeriv R (Sum.inl 0) ^ (n - 1 - k)) (specialDeriv R (Sum.inr 0) g)))))
    (fun f₁ f₂ g ↦ by
      simp only [map_add, add_mul, smul_add]; rw [sum_add_helper]
      exact Finset.sum_congr rfl fun _ _ ↦ add_add_add_comm_helper _ _ _ _)
    (fun c f g ↦ by
      simp only [map_smul, dp_smul_mul, smul_add, smul_sum_helper]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm (B k) c, smul_comm (C k) c])
    (fun f g₁ g₂ ↦ by
      simp only [map_add, mul_add, smul_add]; rw [sum_add_helper]
      exact Finset.sum_congr rfl fun _ _ ↦ add_add_add_comm_helper _ _ _ _)
    (fun c f g ↦ by
      simp only [map_smul, dp_mul_smul, smul_add, smul_sum_helper]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm (B k) c, smul_comm (C k) c])
/-- At order `n = 0`, `pgl21GRCBracketEven R 0 A D f g = A 0 • (f * g)`. -/
@[simp] theorem pgl21GRCBracketEven_zero {R : Type*} [CommRing R] (A D : ℕ → R)
    (f g : DividedPowerGrassmann R 1 1) : pgl21GRCBracketEven R 0 A D f g = A 0 • (f * g) := by
  dsimp only [pgl21GRCBracketEven, LinearMap.mk₂_apply]; simp [Finset.range_one]
/-- Formula for `pgl21GRCBracketEven` on homogeneous `f ∈ dpGrassmannGrading R 1 1 a`. -/
theorem pgl21GRCBracketEven_apply_of_mem {R : Type*} [CommRing R] {a : ZMod 2}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a) (n : ℕ) (A D : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) : pgl21GRCBracketEven R n A D f g =
      (∑ k ∈ Finset.range (n + 1),
        A k • (((specialDeriv R (Sum.inl 0) ^ k) f) * ((specialDeriv R (Sum.inl 0) ^ (n - k)) g))) +
      (∑ k ∈ Finset.range (n - 1), D k • (koszulSign 1 a •
        (((specialDeriv R (Sum.inl 0) ^ k) (specialDeriv R (Sum.inr 0) f)) *
          ((specialDeriv R (Sum.inl 0) ^ (n - 2 - k)) (specialDeriv R (Sum.inr 0) g))))) := by
  dsimp only [pgl21GRCBracketEven, LinearMap.mk₂_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [dpParitySign_of_mem hf, map_units_smul, map_units_smul, units_smul_mul_left]
/-- Formula for `pgl21GRCBracketOdd` on homogeneous `f ∈ dpGrassmannGrading R 1 1 a`. -/
theorem pgl21GRCBracketOdd_apply_of_mem {R : Type*} [CommRing R] {a : ZMod 2}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a) (n : ℕ) (B C : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) : pgl21GRCBracketOdd R n B C f g =
      ∑ k ∈ Finset.range n, (B k • (((specialDeriv R (Sum.inl 0) ^ k)
          (specialDeriv R (Sum.inr 0) f)) * ((specialDeriv R (Sum.inl 0) ^ (n - 1 - k)) g)) +
        C k • (koszulSign 1 a • (((specialDeriv R (Sum.inl 0) ^ k) f) *
          ((specialDeriv R (Sum.inl 0) ^ (n - 1 - k)) (specialDeriv R (Sum.inr 0) g))))) := by
  dsimp only [pgl21GRCBracketOdd, LinearMap.mk₂_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [dpParitySign_of_mem hf, map_units_smul, units_smul_mul_left]
/-- Strict upper bound on the `x`-divided-power degree of `f ∈ Λ_R(1, 1)`. -/
noncomputable def xDegreeBound {R : Type*} [CommRing R] (f : DividedPowerGrassmann R 1 1) : ℕ :=
  ((dpGrassmannBasis R 1 1).repr f).support.sup (fun p ↦ p.1 0) + 1
private lemma specialDeriv_inl_pow_monomial {R : Type*} [CommRing R]
    (α : Fin 1 → ℕ) (u : Finset (Fin 1)) (k : ℕ) :
    (specialDeriv R (Sum.inl 0) ^ k) (dpGrassmannMonomial R α u) =
      if k ≤ α 0 then dpGrassmannMonomial R (fun _ ↦ α 0 - k) u else 0 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact congrArg (fun β ↦ dpGrassmannMonomial R β u) (by ext i; fin_cases i; simp)
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; split_ifs with hk1 hk2 hk2
    · rw [specialDeriv_inl_monomial, ite_eq_left_iff.mpr (fun h ↦ by omega)]
      exact congrArg (fun β ↦ dpGrassmannMonomial R β u) (by ext i; fin_cases i; simp [Nat.sub_sub])
    · rw [specialDeriv_inl_monomial, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · omega
    · simp
/-- For `k ≥ xDegreeBound f`, `(∂_x)^k f = 0`. -/
theorem specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le {R : Type*} [CommRing R]
    {f : DividedPowerGrassmann R 1 1} {k : ℕ} (hk : xDegreeBound f ≤ k) :
    (specialDeriv R (Sum.inl 0) ^ k) f = 0 := by
  rw [← (dpGrassmannBasis R 1 1).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hle := Finset.le_sup (f := fun q : (Fin 1 → ℕ) × Finset (Fin 1) ↦ q.1 0) hp
  change ((dpGrassmannBasis R 1 1).repr f).support.sup (fun q ↦ q.1 0) + 1 ≤ k at hk
  rw [map_smul, dpGrassmannBasis_apply, specialDeriv_inl_pow_monomial,
    ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero]
private lemma specialDeriv_inl_pow_specialDeriv_inr {R : Type*} [CommRing R] (k : ℕ)
    (f : DividedPowerGrassmann R 1 1) : (specialDeriv R (Sum.inl 0) ^ k)
      (specialDeriv R (Sum.inr 0) f) = specialDeriv R (Sum.inr 0)
        ((specialDeriv R (Sum.inl 0) ^ k) f) := by
  have hcomm : ∀ u : DividedPowerGrassmann R 1 1,
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr 0) u) =
        specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) u) := fun u ↦ by
    simpa [varParity_inl, koszulSign_zero_left] using
      specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0) u
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hcomm, mul_apply_eq_comp]
private lemma xDegreeBound_dpParitySign_le {R : Type*} [CommRing R]
    (f : DividedPowerGrassmann R 1 1) : xDegreeBound (dpParitySign R f) ≤ xDegreeBound f := by
  refine Nat.add_le_add_right (Finset.sup_mono fun p hp ↦ ?_) 1
  dsimp only [dpParitySign, LinearMap.sub_apply] at hp
  rw [map_sub] at hp; rcases Finset.mem_union.mp (Finsupp.support_sub hp) with hp0 | hp1
  · rw [Finsupp.mem_support_iff, repr_proj_dpGrassmannGrading (R := R) 0 f p.1 p.2] at hp0
    rw [Finsupp.mem_support_iff]; split_ifs at hp0; exacts [hp0, absurd rfl hp0]
  · rw [Finsupp.mem_support_iff, repr_proj_dpGrassmannGrading (R := R) 1 f p.1 p.2] at hp1
    rw [Finsupp.mem_support_iff]; split_ifs at hp1; exacts [hp1, absurd rfl hp1]
/-- Vanishing of `pgl21GRCBracketEven` for `n > xDegreeBound f + xDegreeBound g + 2`. -/
theorem pgl21GRCBracketEven_eq_zero_of_bound_lt {R : Type*} [CommRing R]
    (A D : ℕ → R) {f g : DividedPowerGrassmann R 1 1} {n : ℕ}
    (hn : xDegreeBound f + xDegreeBound g + 2 < n) : pgl21GRCBracketEven R n A D f g = 0 := by
  dsimp only [pgl21GRCBracketEven, LinearMap.mk₂_apply]
  have hs1 : ∑ k ∈ Finset.range (n + 1), A k •
      (((specialDeriv R (Sum.inl 0) ^ k) f) * ((specialDeriv R (Sum.inl 0) ^ (n - k)) g)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk; by_cases hfk : xDegreeBound f ≤ k
    · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le hfk, zero_mul, smul_zero]
    · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le (show xDegreeBound g ≤ n - k by omega),
        mul_zero, smul_zero]
  have hs2 : ∑ k ∈ Finset.range (n - 1), D k •
      (((specialDeriv R (Sum.inl 0) ^ k) (specialDeriv R (Sum.inr 0) (dpParitySign R f))) *
        ((specialDeriv R (Sum.inl 0) ^ (n - 2 - k)) (specialDeriv R (Sum.inr 0) g))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [specialDeriv_inl_pow_specialDeriv_inr, specialDeriv_inl_pow_specialDeriv_inr]
    by_cases hfk : xDegreeBound f ≤ k
    · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le
        ((xDegreeBound_dpParitySign_le f).trans hfk), map_zero, zero_mul, smul_zero]
    · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le
        (show xDegreeBound g ≤ n - 2 - k by omega), map_zero, mul_zero, smul_zero]
  rw [hs1, hs2, add_zero]
/-- Vanishing of `pgl21GRCBracketOdd` for `n > xDegreeBound f + xDegreeBound g + 2`. -/
theorem pgl21GRCBracketOdd_eq_zero_of_bound_lt {R : Type*} [CommRing R]
    (B C : ℕ → R) {f g : DividedPowerGrassmann R 1 1} {n : ℕ}
    (hn : xDegreeBound f + xDegreeBound g + 2 < n) : pgl21GRCBracketOdd R n B C f g = 0 := by
  dsimp only [pgl21GRCBracketOdd, LinearMap.mk₂_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [specialDeriv_inl_pow_specialDeriv_inr, specialDeriv_inl_pow_specialDeriv_inr]
  by_cases hfk : xDegreeBound f ≤ k
  · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le hfk,
      specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le ((xDegreeBound_dpParitySign_le f).trans hfk),
      map_zero, zero_mul, zero_mul, smul_zero, smul_zero, add_zero]
  · rw [specialDeriv_inl_pow_eq_zero_of_xDegreeBound_le (show xDegreeBound g ≤ n - 1 - k by omega),
      map_zero, mul_zero, mul_zero, smul_zero, smul_zero, add_zero]
private lemma finset_sum_lof_eq_of_bound {R : Type*} [CommRing R] [DecidableEq R] (idx : ℕ → R)
    (F : ℕ → DividedPowerGrassmann R 1 1) {M N : ℕ} (hMN : M ≤ N) (hv : ∀ n, M ≤ n → F n = 0) :
    (∑ n ∈ Finset.range M, DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) (idx n)
      (F n)) = ∑ n ∈ Finset.range N,
        DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) (idx n) (F n) :=
  Finset.sum_subset (Finset.range_mono hMN) fun n _ hmem ↦ by
    rw [Finset.mem_range, not_lt] at hmem; rw [hv n hmem, map_zero]
private noncomputable def mkLocallyFiniteStarComponent {R : Type*} [CommRing R] [DecidableEq R]
    (c : ℕ → R) (w₁ w₂ : R) (op : ℕ → DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1)
    (hvanish : ∀ (f g : DividedPowerGrassmann R 1 1) (n : ℕ),
      xDegreeBound f + xDegreeBound g + 2 < n → op n f g = 0) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] VectDensityDirectSum R :=
  let S := fun f g M ↦ ∑ n ∈ Finset.range M, DirectSum.lof R R
    (fun _ : R ↦ DividedPowerGrassmann R 1 1) (w₁ + w₂ + (n : ℕ)) (c n • op n f g)
  have hS : ∀ f g {N}, xDegreeBound f + xDegreeBound g + 3 ≤ N →
      S f g (xDegreeBound f + xDegreeBound g + 3) = S f g N := fun f g _ hN ↦
    finset_sum_lof_eq_of_bound _ _ hN fun n hn ↦ by rw [hvanish f g n (by omega), smul_zero]
  LinearMap.mk₂ R (fun f g ↦ S f g (xDegreeBound f + xDegreeBound g + 3))
    (fun f₁ f₂ g ↦ by
      set N := max (xDegreeBound (f₁ + f₂)) (max (xDegreeBound f₁) (xDegreeBound f₂)) +
        xDegreeBound g + 3
      rw [hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add])
    (fun a f g ↦ by
      set N := max (xDegreeBound (a • f)) (xDegreeBound f) + xDegreeBound g + 3
      rw [hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega), Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_comm (c n) a])
    (fun f g₁ g₂ ↦ by
      set N := xDegreeBound f +
        max (xDegreeBound (g₁ + g₂)) (max (xDegreeBound g₁) (xDegreeBound g₂)) + 3
      rw [hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_add, smul_add])
    (fun a f g ↦ by
      set N := xDegreeBound f + max (xDegreeBound (a • g)) (xDegreeBound g) + 3
      rw [hS _ _ (N := N) (by omega), hS _ _ (N := N) (by omega), Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [map_smul, smul_comm (c n) a])
/-- Homogeneous `(w₁, w₂)` component of the even `pgl(2|1)` GRC star product. -/
noncomputable def pgl21EvenStarComponent {R : Type*} [CommRing R] [DecidableEq R]
    (r : ℕ → R) (A D : R → R → ℕ → ℕ → R) (w₁ w₂ : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] VectDensityDirectSum R :=
  mkLocallyFiniteStarComponent r w₁ w₂ (fun n ↦ pgl21GRCBracketEven R n (A w₁ w₂ n) (D w₁ w₂ n))
    (fun _ _ _ hn ↦ pgl21GRCBracketEven_eq_zero_of_bound_lt _ _ hn)
/-- Homogeneous `(w₁, w₂)` component of the odd-shifted `pgl(2|1)` GRC star product. -/
noncomputable def pgl21OddStarComponent {R : Type*} [CommRing R] [DecidableEq R]
    (s : ℕ → R) (B C : R → R → ℕ → ℕ → R) (w₁ w₂ : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] VectDensityDirectSum R :=
  mkLocallyFiniteStarComponent s w₁ w₂ (fun n ↦ pgl21GRCBracketOdd R n (B w₁ w₂ n) (C w₁ w₂ n))
    (fun _ _ _ hn ↦ pgl21GRCBracketOdd_eq_zero_of_bound_lt _ _ hn)
/-- Locally-finite graded bilinear star-product candidate `f * g = ∑_{n ∈ ℕ} r_n ⟦f, g⟧_{g, n}` on
`F_• = ⊕_{w : R} F_w` built from even `pgl(2|1)` GRC operators. -/
noncomputable def pgl21EvenStarProduct (R : Type*) [CommRing R]
    (r : ℕ → R) (A D : R → R → ℕ → ℕ → R) :
    VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R :=
  let _ : DecidableEq R := Classical.typeDecidableEq R
  DirectSum.toModule R R (VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R) fun w₁ ↦
    LinearMap.flip (DirectSum.toModule R R (DividedPowerGrassmann R 1 1 →ₗ[R]
      VectDensityDirectSum R) fun w₂ ↦ (pgl21EvenStarComponent r A D w₁ w₂).flip)
/-- Locally-finite graded bilinear star-product candidate `f * g = ∑_{n ∈ ℕ} s_n ⟦f, g⟧_{g, n}` on
`Π(F_•)` built from odd `pgl(2|1)` GRC operators. -/
noncomputable def pgl21OddStarProduct (R : Type*) [CommRing R]
    (s : ℕ → R) (B C : R → R → ℕ → ℕ → R) :
    VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R :=
  let _ : DecidableEq R := Classical.typeDecidableEq R
  DirectSum.toModule R R (VectDensityDirectSum R →ₗ[R] VectDensityDirectSum R) fun w₁ ↦
    LinearMap.flip (DirectSum.toModule R R (DividedPowerGrassmann R 1 1 →ₗ[R]
      VectDensityDirectSum R) fun w₂ ↦ (pgl21OddStarComponent s B C w₁ w₂).flip)
/-- Associativity predicate for the even `pgl(2|1)` GRC star product on `F_• = ⊕_{w : R} F_w`. -/
def IsAssociativePgl21StarProduct (R : Type*) [CommRing R]
    (r : ℕ → R) (A D : R → R → ℕ → ℕ → R) : Prop :=
  ∀ f g h : VectDensityDirectSum R,
    pgl21EvenStarProduct R r A D (pgl21EvenStarProduct R r A D f g) h =
      pgl21EvenStarProduct R r A D f (pgl21EvenStarProduct R r A D g h)
/-- Associativity predicate for the odd-shifted `pgl(2|1)` GRC star product on `Π(F_•)`. -/
def IsAssociativeOddPgl21StarProduct (R : Type*) [CommRing R]
    (s : ℕ → R) (B C : R → R → ℕ → ℕ → R) : Prop :=
  ∀ f g h : VectDensityDirectSum R,
    pgl21OddStarProduct R s B C (pgl21OddStarProduct R s B C f g) h =
      pgl21OddStarProduct R s B C f (pgl21OddStarProduct R s B C g h)
/-- Base-case witness: the zero-order graded multiplication (`r = Pi.single 0 1`, `A _ _ 0 0 = 1`,
`D = 0`) defines an associative star product on `F_• = ⊕_{w : R} F_w`. -/
theorem isAssociativePgl21StarProduct_zero_order (R : Type*) [CommRing R] :
    IsAssociativePgl21StarProduct R (Pi.single 0 1) (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0) := by
  let _ : DecidableEq R := Classical.typeDecidableEq R
  have hlof : ∀ (w₁ w₂ : R) (u v : DividedPowerGrassmann R 1 1),
      pgl21EvenStarProduct R (Pi.single 0 (1 : R)) (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0)
        (DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w₁ u)
        (DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w₂ v) =
      DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) (w₁ + w₂) (u * v) := by
    intro w₁ w₂ u v; dsimp only [pgl21EvenStarProduct]
    rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]
    dsimp only [pgl21EvenStarComponent, mkLocallyFiniteStarComponent, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single 0 (fun n _ hn0 ↦ by simp [Pi.single_eq_of_ne hn0])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0),
      Nat.cast_zero, add_zero, Pi.single_eq_same (M := fun _ : ℕ ↦ R), one_smul,
      pgl21GRCBracketEven_zero, one_smul]
  have hof : ∀ (w : R) (u : DividedPowerGrassmann R 1 1),
      DirectSum.of (fun _ : R ↦ DividedPowerGrassmann R 1 1) w u =
        DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w u := fun _ _ ↦ rfl
  intro f g h; induction f using DirectSum.induction_on with
  | zero => simp
  | of w₁ u => induction g using DirectSum.induction_on with
    | zero => simp
    | of w₂ v => induction h using DirectSum.induction_on with
      | zero => simp
      | of w₃ z => simp only [hof, hlof, add_assoc, mul_assoc]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
end Pgl21StarProduct
end
end Papers.arxiv_2603_08280
