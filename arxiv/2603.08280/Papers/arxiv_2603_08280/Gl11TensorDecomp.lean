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

public import Papers.arxiv_2603_08280.Gl11Modules

/-!
# Tensor-Product Decompositions of Kac-Type $\mathfrak{gl}(1|1)$-Modules

Formalization of Section 3.3 (`\label{4cases}`, eqs. `\eqref{subsp}`, `\eqref{dir2}`,
`\eqref{simi}`) of V. Bovdi and D. Leites, *Gordan-Rankin-Cohen operators on the spaces of
weighted densities in superdimension $1\vert 1$* (`arXiv:2603.08280v2`), proved under standard
Lean axioms.

## Main declarations

- `tensor_case1`, `tensor_case2_left`, `tensor_case2_right`: Cases `(i)` and `(ii)`.
- `isGl11Supermodule_piKac`, `piKac_irreducible_of_ne_zero`, `tensor_case3_highest_weight_iff`,
  `tensor_case3_decomp`, `tensor_case3_summands_irreducible`: Case `(iii)` ($\lambda \sigma \neq 0,
  \lambda + \sigma \neq 0$), direct-sum decomposition into two irreducible supermodules.
- `gl11QuotientAction`, `tensor_case4_diagram_and_indecomposable`,
  `tensor_case4_sl11_trivial_subquotients`: Case `(iv)` ($\lambda \sigma \neq 0,
  \lambda + \sigma = 0$), 4D indecomposable gluing and $\mathfrak{sl}(1|1)$-trivial subquotients.
-/

namespace Papers.arxiv_2603_08280

open Superalgebra LieSuperalgebra
open scoped TensorProduct

public section

/-! ### Section 3.3: Tensor-product decompositions -/

section TensorDecompositions

private lemma kac_pair_split {R : Type*} [CommRing R] (x0 x1 : R) :
    (x0, x1) = (x0, (0 : R)) + ((0 : R), x1) := Prod.ext (by simp) (by simp)
private lemma kac_fst_mem_zero {R : Type*} [CommRing R] (x0 : R) :
    (x0, (0 : R)) ∈ kacGrading R 0 := mem_kacGrading_zero_iff.mpr rfl
private lemma kac_snd_mem_one {R : Type*} [CommRing R] (x1 : R) :
    ((0 : R), x1) ∈ kacGrading R 1 := mem_kacGrading_one_iff.mpr rfl

variable (R : Type*) [Field R] [NeZero (2 : R)]

/-- The `gl(1|1)`-action on `M^{λ;μ} ⊗_R M^{σ;ρ}`. -/
noncomputable def kacTensorAct (lam mu sig rho : R) :
    gl11Submodule R →ₗ[R] (((R × R) ⊗[R] (R × R)) →ₗ[R] ((R × R) ⊗[R] (R × R))) :=
  gl11TensorAction (kacGrading R) (kacAction R lam mu) (kacAction R sig rho)

omit [NeZero (2 : R)] in
private lemma kac_tmul_expand (x0 x1 y0 y1 : R) :
    (x0, x1) ⊗ₜ[R] (y0, y1) =
      (x0 * y0) • ((1, 0) ⊗ₜ[R] (1, 0)) + (x1 * y0) • ((0, 1) ⊗ₜ[R] (1, 0)) +
      (x0 * y1) • ((1, 0) ⊗ₜ[R] (0, 1)) + (x1 * y1) • ((0, 1) ⊗ₜ[R] (0, 1)) := by
  rw [kac_pair_split x0 x1, kac_pair_split y0 y1, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_add,
    show (x0, (0 : R)) = x0 • ((1, 0) : R × R) by ext <;> simp,
    show ((0 : R), x1) = x1 • ((0, 1) : R × R) by ext <;> simp,
    show (y0, (0 : R)) = y0 • ((1, 0) : R × R) by ext <;> simp,
    show ((0 : R), y1) = y1 • ((0, 1) : R × R) by ext <;> simp]
  simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]; module

omit [NeZero (2 : R)] in
private lemma tmul_fst_zero (a : R) (q : R × R) : (a, (0 : R)) ⊗ₜ[R] q = a • ((1, 0) ⊗ₜ[R] q) := by
  rw [show (a, (0 : R)) = a • ((1, 0) : R × R) by ext <;> simp, TensorProduct.smul_tmul']
omit [NeZero (2 : R)] in
private lemma tmul_zero_snd (a : R) (q : R × R) : ((0 : R), a) ⊗ₜ[R] q = a • ((0, 1) ⊗ₜ[R] q) := by
  rw [show ((0 : R), a) = a • ((0, 1) : R × R) by ext <;> simp, TensorProduct.smul_tmul']
omit [NeZero (2 : R)] in
private lemma snd_tmul_fst_zero (p : R × R) (a : R) :
    p ⊗ₜ[R] (a, (0 : R)) = a • (p ⊗ₜ[R] (1, 0)) := by
  rw [show (a, (0 : R)) = a • ((1, 0) : R × R) by ext <;> simp, TensorProduct.tmul_smul]
omit [NeZero (2 : R)] in
private lemma snd_tmul_zero_snd (p : R × R) (a : R) :
    p ⊗ₜ[R] ((0 : R), a) = a • (p ⊗ₜ[R] (0, 1)) := by
  rw [show ((0 : R), a) = a • ((0, 1) : R × R) by ext <;> simp, TensorProduct.tmul_smul]
omit [NeZero (2 : R)] in
private lemma XMinusEl_mem : XMinusEl ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 1 :=
  XMinus_mem_wittGrading
omit [NeZero (2 : R)] in
private lemma H1El_mem : H1El ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 0 :=
  H1_mem_wittGrading
omit [NeZero (2 : R)] in
private lemma H2El_mem : H2El ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 0 :=
  H2_mem_wittGrading
omit [NeZero (2 : R)] in
private lemma XPlusEl_mem : XPlusEl ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 1 :=
  XPlus_mem_wittGrading

private lemma kacTensorAct_XMinus_tmul (lam mu sig rho x0 x1 y0 y1 : R) :
    kacTensorAct R lam mu sig rho XMinusEl ((x0, x1) ⊗ₜ[R] (y0, y1)) =
      (0, x0) ⊗ₜ[R] (y0, y1) + (x0, 0) ⊗ₜ[R] (0, y0) - (0, x1) ⊗ₜ[R] (0, y0) := by
  rw [kac_pair_split x0 x1, kac_pair_split y0 y1, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_add, kacTensorAct, map_add, map_add, map_add,
    gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_fst_mem_zero x0) (y0, (0 : R)),
    gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_fst_mem_zero x0) ((0 : R), y1),
    gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_snd_mem_one x1) (y0, (0 : R)),
    gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_snd_mem_one x1) ((0 : R), y1)]
  simp only [kacAction_XMinus, koszulSign_zero_right, koszulSign_one_one, one_smul,
    Units.neg_smul, Prod.mk_zero_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  rw [TensorProduct.tmul_add]; module

private lemma kacTensorAct_XPlus_tmul (lam mu sig rho x0 x1 y0 y1 : R) :
    kacTensorAct R lam mu sig rho XPlusEl ((x0, x1) ⊗ₜ[R] (y0, y1)) =
      (lam * x1, 0) ⊗ₜ[R] (y0, y1) + (x0, 0) ⊗ₜ[R] (sig * y1, 0) -
        (0, x1) ⊗ₜ[R] (sig * y1, 0) := by
  rw [kac_pair_split x0 x1, kac_pair_split y0 y1, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_add, kacTensorAct, map_add, map_add, map_add,
    gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_fst_mem_zero x0) (y0, (0 : R)),
    gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_fst_mem_zero x0) ((0 : R), y1),
    gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_snd_mem_one x1) (y0, (0 : R)),
    gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_snd_mem_one x1) ((0 : R), y1)]
  simp only [kacAction_XPlus, koszulSign_zero_right, koszulSign_one_one, one_smul,
    Units.neg_smul, mul_zero, Prod.mk_zero_zero, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add]
  rw [add_add_add_comm, ← TensorProduct.tmul_add, ← kac_pair_split y0 y1]; module

private lemma kacTensorAct_H1_tmul (lam mu sig rho x0 x1 y0 y1 : R) :
    kacTensorAct R lam mu sig rho H1El ((x0, x1) ⊗ₜ[R] (y0, y1)) =
      (((lam + mu) / 2) * x0, (((lam + mu) / 2) - 1) * x1) ⊗ₜ[R] (y0, y1) +
        (x0, x1) ⊗ₜ[R] (((sig + rho) / 2) * y0, (((sig + rho) / 2) - 1) * y1) := by
  rw [kac_pair_split x0 x1, TensorProduct.add_tmul, kacTensorAct, map_add,
    gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (kac_fst_mem_zero x0) (y0, y1),
    gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (kac_snd_mem_one x1) (y0, y1)]
  simp only [kacAction_H1, koszulSign_zero_left, one_smul, mul_zero]
  rw [add_add_add_comm, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
    ← kac_pair_split x0 x1, ← kac_pair_split (((lam + mu) / 2) * x0) ((((lam + mu) / 2) - 1) * x1)]

private lemma kacTensorAct_H2_tmul (lam mu sig rho x0 x1 y0 y1 : R) :
    kacTensorAct R lam mu sig rho H2El ((x0, x1) ⊗ₜ[R] (y0, y1)) =
      (((lam - mu) / 2) * x0, (((lam - mu) / 2) + 1) * x1) ⊗ₜ[R] (y0, y1) +
        (x0, x1) ⊗ₜ[R] (((sig - rho) / 2) * y0, (((sig - rho) / 2) + 1) * y1) := by
  rw [kac_pair_split x0 x1, TensorProduct.add_tmul, kacTensorAct, map_add,
    gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (kac_fst_mem_zero x0) (y0, y1),
    gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (kac_snd_mem_one x1) (y0, y1)]
  simp only [kacAction_H2, koszulSign_zero_left, one_smul, mul_zero]
  rw [add_add_add_comm, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
    ← kac_pair_split x0 x1, ← kac_pair_split (((lam - mu) / 2) * x0) ((((lam - mu) / 2) + 1) * x1)]

/-! #### Case `(i)` and Case `(ii)` -/

/-- Tensor product of trivial-central-charge modules (`λ = σ = 0`):
`irr(M^{0;μ}) ⊗ irr(M^{0;ρ}) ≃ V^{0;μ} ⊗ V^{0;ρ}` has dimension `1` and is
`gl(1|1)`-equivariant to `V^{0;μ+ρ}`. -/
theorem tensor_case1 (mu rho : R) :
    let act := gl11TensorAction (purelyEvenGrading R R)
      (weight1DAction R 0 mu) (weight1DAction R 0 rho)
    Module.finrank R (R ⊗[R] R) = 1 ∧
      ∀ (X : gl11Submodule R) (t : R ⊗[R] R),
        TensorProduct.lid R R (act X t) =
          weight1DAction R 0 (mu + rho) X (TensorProduct.lid R R t) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  dsimp only; refine ⟨by rw [(TensorProduct.lid R R).finrank_eq, Module.finrank_self], fun X t ↦ ?_⟩
  refine gl11_equivariant_of_generators
    (gl11TensorAction (purelyEvenGrading R R) (weight1DAction R 0 mu) (weight1DAction R 0 rho))
    (weight1DAction R 0 (mu + rho)) (TensorProduct.lid R R).toLinearMap ?_ ?_ ?_ ?_ X t
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r s =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (mem_purelyEvenGrading_zero R R r)]
      simp
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r s =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (mem_purelyEvenGrading_zero R R r)]
      simp only [weight1DAction_H1, zero_add, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_add, smul_eq_mul]; ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r s =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (mem_purelyEvenGrading_zero R R r)]
      simp only [weight1DAction_H2, zero_sub, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_add, smul_eq_mul]; ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r s =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (mem_purelyEvenGrading_zero R R r)]
      simp
    | add a b iha ihb => simp only [map_add, iha, ihb]

/-- Left mixed tensor product (`λ = 0` and `σ ≠ 0`): `V^{0;μ} ⊗ M^{σ;ρ} ≃ M^{σ;ρ+μ}` is an
irreducible `gl(1|1)`-module. -/
theorem tensor_case2_left (mu sig rho : R) (hsig : sig ≠ 0) :
    let act := gl11TensorAction (purelyEvenGrading R R)
      (weight1DAction R 0 mu) (kacAction R sig rho)
    IsSimpleGl11Module (kacAction R sig (rho + mu)) ∧
      ∀ (X : gl11Submodule R) (t : R ⊗[R] (R × R)),
        TensorProduct.lid R (R × R) (act X t) =
          kacAction R sig (rho + mu) X (TensorProduct.lid R (R × R) t) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  dsimp only; refine ⟨kac_irreducible_of_ne_zero sig (rho + mu) hsig, fun X t ↦ ?_⟩
  refine gl11_equivariant_of_generators
    (gl11TensorAction (purelyEvenGrading R R) (weight1DAction R 0 mu) (kacAction R sig rho))
    (kacAction R sig (rho + mu)) (TensorProduct.lid R (R × R)).toLinearMap ?_ ?_ ?_ ?_ X t
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r p =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (mem_purelyEvenGrading_zero R R r) p]
      simp [koszulSign_zero_right]
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r p =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (mem_purelyEvenGrading_zero R R r) p]
      simp only [weight1DAction_H1, kacAction_H1, zero_add, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_add]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] <;> field_simp <;> ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r p =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (mem_purelyEvenGrading_zero R R r) p]
      simp only [weight1DAction_H2, kacAction_H2, zero_sub, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_add]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] <;> field_simp <;> ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul r p =>
      rw [gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (mem_purelyEvenGrading_zero R R r) p]
      simp [koszulSign_zero_right]
    | add a b iha ihb => simp only [map_add, iha, ihb]

/-- Right mixed tensor product (`λ ≠ 0` and `σ = 0`): `M^{λ;μ} ⊗ V^{0;ρ} ≃ M^{λ;μ+ρ}` is an
irreducible `gl(1|1)`-module. -/
theorem tensor_case2_right (lam mu rho : R) (hlam : lam ≠ 0) :
    let act := gl11TensorAction (kacGrading R) (kacAction R lam mu) (weight1DAction R 0 rho)
    IsSimpleGl11Module (kacAction R lam (mu + rho)) ∧
      ∀ (X : gl11Submodule R) (t : (R × R) ⊗[R] R),
        TensorProduct.rid R (R × R) (act X t) =
          kacAction R lam (mu + rho) X (TensorProduct.rid R (R × R) t) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  dsimp only; refine ⟨kac_irreducible_of_ne_zero lam (mu + rho) hlam, fun X t ↦ ?_⟩
  refine gl11_equivariant_of_generators
    (gl11TensorAction (kacGrading R) (kacAction R lam mu) (weight1DAction R 0 rho))
    (kacAction R lam (mu + rho)) (TensorProduct.rid R (R × R)).toLinearMap ?_ ?_ ?_ ?_ X t
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul p r =>
      rcases p with ⟨x0, x1⟩
      rw [kac_pair_split x0 x1, TensorProduct.add_tmul, map_add, map_add,
        gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_fst_mem_zero x0) r,
        gl11TensorAction_tmul_of_mem _ _ _ (XMinusEl_mem R) (kac_snd_mem_one x1) r]
      simp only [weight1DAction_XMinus, kacAction_XMinus, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, map_add]; ext <;> simp
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul p r =>
      rcases p with ⟨x0, x1⟩
      rw [kac_pair_split x0 x1, TensorProduct.add_tmul, map_add, map_add,
        gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (kac_fst_mem_zero x0) r,
        gl11TensorAction_tmul_of_mem _ _ _ (H1El_mem R) (kac_snd_mem_one x1) r]
      simp only [weight1DAction_H1, kacAction_H1, zero_add, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_add]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] <;> field_simp <;> ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul p r =>
      rcases p with ⟨x0, x1⟩
      rw [kac_pair_split x0 x1, TensorProduct.add_tmul, map_add, map_add,
        gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (kac_fst_mem_zero x0) r,
        gl11TensorAction_tmul_of_mem _ _ _ (H2El_mem R) (kac_snd_mem_one x1) r]
      simp only [weight1DAction_H2, kacAction_H2, zero_sub, koszulSign_zero_left, one_smul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_add]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] <;> field_simp <;> ring
    | add a b iha ihb => simp only [map_add, iha, ihb]
  · intro m; induction m using TensorProduct.inductionOn with
    | tmul p r =>
      rcases p with ⟨x0, x1⟩
      rw [kac_pair_split x0 x1, TensorProduct.add_tmul, map_add, map_add,
        gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_fst_mem_zero x0) r,
        gl11TensorAction_tmul_of_mem _ _ _ (XPlusEl_mem R) (kac_snd_mem_one x1) r]
      simp only [weight1DAction_XPlus, kacAction_XPlus, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, map_add]; ext <;> simp; ring
    | add a b iha ihb => simp only [map_add, iha, ihb]

/-! #### Case `(iii)` (`\label{4cases}`, eqs. `\eqref{subsp}` and `\eqref{dir2}`) -/

/-- Highest-weight condition on level `-1` of `M^{λ;μ} ⊗ M^{σ;ρ}` (`λ ≠ 0`): the vector
`x (X_- v ⊗ w) + y (v ⊗ X_- w)` is annihilated by `X_+` if and only if `x = -y (σ / λ)`. -/
theorem tensor_case3_highest_weight_iff (lam mu sig rho x y : R) (hlam : lam ≠ 0) :
    kacTensorAct R lam mu sig rho XPlusEl
        (x • (((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
          y • (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) = 0 ↔
      x = -y * (sig / lam) := by
  have hv0 : (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) ≠ 0 := fun h ↦ by
    have h1 := congrArg ((TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (LinearMap.fst R R R) (LinearMap.fst R R R))) h
    simp at h1
  have hact : kacTensorAct R lam mu sig rho XPlusEl
      (x • (((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
        y • (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) =
      (x * lam + y * sig) • (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) := by
    simp only [map_add, map_smul, kacTensorAct_XPlus_tmul, mul_one, mul_zero,
      Prod.mk_zero_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, add_zero,
      zero_add]
    rw [tmul_fst_zero R lam, snd_tmul_fst_zero R _ sig]; module
  rw [hact, smul_eq_zero, or_iff_left hv0]
  exact ⟨fun h ↦ by field_simp; linear_combination h, fun h ↦ by rw [h]; field_simp; ring⟩

end TensorDecompositions

/-- Parity-shifted action of `gl(1|1)` on `Π M^{λ;μ}` (`ρ_{Π M}(X) = (-1)^{|X|} ρ_M(X)`). -/
noncomputable def piKacAction (R : Type*) [Field R] [NeZero (2 : R)] (lam mu : R) :
    gl11Submodule R →ₗ[R] ((R × R) →ₗ[R] (R × R)) where
  toFun X :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    let a := (lam + mu) / two; let b := (lam - mu) / two
    { toFun := fun p ↦
        ((coeffH1 R X.1 * a + coeffH2 R X.1 * b) * p.1 - coeffXPlus R X.1 * lam * p.2,
         -coeffXMinus R X.1 * p.1 + (coeffH1 R X.1 * (a - 1) + coeffH2 R X.1 * (b + 1)) * p.2)
      map_add' _ _ := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' _ _ := Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext
    (by simp only [Submodule.coe_add, map_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Prod.fst_add]; ring)
    (by simp only [Submodule.coe_add, map_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Prod.snd_add]; ring)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext
    (by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Prod.smul_fst, RingHom.id_apply]; ring)
    (by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Prod.smul_snd, RingHom.id_apply]; ring)

section TensorDecompositions

variable (R : Type*) [Field R] [NeZero (2 : R)]

private lemma piKacAction_XMinus (lam mu : R) (p : R × R) :
    piKacAction R lam mu XMinusEl p = (0, -p.1) := by ext <;> simp [piKacAction]

private lemma piKacAction_H1 (lam mu : R) (p : R × R) :
    piKacAction R lam mu H1El p = (((lam + mu) / 2) * p.1, (((lam + mu) / 2) - 1) * p.2) := by
  ext <;> simp [piKacAction]

private lemma piKacAction_H2 (lam mu : R) (p : R × R) :
    piKacAction R lam mu H2El p = (((lam - mu) / 2) * p.1, (((lam - mu) / 2) + 1) * p.2) := by
  ext <;> simp [piKacAction]

private lemma piKacAction_XPlus (lam mu : R) (p : R × R) :
    piKacAction R lam mu XPlusEl p = (-lam * p.2, 0) := by ext <;> simp [piKacAction]

private lemma piKacAction_eq_of_even (lam mu : R) {X : gl11Submodule R}
    (hX : X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 0) :
    piKacAction R lam mu X = kacAction R lam mu X := by
  have hX0 : X.1 ∈ wittGrading R 1 1 0 := hX
  have hproj := congrArg (proj (wittGrading R 1 1) 1) (eq_linear_comb_gl11 X.2)
  rw [proj_of_mem_ne (wittGrading R 1 1) hX0 (by decide : (0 : ZMod 2) ≠ 1)] at hproj
  simp only [map_add, map_smul, proj_of_mem_same (wittGrading R 1 1) XMinus_mem_wittGrading,
    proj_of_mem_same (wittGrading R 1 1) XPlus_mem_wittGrading,
    proj_of_mem_ne (wittGrading R 1 1) H1_mem_wittGrading (by decide : (0 : ZMod 2) ≠ 1),
    proj_of_mem_ne (wittGrading R 1 1) H2_mem_wittGrading (by decide : (0 : ZMod 2) ≠ 1),
    smul_zero, add_zero] at hproj
  have hcXm : coeffXMinus R X.1 = 0 := by simpa using congrArg (coeffXMinus R) hproj.symm
  have hcXp : coeffXPlus R X.1 = 0 := by simpa using congrArg (coeffXPlus R) hproj.symm
  have hXeq : X = coeffH1 R X.1 • H1El + coeffH2 R X.1 • H2El := Subtype.ext <| by
    conv_lhs => rw [eq_linear_comb_gl11 X.2]
    simp [hcXm, hcXp]
  rw [hXeq]; exact LinearMap.ext fun p ↦ by simp [piKacAction_H1, piKacAction_H2]

private lemma piKacAction_eq_neg_of_odd (lam mu : R) {X : gl11Submodule R}
    (hX : X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 1) :
    piKacAction R lam mu X = -kacAction R lam mu X := by
  have hX1 : X.1 ∈ wittGrading R 1 1 1 := hX
  have hproj := congrArg (proj (wittGrading R 1 1) 0) (eq_linear_comb_gl11 X.2)
  rw [proj_of_mem_ne (wittGrading R 1 1) hX1 (by decide : (1 : ZMod 2) ≠ 0)] at hproj
  simp only [map_add, map_smul, proj_of_mem_same (wittGrading R 1 1) H1_mem_wittGrading,
    proj_of_mem_same (wittGrading R 1 1) H2_mem_wittGrading,
    proj_of_mem_ne (wittGrading R 1 1) XMinus_mem_wittGrading (by decide : (1 : ZMod 2) ≠ 0),
    proj_of_mem_ne (wittGrading R 1 1) XPlus_mem_wittGrading (by decide : (1 : ZMod 2) ≠ 0)]
    at hproj
  have hcH1 : coeffH1 R X.1 = 0 := by simpa using congrArg (coeffH1 R) hproj.symm
  have hcH2 : coeffH2 R X.1 = 0 := by simpa using congrArg (coeffH2 R) hproj.symm
  have hXeq : X = coeffXMinus R X.1 • XMinusEl + coeffXPlus R X.1 • XPlusEl := Subtype.ext <| by
    conv_lhs => rw [eq_linear_comb_gl11 X.2]
    simp [hcH1, hcH2]
  rw [hXeq]; refine LinearMap.ext fun p ↦ ?_
  simp only [map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    piKacAction_XMinus, piKacAction_XPlus, kacAction_XMinus, kacAction_XPlus]; ext <;> simp

/-- `piKacAction R lam mu` defines a `gl(1|1)`-supermodule structure on the parity-shifted
Kac module `(R × R, piKacGrading R)`. -/
theorem isGl11Supermodule_piKac (lam mu : R) :
    IsGl11Supermodule (piKacGrading R) (piKacAction R lam mu) := by
  obtain ⟨hhom, hbr⟩ := isGl11Supermodule_kac (R := R) lam mu
  refine ⟨fun i X hX ↦ ?_, fun i j X Y hX hY ↦ ?_⟩
  · rw [TauCeti.LinearMap.isHomogeneous_def]; intro j p hp
    have hp' : p ∈ kacGrading R (j + 1) := hp
    change piKacAction R lam mu X p ∈ kacGrading R (j + i + 1)
    rw [show j + i + 1 = j + 1 + i by ring]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [piKacAction_eq_of_even R lam mu hX]
      exact TauCeti.LinearMap.isHomogeneous_def.mp (hhom 0 X hX) (j + 1) p hp'
    · rw [piKacAction_eq_neg_of_odd R lam mu hX, LinearMap.neg_apply]
      exact Submodule.neg_mem _ (TauCeti.LinearMap.isHomogeneous_def.mp (hhom 1 X hX) (j + 1) p hp')
  · have hXY_mem :
        LieSuperalgebra.bracket (R := R)
          (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R)) X Y ∈
          subGrading (wittGrading R 1 1) (gl11Submodule R) (i + j) :=
      LieSuperalgebra.bracket_mem_grading hX hY
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [show (0 : ZMod 2) + 0 = 0 by decide] at hXY_mem
      rw [piKacAction_eq_of_even R lam mu hXY_mem, piKacAction_eq_of_even R lam mu hX,
        piKacAction_eq_of_even R lam mu hY]; exact hbr 0 0 X Y hX hY
    · rw [show (0 : ZMod 2) + 1 = 1 by decide] at hXY_mem
      rw [piKacAction_eq_neg_of_odd R lam mu hXY_mem, piKacAction_eq_of_even R lam mu hX,
        piKacAction_eq_neg_of_odd R lam mu hY, hbr 0 1 X Y hX hY]; refine LinearMap.ext fun p ↦ ?_
      rw [LinearMap.neg_apply, supercommutator_linearMap_apply, supercommutator_linearMap_apply]
      simp only [LinearMap.neg_apply, map_neg, koszulSign_zero_left, one_smul]; abel
    · rw [show (1 : ZMod 2) + 0 = 1 by decide] at hXY_mem
      rw [piKacAction_eq_neg_of_odd R lam mu hXY_mem, piKacAction_eq_neg_of_odd R lam mu hX,
        piKacAction_eq_of_even R lam mu hY, hbr 1 0 X Y hX hY]; refine LinearMap.ext fun p ↦ ?_
      rw [LinearMap.neg_apply, supercommutator_linearMap_apply, supercommutator_linearMap_apply]
      simp only [LinearMap.neg_apply, map_neg, koszulSign_zero_right, one_smul]; abel
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hXY_mem
      rw [piKacAction_eq_of_even R lam mu hXY_mem, piKacAction_eq_neg_of_odd R lam mu hX,
        piKacAction_eq_neg_of_odd R lam mu hY, hbr 1 1 X Y hX hY]; refine LinearMap.ext fun p ↦ ?_
      rw [supercommutator_linearMap_apply, supercommutator_linearMap_apply]
      simp only [LinearMap.neg_apply, map_neg, neg_neg, koszulSign_one_one, Units.neg_smul,
        one_smul]

/-- For `λ ≠ 0`, the parity-shifted Kac module `Π M^{λ;μ}` (`piKacAction R lam mu`) is
irreducible (`IsSimpleGl11Module`). -/
theorem piKac_irreducible_of_ne_zero (lam mu : R) (hlam : lam ≠ 0) :
    IsSimpleGl11Module (piKacAction R lam mu) := by
  obtain ⟨hnt, hsimple⟩ := kac_irreducible_of_ne_zero (R := R) lam mu hlam
  refine ⟨hnt, fun N hN ↦ hsimple N fun X m hm ↦ ?_⟩
  have hX : X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El +
      coeffH2 R X.1 • H2El + coeffXPlus R X.1 • XPlusEl := Subtype.ext (eq_linear_comb_gl11 X.2)
  let X' : gl11Submodule R := (-coeffXMinus R X.1) • XMinusEl + coeffH1 R X.1 • H1El +
    coeffH2 R X.1 • H2El + (-coeffXPlus R X.1) • XPlusEl
  have heq : kacAction R lam mu X m = piKacAction R lam mu X' m := by
    conv_lhs => rw [hX]
    simp only [X', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      kacAction_XMinus, kacAction_H1, kacAction_H2, kacAction_XPlus,
      piKacAction_XMinus, piKacAction_H1, piKacAction_H2, piKacAction_XPlus]; ext <;> simp
  rw [heq]; exact hN X' m hm

private noncomputable def case3ToLin (lam sig : R) :
    ((R × R) × (R × R)) →ₗ[R] ((R × R) ⊗[R] (R × R)) where
  toFun q := q.1.1 • ((1, 0) ⊗ₜ[R] (1, 0)) +
    q.1.2 • ((0, 1) ⊗ₜ[R] (1, 0) + (1, 0) ⊗ₜ[R] (0, 1)) +
    q.2.1 • (sig • ((0, 1) ⊗ₜ[R] (1, 0)) - lam • ((1, 0) ⊗ₜ[R] (0, 1))) +
    (q.2.2 * (lam + sig)) • ((0, 1) ⊗ₜ[R] (0, 1))
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_mul]; module
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module

private noncomputable def case3InvLin (lam sig : R) (hsum : lam + sig ≠ 0) :
    ((R × R) ⊗[R] (R × R)) →ₗ[R] ((R × R) × (R × R)) :=
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun q ↦
            ((p.1 * q.1, (lam * (p.2 * q.1) + sig * (p.1 * q.2)) / (lam + sig)),
             ((p.2 * q.1 - p.1 * q.2) / (lam + sig), (p.2 * q.2) / (lam + sig)))
          map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext
            (Prod.ext (by simp; ring) (by simp; field_simp; ring))
            (Prod.ext (by simp; field_simp; ring) (by simp; field_simp))
          map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext
            (Prod.ext (by simp; ring) (by simp; field_simp))
            (Prod.ext (by simp; field_simp) (by simp; field_simp)) }
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ Prod.ext
        (Prod.ext (by simp; ring) (by simp; field_simp; ring))
        (Prod.ext (by simp; field_simp; ring) (by simp; field_simp))
      map_smul' := fun _ ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ Prod.ext
        (Prod.ext (by simp; ring) (by simp; field_simp))
        (Prod.ext (by simp; field_simp) (by simp; field_simp)) }

omit [NeZero (2 : R)] in
private lemma case3_left_inv (lam sig : R) (hsum : lam + sig ≠ 0) (q : (R × R) × (R × R)) :
    case3InvLin R lam sig hsum (case3ToLin R lam sig q) = q := by
  rcases q with ⟨⟨u0, u1⟩, ⟨z0, z1⟩⟩
  simp only [case3ToLin, case3InvLin, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add,
    map_smul, TensorProduct.lift.tmul, mul_one, mul_zero, zero_mul, sub_zero,
    zero_sub, zero_div, add_zero, zero_add]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero] <;>
    field_simp <;> ring

omit [NeZero (2 : R)] in
private lemma case3_right_inv (lam sig : R) (hsum : lam + sig ≠ 0) (t : (R × R) ⊗[R] (R × R)) :
    case3ToLin R lam sig (case3InvLin R lam sig hsum t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    rcases p with ⟨x0, x1⟩; rcases q with ⟨y0, y1⟩
    simp only [case3InvLin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, case3ToLin]
    rw [kac_tmul_expand R x0 x1 y0 y1]
    have c10 : ((lam * (x1 * y0) + sig * (x0 * y1)) / (lam + sig) +
        (x1 * y0 - x0 * y1) / (lam + sig) * sig) = x1 * y0 := by field_simp; ring
    have c01 : ((lam * (x1 * y0) + sig * (x0 * y1)) / (lam + sig) -
        (x1 * y0 - x0 * y1) / (lam + sig) * lam) = x0 * y1 := by field_simp; ring
    have c11 : (x1 * y1) / (lam + sig) * (lam + sig) = x1 * y1 := by field_simp
    calc
      _ = (x0 * y0) • (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
          ((lam * (x1 * y0) + sig * (x0 * y1)) / (lam + sig) +
            (x1 * y0 - x0 * y1) / (lam + sig) * sig) •
            (((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
          ((lam * (x1 * y0) + sig * (x0 * y1)) / (lam + sig) -
            (x1 * y0 - x0 * y1) / (lam + sig) * lam) •
            (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R))) +
          ((x1 * y1) / (lam + sig) * (lam + sig)) •
            (((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R))) := by module
      _ = _ := by rw [c10, c01, c11]
  | add a b iha ihb => simp only [map_add, iha, ihb]

/-- Generic non-critical tensor product (`λ + σ ≠ 0`):
`M^{λ;μ} ⊗ M^{σ;ρ} ≃ M^{λ+σ;μ+ρ} ⊕ Π M^{λ+σ;μ+ρ-2}` as `ZMod 2`-graded `gl(1|1)`-modules. -/
theorem tensor_case3_decomp (lam mu sig rho : R) (hsum : lam + sig ≠ 0) :
    let actSum : gl11Submodule R →ₗ[R] ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) :=
      { toFun := fun X ↦ (kacAction R (lam + sig) (mu + rho) X).prodMap
          (piKacAction R (lam + sig) (mu + rho - 2) X)
        map_add' := fun _ _ ↦ by apply LinearMap.ext; rintro ⟨_, _⟩; simp [LinearMap.prodMap_apply]
        map_smul' := fun _ _ ↦ by
          apply LinearMap.ext; rintro ⟨_, _⟩; simp [LinearMap.prodMap_apply] }
    ∃ e : ((R × R) × (R × R)) ≃ₗ[R] ((R × R) ⊗[R] (R × R)),
      (∀ q : (R × R) × (R × R),
        (q.1 ∈ kacGrading R 0 ∧ q.2 ∈ piKacGrading R 0 →
          e q ∈ tensorEvenSubmodule (kacGrading R) (kacGrading R)) ∧
        (q.1 ∈ kacGrading R 1 ∧ q.2 ∈ piKacGrading R 1 →
          e q ∈ tensorOddSubmodule (kacGrading R) (kacGrading R))) ∧
      ∀ (X : gl11Submodule R) (q : (R × R) × (R × R)),
        e (actSum X q) = kacTensorAct R lam mu sig rho X (e q) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  intro actSum
  let e : ((R × R) × (R × R)) ≃ₗ[R] ((R × R) ⊗[R] (R × R)) :=
    LinearEquiv.ofLinearMap (case3ToLin R lam sig) (case3InvLin R lam sig hsum)
      (LinearMap.ext (case3_right_inv R lam sig hsum))
      (LinearMap.ext (case3_left_inv R lam sig hsum))
  have he_apply : ∀ q, e q = case3ToLin R lam sig q := fun _ ↦ rfl
  refine ⟨e, fun q ↦ ⟨fun ⟨hq1, hq2⟩ ↦ ?_, fun ⟨hq1, hq2⟩ ↦ ?_⟩, fun X q ↦ ?_⟩
  · rw [mem_kacGrading_zero_iff] at hq1; rw [mem_piKacGrading_zero_iff] at hq2
    rw [he_apply, case3ToLin, LinearMap.coe_mk, AddHom.coe_mk, hq1, hq2]
    simp only [zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left
        ⟨⟨(1, 0), kac_fst_mem_zero 1⟩ ⊗ₜ[R] ⟨(1, 0), kac_fst_mem_zero 1⟩, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right
        ⟨⟨(0, 1), kac_snd_mem_one 1⟩ ⊗ₜ[R] ⟨(0, 1), kac_snd_mem_one 1⟩, rfl⟩))
  · rw [mem_kacGrading_one_iff] at hq1; rw [mem_piKacGrading_one_iff] at hq2
    rw [he_apply, case3ToLin, LinearMap.coe_mk, AddHom.coe_mk, hq1, hq2]
    simp only [zero_smul, zero_add, zero_mul, add_zero]
    have hm10 : ((0, (1 : R)) ⊗ₜ[R] (1, (0 : R))) ∈
        tensorOddSubmodule (kacGrading R) (kacGrading R) :=
      Submodule.mem_sup_right ⟨⟨(0, 1), kac_snd_mem_one 1⟩ ⊗ₜ[R] ⟨(1, 0), kac_fst_mem_zero 1⟩, rfl⟩
    have hm01 : ((1, (0 : R)) ⊗ₜ[R] (0, (1 : R))) ∈
        tensorOddSubmodule (kacGrading R) (kacGrading R) :=
      Submodule.mem_sup_left ⟨⟨(1, 0), kac_fst_mem_zero 1⟩ ⊗ₜ[R] ⟨(0, 1), kac_snd_mem_one 1⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hm10 hm01))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hm10)
        (Submodule.smul_mem _ _ hm01)))
  · change case3ToLin R lam sig (actSum X q) =
      kacTensorAct R lam mu sig rho X (case3ToLin R lam sig q)
    refine gl11_equivariant_of_generators actSum (kacTensorAct R lam mu sig rho)
      (case3ToLin R lam sig) ?_ ?_ ?_ ?_ X q
    · rintro ⟨⟨u0, u1⟩, ⟨z0, z1⟩⟩
      simp only [actSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        kacAction_XMinus, piKacAction_XMinus, case3ToLin, map_sub, map_add, map_smul,
        kacTensorAct_XMinus_tmul, Prod.mk_zero_zero, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, sub_zero, add_zero, smul_sub, smul_add, smul_smul]; module
    · rintro ⟨⟨u0, u1⟩, ⟨z0, z1⟩⟩
      simp only [actSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, kacAction_H1,
        piKacAction_H1, case3ToLin, map_sub, map_add, map_smul, kacTensorAct_H1_tmul, mul_one,
        mul_zero]
      rw [tmul_fst_zero R ((lam + mu) / 2), snd_tmul_fst_zero R _ ((sig + rho) / 2),
        tmul_zero_snd R ((lam + mu) / 2 - 1), snd_tmul_fst_zero R _ ((sig + rho) / 2),
        tmul_fst_zero R ((lam + mu) / 2), snd_tmul_zero_snd R _ ((sig + rho) / 2 - 1),
        tmul_zero_snd R ((lam + mu) / 2 - 1), snd_tmul_zero_snd R _ ((sig + rho) / 2 - 1)]
      simp only [← add_smul]
      rw [show (lam + mu) / 2 + (sig + rho) / 2 = (lam + sig + (mu + rho)) / 2 by field_simp; ring,
        show (lam + mu) / 2 - 1 + (sig + rho) / 2 = (lam + sig + (mu + rho)) / 2 - 1 by
          field_simp; ring,
        show (lam + mu) / 2 + ((sig + rho) / 2 - 1) = (lam + sig + (mu + rho)) / 2 - 1 by
          field_simp; ring,
        show (lam + mu) / 2 - 1 + ((sig + rho) / 2 - 1) = (lam + sig + (mu + rho - 2)) / 2 - 1 by
          field_simp; ring,
        show (lam + sig + (mu + rho - 2)) / 2 = (lam + sig + (mu + rho)) / 2 - 1 by
          field_simp; ring]; module
    · rintro ⟨⟨u0, u1⟩, ⟨z0, z1⟩⟩
      simp only [actSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, kacAction_H2,
        piKacAction_H2, case3ToLin, map_sub, map_add, map_smul, kacTensorAct_H2_tmul, mul_one,
        mul_zero]
      rw [tmul_fst_zero R ((lam - mu) / 2), snd_tmul_fst_zero R _ ((sig - rho) / 2),
        tmul_zero_snd R ((lam - mu) / 2 + 1), snd_tmul_fst_zero R _ ((sig - rho) / 2),
        tmul_fst_zero R ((lam - mu) / 2), snd_tmul_zero_snd R _ ((sig - rho) / 2 + 1),
        tmul_zero_snd R ((lam - mu) / 2 + 1), snd_tmul_zero_snd R _ ((sig - rho) / 2 + 1)]
      simp only [← add_smul]
      rw [show (lam - mu) / 2 + (sig - rho) / 2 = (lam + sig - (mu + rho)) / 2 by field_simp; ring,
        show (lam - mu) / 2 + 1 + (sig - rho) / 2 = (lam + sig - (mu + rho)) / 2 + 1 by
          field_simp; ring,
        show (lam - mu) / 2 + ((sig - rho) / 2 + 1) = (lam + sig - (mu + rho)) / 2 + 1 by
          field_simp; ring,
        show (lam - mu) / 2 + 1 + ((sig - rho) / 2 + 1) = (lam + sig - (mu + rho - 2)) / 2 + 1 by
          field_simp; ring,
        show (lam + sig - (mu + rho - 2)) / 2 = (lam + sig - (mu + rho)) / 2 + 1 by
          field_simp; ring]; module
    · rintro ⟨⟨u0, u1⟩, ⟨z0, z1⟩⟩
      simp only [actSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, kacAction_XPlus,
        piKacAction_XPlus, case3ToLin, map_sub, map_add, map_smul, kacTensorAct_XPlus_tmul,
        Prod.mk_zero_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, mul_one, mul_zero,
        zero_mul, sub_zero, add_zero, zero_add]
      rw [tmul_fst_zero R lam, snd_tmul_fst_zero R _ sig, tmul_fst_zero R lam,
        snd_tmul_fst_zero R _ sig]; simp only [smul_sub, smul_add, smul_smul]; module

/-- When `λ + σ ≠ 0`, both direct summands `M^{λ+σ;μ+ρ}` and `Π M^{λ+σ;μ+ρ-2}` of
`M^{λ;μ} ⊗ M^{σ;ρ}` are `gl(1|1)`-supermodules and irreducible (`IsSimpleGl11Module`). -/
theorem tensor_case3_summands_irreducible (lam mu sig rho : R) (hsum : lam + sig ≠ 0) :
    IsGl11Supermodule (kacGrading R) (kacAction R (lam + sig) (mu + rho)) ∧
      IsSimpleGl11Module (kacAction R (lam + sig) (mu + rho)) ∧
      IsGl11Supermodule (piKacGrading R) (piKacAction R (lam + sig) (mu + rho - 2)) ∧
      IsSimpleGl11Module (piKacAction R (lam + sig) (mu + rho - 2)) :=
  ⟨isGl11Supermodule_kac (lam + sig) (mu + rho),
   kac_irreducible_of_ne_zero (lam + sig) (mu + rho) hsum,
   isGl11Supermodule_piKac R (lam + sig) (mu + rho - 2),
   piKac_irreducible_of_ne_zero R (lam + sig) (mu + rho - 2) hsum⟩

/-! #### Case `(iv)` (`\label{4cases}`, diagram `\eqref{simi}`) -/

/-- Top odd basis vector `e_top = X_- v ⊗ w - v ⊗ X_- w` of `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4Top : (R × R) ⊗[R] (R × R) := (0, 1) ⊗ₜ[R] (1, 0) - (1, 0) ⊗ₜ[R] (0, 1)

/-- Left even basis vector `e_left = X_- v ⊗ X_- w` of `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4Left : (R × R) ⊗[R] (R × R) := (0, 1) ⊗ₜ[R] (0, 1)

/-- Right even basis vector `e_right = v ⊗ w` of `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4Right : (R × R) ⊗[R] (R × R) := (1, 0) ⊗ₜ[R] (1, 0)

/-- Socle odd basis vector `e_soc = X_- v ⊗ w + v ⊗ X_- w` of `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4Soc : (R × R) ⊗[R] (R × R) := (0, 1) ⊗ₜ[R] (1, 0) + (1, 0) ⊗ₜ[R] (0, 1)

private noncomputable def case4CoordLin : ((R × R) ⊗[R] (R × R)) →ₗ[R] (R × R × R × R) :=
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun q ↦ ((p.2 * q.1 - p.1 * q.2) / 2, p.2 * q.2, p.1 * q.1,
            (p.2 * q.1 + p.1 * q.2) / 2)
          map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp <;> field_simp <;> ring
          map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp <;> field_simp }
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by
        ext <;> simp <;> field_simp <;> ring
      map_smul' := fun _ ⟨_, _⟩ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> field_simp }

private lemma case4_reconstruct (t : (R × R) ⊗[R] (R × R)) :
    (case4CoordLin R t).1 • case4Top R + (case4CoordLin R t).2.1 • case4Left R +
      (case4CoordLin R t).2.2.1 • case4Right R +
      (case4CoordLin R t).2.2.2 • case4Soc R = t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    have h2 : (2 : R) ≠ 0 := NeZero.ne 2
    rcases p with ⟨x0, x1⟩; rcases q with ⟨y0, y1⟩
    simp only [case4CoordLin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      case4Top, case4Left, case4Right, case4Soc]
    rw [kac_tmul_expand R x0 x1 y0 y1]
    have c10 : (x1 * y0 - x0 * y1) / 2 + (x1 * y0 + x0 * y1) / 2 = x1 * y0 := by field_simp; ring
    have c01 : -(x1 * y0 - x0 * y1) / 2 + (x1 * y0 + x0 * y1) / 2 = x0 * y1 := by field_simp; ring
    calc
      _ = ((x1 * y0 - x0 * y1) / 2 + (x1 * y0 + x0 * y1) / 2) •
            (((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
          (-(x1 * y0 - x0 * y1) / 2 + (x1 * y0 + x0 * y1) / 2) •
            (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R))) +
          (x1 * y1) • (((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R))) +
          (x0 * y0) • (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) := by module
      _ = _ := by rw [c10, c01]; module
  | add a b iha ihb =>
    refine Eq.trans ?_ (congrArg₂ (· + ·) iha ihb)
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]; module
private lemma case4_odd_actions (lam mu rho : R) :
    kacTensorAct R lam mu (-lam) rho XMinusEl (case4Right R) = case4Soc R ∧
      kacTensorAct R lam mu (-lam) rho XPlusEl (case4Top R) = (2 * lam) • case4Right R ∧
      kacTensorAct R lam mu (-lam) rho XMinusEl (case4Top R) = (-2 : R) • case4Left R ∧
      kacTensorAct R lam mu (-lam) rho XPlusEl (case4Left R) = lam • case4Soc R ∧
      kacTensorAct R lam mu (-lam) rho XMinusEl (case4Left R) = 0 ∧
      kacTensorAct R lam mu (-lam) rho XPlusEl (case4Right R) = 0 ∧
      kacTensorAct R lam mu (-lam) rho XMinusEl (case4Soc R) = 0 ∧
      kacTensorAct R lam mu (-lam) rho XPlusEl (case4Soc R) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [case4Right, case4Soc, kacTensorAct_XMinus_tmul, Prod.mk_zero_zero,
      TensorProduct.zero_tmul, sub_zero]
  · simp only [case4Top, case4Right, map_sub, kacTensorAct_XPlus_tmul, mul_one, mul_zero,
      Prod.mk_zero_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      sub_zero]; rw [tmul_fst_zero R lam, snd_tmul_fst_zero R _ (-lam)]; module
  · simp only [case4Top, case4Left, map_sub, kacTensorAct_XMinus_tmul, Prod.mk_zero_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, sub_zero]; module
  · simp only [case4Left, case4Soc, kacTensorAct_XPlus_tmul, mul_one,
      Prod.mk_zero_zero, TensorProduct.zero_tmul, add_zero]
    rw [tmul_fst_zero R lam, snd_tmul_fst_zero R _ (-lam)]; module
  · simp only [case4Left, kacTensorAct_XMinus_tmul, Prod.mk_zero_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, sub_self]
  · simp only [case4Right, kacTensorAct_XPlus_tmul, mul_zero, Prod.mk_zero_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, sub_self]
  · simp only [case4Soc, map_add, kacTensorAct_XMinus_tmul, Prod.mk_zero_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, sub_zero]; module
  · simp only [case4Soc, map_add, kacTensorAct_XPlus_tmul, mul_one, mul_zero,
      Prod.mk_zero_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      sub_zero]; rw [tmul_fst_zero R lam, snd_tmul_fst_zero R _ (-lam)]; module
private lemma case4_E_and_H (lam mu rho : R) :
    (∀ t : (R × R) ⊗[R] (R × R), kacTensorAct R lam mu (-lam) rho EEl t = 0) ∧
      kacTensorAct R lam mu (-lam) rho HEl (case4Top R) = (mu + rho - 2) • case4Top R ∧
      kacTensorAct R lam mu (-lam) rho HEl (case4Left R) = (mu + rho - 4) • case4Left R ∧
      kacTensorAct R lam mu (-lam) rho HEl (case4Right R) = (mu + rho) • case4Right R ∧
      kacTensorAct R lam mu (-lam) rho HEl (case4Soc R) = (mu + rho - 2) • case4Soc R := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hH_el : (HEl : gl11Submodule R) = H1El - H2El := Subtype.ext rfl
  have hE_el : (EEl : gl11Submodule R) = H1El + H2El := Subtype.ext rfl
  have hH_tmul (x0 x1 y0 y1 : R) :
      kacTensorAct R lam mu (-lam) rho HEl ((x0, x1) ⊗ₜ[R] (y0, y1)) =
        (mu * x0, (mu - 2) * x1) ⊗ₜ[R] (y0, y1) + (x0, x1) ⊗ₜ[R] (rho * y0, (rho - 2) * y1) := by
    rw [hH_el, map_sub, LinearMap.sub_apply, kacTensorAct_H1_tmul, kacTensorAct_H2_tmul,
      add_sub_add_comm, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
    have hl : (((lam + mu) / 2) * x0, (((lam + mu) / 2) - 1) * x1) -
        (((lam - mu) / 2) * x0, (((lam - mu) / 2) + 1) * x1) = (mu * x0, (mu - 2) * x1) := by
      ext <;> simp <;> field_simp <;> ring
    have hr : (((-lam + rho) / 2) * y0, (((-lam + rho) / 2) - 1) * y1) -
        (((-lam - rho) / 2) * y0, (((-lam - rho) / 2) + 1) * y1) = (rho * y0, (rho - 2) * y1) := by
      ext <;> simp <;> field_simp <;> ring
    rw [hl, hr]
  have hH_10 : kacTensorAct R lam mu (-lam) rho HEl ((0, 1) ⊗ₜ[R] (1, 0)) =
      (mu + rho - 2) • ((0, (1 : R)) ⊗ₜ[R] (1, (0 : R))) := by
    rw [hH_tmul]; simp only [mul_one, mul_zero]
    rw [tmul_zero_snd R (mu - 2), snd_tmul_fst_zero R _ rho, ← add_smul, sub_add_eq_add_sub]
  have hH_01 : kacTensorAct R lam mu (-lam) rho HEl ((1, 0) ⊗ₜ[R] (0, 1)) =
      (mu + rho - 2) • ((1, (0 : R)) ⊗ₜ[R] (0, (1 : R))) := by
    rw [hH_tmul]; simp only [mul_one, mul_zero]
    rw [tmul_fst_zero R mu, snd_tmul_zero_snd R _ (rho - 2), ← add_smul, add_sub_assoc]
  refine ⟨fun t ↦ ?_, by simp only [case4Top, map_sub, hH_10, hH_01, smul_sub], ?_, ?_,
    by simp only [case4Soc, map_add, hH_10, hH_01, smul_add]⟩
  · induction t using TensorProduct.inductionOn with
    | tmul p q =>
      rcases p with ⟨x0, x1⟩; rcases q with ⟨y0, y1⟩
      rw [hE_el, map_add, LinearMap.add_apply, kacTensorAct_H1_tmul, kacTensorAct_H2_tmul,
        add_add_add_comm, ← TensorProduct.add_tmul, ← TensorProduct.tmul_add]
      have hl : (((lam + mu) / 2) * x0, (((lam + mu) / 2) - 1) * x1) +
          (((lam - mu) / 2) * x0, (((lam - mu) / 2) + 1) * x1) = lam • (x0, x1) := by
        ext <;> simp <;> field_simp <;> ring
      have hr : (((-lam + rho) / 2) * y0, (((-lam + rho) / 2) - 1) * y1) +
          (((-lam - rho) / 2) * y0, (((-lam - rho) / 2) + 1) * y1) = (-lam) • (y0, y1) := by
        ext <;> simp <;> field_simp <;> ring
      rw [hl, hr, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, neg_smul, add_neg_cancel]
    | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]
  · rw [case4Left, hH_tmul]; simp only [mul_one, mul_zero]
    rw [tmul_zero_snd R (mu - 2), snd_tmul_zero_snd R _ (rho - 2), ← add_smul,
      show mu - 2 + (rho - 2) = mu + rho - 4 by ring]
  · rw [case4Right, hH_tmul]; simp only [mul_one, mul_zero]
    rw [tmul_fst_zero R mu, snd_tmul_fst_zero R _ rho, ← add_smul]

/-- Induced `gl(1|1)`-action on the quotient module `M ⧸ N` modulo an invariant submodule `N`. -/
noncomputable def gl11QuotientAction {M : Type*} [AddCommGroup M] [Module R M]
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) (N : Submodule R M) (hN : IsGl11Invariant act N) :
    gl11Submodule R →ₗ[R] ((M ⧸ N) →ₗ[R] (M ⧸ N)) where
  toFun X := Submodule.mapQ N N (act X) fun _ hm ↦ hN X _ hm
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [NeZero (2 : R)] in
@[simp]
theorem gl11QuotientAction_mk {M : Type*} [AddCommGroup M] [Module R M]
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) (N : Submodule R M) (hN : IsGl11Invariant act N)
    (X : gl11Submodule R) (m : M) :
    gl11QuotientAction R act N hN X (Submodule.Quotient.mk m) = Submodule.Quotient.mk (act X m) :=
  by rfl

/-- The `1`-dimensional socle submodule `N₁ = Span(e_soc)` of `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4SocSubmodule : Submodule R ((R × R) ⊗[R] (R × R)) := R ∙ case4Soc R

/-- The `3`-dimensional middle filtration submodule `N₂ = Span(e_soc, e_left, e_right)` of
`M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
noncomputable def case4MidSubmodule : Submodule R ((R × R) ⊗[R] (R × R)) :=
  Submodule.span R {case4Soc R, case4Left R, case4Right R}

private lemma case4CoordLin_basis :
    case4CoordLin R (case4Top R) = (1, 0, 0, 0) ∧ case4CoordLin R (case4Left R) = (0, 1, 0, 0) ∧
      case4CoordLin R (case4Right R) = (0, 0, 1, 0) ∧
      case4CoordLin R (case4Soc R) = (0, 0, 0, 1) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  exact ⟨Prod.ext (by simp [case4Top, case4CoordLin]; field_simp; ring)
      (Prod.ext (by simp [case4Top, case4CoordLin])
        (Prod.ext (by simp [case4Top, case4CoordLin]) (by simp [case4Top, case4CoordLin]))),
    by ext <;> simp [case4Left, case4CoordLin], by ext <;> simp [case4Right, case4CoordLin],
    Prod.ext (by simp [case4Soc, case4CoordLin]; ring)
      (Prod.ext (by simp [case4Soc, case4CoordLin]) (Prod.ext (by simp [case4Soc, case4CoordLin])
        (by simp [case4Soc, case4CoordLin]; field_simp; ring)))⟩
private lemma case4Soc_ne_zero : case4Soc R ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun t ↦ (case4CoordLin R t).2.2.2) h
  rw [(case4CoordLin_basis R).2.2.2, map_zero] at h1; exact one_ne_zero h1
private lemma case4_cartan_mem_span (lam mu rho : R) :
    (∀ u ∈ ({case4Top R, case4Left R, case4Right R, case4Soc R} : Set ((R × R) ⊗[R] (R × R))),
        kacTensorAct R lam mu (-lam) rho H1El u ∈ R ∙ u) ∧
      (∀ u ∈ ({case4Top R, case4Left R, case4Right R, case4Soc R} : Set ((R × R) ⊗[R] (R × R))),
        kacTensorAct R lam mu (-lam) rho H2El u ∈ R ∙ u) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  obtain ⟨hE_zero, hH_top, hH_11, hH_00, hH_soc⟩ := case4_E_and_H R lam mu rho
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hH1_eq : (H1El : gl11Submodule R) = (2 : R)⁻¹ • (EEl + HEl) := by
      apply Subtype.ext; change (H1 R : WittSuperalgebra R 1 1) = (2 : R)⁻¹ • (E R + H R)
      rw [E_def, H_def]; ext v : 1
      change H1 R v = (2 : R)⁻¹ • (H1 R v + H2 R v + (H1 R v - H2 R v))
      rw [show H1 R v + H2 R v + (H1 R v - H2 R v) = (2 : R) • H1 R v by module, inv_smul_smul₀ h2]
    rw [hH1_eq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hE_zero, zero_add,
      Submodule.mem_span_singleton]
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [hH_top, hH_11, hH_00, hH_soc, smul_smul] <;> exact ⟨_, rfl⟩
  · have hH2_eq : (H2El : gl11Submodule R) = (2 : R)⁻¹ • (EEl - HEl) := by
      apply Subtype.ext; change (H2 R : WittSuperalgebra R 1 1) = (2 : R)⁻¹ • (E R - H R)
      rw [E_def, H_def]; ext v : 1
      change H2 R v = (2 : R)⁻¹ • (H1 R v + H2 R v - (H1 R v - H2 R v))
      rw [show H1 R v + H2 R v - (H1 R v - H2 R v) = (2 : R) • H2 R v by module, inv_smul_smul₀ h2]
    rw [hH2_eq, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hE_zero, zero_sub,
      Submodule.mem_span_singleton]
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [hH_top, hH_11, hH_00, hH_soc, ← neg_smul, smul_smul] <;> exact ⟨_, rfl⟩

/-- The `1`-dimensional socle `N₁ = Span(e_soc)` is `gl(1|1)`-invariant in `M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
theorem case4Soc_invariant (lam mu rho : R) :
    IsGl11Invariant (kacTensorAct R lam mu (-lam) rho) (case4SocSubmodule R) := by
  obtain ⟨_, _, _, _, _, _, hXm_soc, hXp_soc⟩ := case4_odd_actions R lam mu rho
  obtain ⟨hH1_gen, hH2_gen⟩ := case4_cartan_mem_span R lam mu rho
  intro X t ht; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_smul]; refine Submodule.smul_mem _ c ?_
  rw [show X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El + coeffH2 R X.1 • H2El +
    coeffXPlus R X.1 • XPlusEl from Subtype.ext (eq_linear_comb_gl11 X.2)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXm_soc, hXp_soc,
    smul_zero, add_zero, zero_add]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hH1_gen _ (by simp)))
    (Submodule.smul_mem _ _ (hH2_gen _ (by simp)))

/-- The `3`-dimensional submodule `N₂ = Span(e_soc, e_left, e_right)` is `gl(1|1)`-invariant in
`M^{λ;μ} ⊗ M^{-λ;ρ}`. -/
theorem case4Mid_invariant (lam mu rho : R) :
    IsGl11Invariant (kacTensorAct R lam mu (-lam) rho) (case4MidSubmodule R) := by
  obtain ⟨hXm_right, _, _, hXp_left, hXm_left, hXp_right, hXm_soc, hXp_soc⟩ :=
    case4_odd_actions R lam mu rho
  obtain ⟨hH1_gen, hH2_gen⟩ := case4_cartan_mem_span R lam mu rho
  intro X t ht; rw [case4MidSubmodule] at ht ⊢
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) ht
  rw [show X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El + coeffH2 R X.1 • H2El +
    coeffXPlus R X.1 • XPlusEl from Subtype.ext (eq_linear_comb_gl11 X.2)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hmem_u : R ∙ u ≤ Submodule.span R {case4Soc R, case4Left R, case4Right R} :=
    (Submodule.span_singleton_le_iff_mem u _).mpr (Submodule.subset_span hu)
  rcases hu with rfl | rfl | rfl
  · simp only [hXm_soc, hXp_soc, smul_zero, zero_add, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_u (hH1_gen _ (by simp))))
      (Submodule.smul_mem _ _ (hmem_u (hH2_gen _ (by simp))))
  · simp only [hXm_left, hXp_left, smul_zero, zero_add]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem_u (hH1_gen _ (by simp))))
      (Submodule.smul_mem _ _ (hmem_u (hH2_gen _ (by simp))))) ?_
    rw [smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · simp only [hXm_right, hXp_right, smul_zero, add_zero]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (hmem_u (hH1_gen _ (by simp)))))
      (Submodule.smul_mem _ _ (hmem_u (hH2_gen _ (by simp))))

/-- Critical tensor product (`λ ≠ 0`, `σ = -λ`): `M^{λ;μ} ⊗ M^{-λ;ρ}` is a `4`-dimensional
indecomposable `gl(1|1)`-module with `1`-dimensional socle `Span(e_soc)` and explicit `X_±` and
`H` gluing arrows. -/
theorem tensor_case4_diagram_and_indecomposable (lam mu rho : R) (hlam : lam ≠ 0) :
    let act := kacTensorAct R lam mu (-lam) rho
    let soc : Submodule R ((R × R) ⊗[R] (R × R)) := R ∙ case4Soc R
    let mid : Submodule R ((R × R) ⊗[R] (R × R)) :=
      Submodule.span R {case4Soc R, case4Left R, case4Right R}
    Module.finrank R ((R × R) ⊗[R] (R × R)) = 4 ∧
      (∀ t : (R × R) ⊗[R] (R × R), act EEl t = 0) ∧
      (act XMinusEl (case4Right R) = case4Soc R ∧
        act XPlusEl (case4Top R) = (2 * lam) • case4Right R ∧
        act XMinusEl (case4Top R) = (-2 : R) • case4Left R ∧
        act XPlusEl (case4Left R) = lam • case4Soc R ∧ act XPlusEl (case4Left R) ≠ 0 ∧
        act XMinusEl (case4Left R) = 0 ∧ act XPlusEl (case4Right R) = 0 ∧
        act XMinusEl (case4Soc R) = 0 ∧ act XPlusEl (case4Soc R) = 0) ∧
      (act HEl (case4Top R) = (mu + rho - 2) • case4Top R ∧
        act HEl (case4Left R) = (mu + rho - 4) • case4Left R ∧
        act HEl (case4Right R) = (mu + rho) • case4Right R ∧
        act HEl (case4Soc R) = (mu + rho - 2) • case4Soc R) ∧
      (IsGl11Invariant act soc ∧ Module.finrank R soc = 1 ∧
        IsGl11Invariant act mid ∧ soc ≤ mid ∧ IsIndecomposableGl11Module act) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  dsimp only
  have hfin4 : Module.finrank R ((R × R) ⊗[R] (R × R)) = 4 := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self]
  obtain ⟨hXm_right, hXp_top, hXm_top, hXp_left, hXm_left, hXp_right, hXm_soc, hXp_soc⟩ :=
    case4_odd_actions R lam mu rho
  obtain ⟨hE_zero, hH_top, hH_11, hH_00, hH_soc⟩ := case4_E_and_H R lam mu rho
  have hsoc_ne : case4Soc R ≠ 0 := case4Soc_ne_zero R
  have hXp_left_ne : kacTensorAct R lam mu (-lam) rho XPlusEl (case4Left R) ≠ 0 := by
    rw [hXp_left, smul_ne_zero_iff]; exact ⟨hlam, hsoc_ne⟩
  have hsoc_le_all : ∀ N : Submodule R ((R × R) ⊗[R] (R × R)),
      IsGl11Invariant (kacTensorAct R lam mu (-lam) rho) N → N ≠ ⊥ → (R ∙ case4Soc R) ≤ N := by
    intro N hN hne; rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    set c := case4CoordLin R z
    have hz_eq : c.1 • case4Top R + c.2.1 • case4Left R + c.2.2.1 • case4Right R +
        c.2.2.2 • case4Soc R = z := case4_reconstruct R z
    by_cases hc1 : c.1 ≠ 0
    · have h1 := hN XMinusEl z hzN; rw [← hz_eq] at h1
      simp only [map_add, map_smul, hXm_top, hXm_left, hXm_right, hXm_soc, smul_zero,
        add_zero] at h1
      have h2' := hN XPlusEl _ h1
      simp only [map_add, map_smul, hXp_left, hXp_soc, smul_zero, add_zero, smul_smul] at h2'
      have hmem := N.smul_mem ((c.1 * (-2 * lam))⁻¹) h2'
      have hcoeff : c.1 * (-2 * lam) ≠ 0 :=
        mul_ne_zero hc1 (mul_ne_zero (neg_ne_zero.mpr h2) hlam)
      rwa [smul_smul, show (c.1 * (-2 * lam))⁻¹ * (c.1 * -2 * lam) = 1 by field_simp,
        one_smul] at hmem
    · push Not at hc1; by_cases hc2 : c.2.1 ≠ 0
      · have h1 := hN XPlusEl z hzN; rw [← hz_eq, hc1] at h1
        simp only [zero_smul, zero_add, map_add, map_smul, hXp_left, hXp_right, hXp_soc,
          smul_zero, add_zero, smul_smul] at h1
        have hmem := N.smul_mem ((c.2.1 * lam)⁻¹) h1
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc2 hlam), one_smul] at hmem
      · push Not at hc2; by_cases hc3 : c.2.2.1 ≠ 0
        · have h1 := hN XMinusEl z hzN; rw [← hz_eq, hc1, hc2] at h1
          simp only [zero_smul, zero_add, map_add, map_smul, hXm_right, hXm_soc,
            smul_zero, add_zero] at h1
          have hmem := N.smul_mem c.2.2.1⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ hc3, one_smul] at hmem
        · push Not at hc3
          have hc4 : c.2.2.2 ≠ 0 := fun hc4 ↦ hz0 (by rw [← hz_eq, hc1, hc2, hc3, hc4]; simp)
          rw [← hz_eq, hc1, hc2, hc3] at hzN; simp only [zero_smul, zero_add] at hzN
          have hmem := N.smul_mem c.2.2.2⁻¹ hzN
          rwa [smul_smul, inv_mul_cancel₀ hc4, one_smul] at hmem
  exact ⟨hfin4, hE_zero,
    ⟨hXm_right, hXp_top, hXm_top, hXp_left, hXp_left_ne, hXm_left, hXp_right, hXm_soc, hXp_soc⟩,
    ⟨hH_top, hH_11, hH_00, hH_soc⟩,
    ⟨case4Soc_invariant R lam mu rho, finrank_span_singleton hsoc_ne,
      case4Mid_invariant R lam mu rho,
      (Submodule.span_singleton_le_iff_mem (case4Soc R) _).mpr (Submodule.subset_span (by simp)),
      ⟨⟨0, case4Soc R, hsoc_ne.symm⟩, fun ⟨N₁, N₂, hN₁, hN₂, hne1, hne2, hcompl⟩ ↦
        hsoc_ne ((Submodule.mem_bot R).mp (hcompl.inf_eq_bot ▸
          ⟨hsoc_le_all N₁ hN₁ hne1 (Submodule.subset_span rfl),
           hsoc_le_all N₂ hN₂ hne2 (Submodule.subset_span rfl)⟩))⟩⟩⟩
private lemma mem_case4SocSubmodule_iff {z : (R × R) ⊗[R] (R × R)} :
    z ∈ case4SocSubmodule R ↔ (case4CoordLin R z).1 = 0 ∧ (case4CoordLin R z).2.1 = 0 ∧
      (case4CoordLin R z).2.2.1 = 0 :=
  ⟨fun hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; simp [(case4CoordLin_basis R).2.2.2],
    fun ⟨h1, h2, h3⟩ ↦ by
      rw [← case4_reconstruct R z, h1, h2, h3, zero_smul, zero_add, zero_smul, zero_add,
        zero_smul, zero_add]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
private lemma mem_case4MidSubmodule_iff {z : (R × R) ⊗[R] (R × R)} :
    z ∈ case4MidSubmodule R ↔ (case4CoordLin R z).1 = 0 := by
  rw [case4MidSubmodule]; refine ⟨?_, fun h1 ↦ ?_⟩
  · refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
    rcases hu with rfl | rfl | rfl <;>
      simp [(case4CoordLin_basis R).2.1, (case4CoordLin_basis R).2.2.1,
        (case4CoordLin_basis R).2.2.2]
  · rw [← case4_reconstruct R z, h1, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [NeZero (2 : R)] in
private lemma sl11_act_zero_of_generators {M : Type*} [AddCommGroup M] [Module R M]
    (actM : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) {v : M}
    (hXm : actM XMinusEl v = 0) (hE : actM EEl v = 0) (hXp : actM XPlusEl v = 0)
    {Y : gl11Submodule R} (hY : Y ∈ sl11Submodule R) {w : M} (hw : w ∈ R ∙ v) :
    actM Y w = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; rw [map_smul]
  suffices actM Y v = 0 by simp [this]
  refine Submodule.span_induction (fun Z hZ ↦ ?_) (by simp)
    (fun _ _ _ _ hA hB ↦ by simp [hA, hB]) (fun _ _ _ hA ↦ by simp [hA]) hY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl | rfl <;> assumption

/-- Quotient `gl(1|1)`-action on `(M^{λ;μ} ⊗ M^{-λ;ρ}) ⧸ N₁` modulo `N₁ = Span(e_soc)`. -/
noncomputable def case4QuotSocAct (lam mu rho : R) :
    gl11Submodule R →ₗ[R] ((((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R) →ₗ[R]
      (((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R)) :=
  gl11QuotientAction R (kacTensorAct R lam mu (-lam) rho) (case4SocSubmodule R)
    (case4Soc_invariant R lam mu rho)

/-- Quotient `gl(1|1)`-action on `(M^{λ;μ} ⊗ M^{-λ;ρ}) ⧸ N₂` modulo
`N₂ = Span(e_soc, e_left, e_right)`. -/
noncomputable def case4QuotMidAct (lam mu rho : R) :
    gl11Submodule R →ₗ[R] ((((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R) →ₗ[R]
      (((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R)) :=
  gl11QuotientAction R (kacTensorAct R lam mu (-lam) rho) (case4MidSubmodule R)
    (case4Mid_invariant R lam mu rho)

@[simp]
theorem case4QuotSocAct_mk (lam mu rho : R) (X : gl11Submodule R) (m : (R × R) ⊗[R] (R × R)) :
    case4QuotSocAct R lam mu rho X (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (kacTensorAct R lam mu (-lam) rho X m) := by rfl

@[simp]
theorem case4QuotMidAct_mk (lam mu rho : R) (X : gl11Submodule R) (m : (R × R) ⊗[R] (R × R)) :
    case4QuotMidAct R lam mu rho X (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (kacTensorAct R lam mu (-lam) rho X m) := by rfl

/-- Image submodule `Span([e_left])` in `(M^{λ;μ} ⊗ M^{-λ;ρ}) ⧸ N₁`. -/
noncomputable def case4QuotLeftSubmodule :
    Submodule R (((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R) :=
  R ∙ Submodule.Quotient.mk (case4Left R)

/-- Image submodule `Span([e_right])` in `(M^{λ;μ} ⊗ M^{-λ;ρ}) ⧸ N₁`. -/
noncomputable def case4QuotRightSubmodule :
    Submodule R (((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R) :=
  R ∙ Submodule.Quotient.mk (case4Right R)

/-- Explicit subquotient filtration of `M^{λ;μ} ⊗ M^{-λ;ρ}` into two even (`e_left`, `e_right`)
and two odd (`e_soc`, `e_top`) `1`-dimensional factors: `⊥ < N₁ < N₂ < ⊤` with `dim N₁ = 1`,
`dim N₂ = 3`, `N₂ / N₁ = Span([e_left]) ⊕ Span([e_right])` (`dim = 1 + 1`), and
`dim ((M^{λ;μ} ⊗ M^{-λ;ρ}) ⧸ N₂) = 1`, where `sl(1|1)` (`sl11Submodule R`) acts by `0` on all
four `1`-dimensional subquotients while `H` (`HEl`) acts with weights `μ + ρ - 2`, `μ + ρ - 4`,
`μ + ρ`, and `μ + ρ - 2`. -/
theorem tensor_case4_sl11_trivial_subquotients (lam mu rho : R) :
    (case4Left R ∈ tensorEvenSubmodule (kacGrading R) (kacGrading R) ∧
      case4Right R ∈ tensorEvenSubmodule (kacGrading R) (kacGrading R) ∧
      case4Top R ∈ tensorOddSubmodule (kacGrading R) (kacGrading R) ∧
      case4Soc R ∈ tensorOddSubmodule (kacGrading R) (kacGrading R)) ∧
    (⊥ < case4SocSubmodule R ∧ case4SocSubmodule R < case4MidSubmodule R ∧
      case4MidSubmodule R < ⊤ ∧ Module.finrank R (case4SocSubmodule R) = 1 ∧
      Module.finrank R (case4MidSubmodule R) = 3 ∧
      Module.finrank R ((case4MidSubmodule R).map (case4SocSubmodule R).mkQ) = 2 ∧
      Module.finrank R (((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R) = 1) ∧
    ((case4MidSubmodule R).map (case4SocSubmodule R).mkQ =
        case4QuotLeftSubmodule R ⊔ case4QuotRightSubmodule R ∧
      Disjoint (case4QuotLeftSubmodule R) (case4QuotRightSubmodule R) ∧
      IsGl11Invariant (case4QuotSocAct R lam mu rho) (case4QuotLeftSubmodule R) ∧
      Module.finrank R (case4QuotLeftSubmodule R) = 1 ∧
      IsGl11Invariant (case4QuotSocAct R lam mu rho) (case4QuotRightSubmodule R) ∧
      Module.finrank R (case4QuotRightSubmodule R) = 1 ∧
      (R ∙ (Submodule.Quotient.mk (case4Top R) :
        ((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R)) = ⊤) ∧
    ((∀ Y ∈ sl11Submodule R, ∀ v ∈ case4SocSubmodule R,
        kacTensorAct R lam mu (-lam) rho Y v = 0) ∧
      (∀ Y ∈ sl11Submodule R, ∀ v ∈ case4QuotLeftSubmodule R,
        case4QuotSocAct R lam mu rho Y v = 0) ∧
      (∀ Y ∈ sl11Submodule R, ∀ v ∈ case4QuotRightSubmodule R,
        case4QuotSocAct R lam mu rho Y v = 0) ∧
      (∀ Y ∈ sl11Submodule R, ∀ q : ((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R,
        case4QuotMidAct R lam mu rho Y q = 0)) ∧
    (case4Soc R ≠ 0 ∧ (Submodule.Quotient.mk (case4Left R) :
        ((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R) ≠ 0 ∧
      (Submodule.Quotient.mk (case4Right R) :
        ((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R) ≠ 0 ∧
      (Submodule.Quotient.mk (case4Top R) :
        ((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R) ≠ 0 ∧
      kacTensorAct R lam mu (-lam) rho HEl (case4Soc R) = (mu + rho - 2) • case4Soc R ∧
      case4QuotSocAct R lam mu rho HEl (Submodule.Quotient.mk (case4Left R)) =
        (mu + rho - 4) • Submodule.Quotient.mk (case4Left R) ∧
      case4QuotSocAct R lam mu rho HEl (Submodule.Quotient.mk (case4Right R)) =
        (mu + rho) • Submodule.Quotient.mk (case4Right R) ∧
      case4QuotMidAct R lam mu rho HEl (Submodule.Quotient.mk (case4Top R)) =
        (mu + rho - 2) • Submodule.Quotient.mk (case4Top R)) := by
  obtain ⟨hXm_right, hXp_top, hXm_top, hXp_left, hXm_left, hXp_right, hXm_soc, hXp_soc⟩ :=
    case4_odd_actions R lam mu rho
  obtain ⟨hE_zero, hH_top, hH_11, hH_00, hH_soc⟩ := case4_E_and_H R lam mu rho
  obtain ⟨hH1_gen, hH2_gen⟩ := case4_cartan_mem_span R lam mu rho
  obtain ⟨hbTop, hbLeft, hbRight, _⟩ := case4CoordLin_basis R
  have hsoc_ne : case4Soc R ≠ 0 := case4Soc_ne_zero R
  have hm10 : ((0, (1 : R)) ⊗ₜ[R] (1, (0 : R))) ∈
      tensorOddSubmodule (kacGrading R) (kacGrading R) :=
    Submodule.mem_sup_right ⟨⟨(0, 1), kac_snd_mem_one 1⟩ ⊗ₜ[R] ⟨(1, 0), kac_fst_mem_zero 1⟩, rfl⟩
  have hm01 : ((1, (0 : R)) ⊗ₜ[R] (0, (1 : R))) ∈
      tensorOddSubmodule (kacGrading R) (kacGrading R) :=
    Submodule.mem_sup_left ⟨⟨(1, 0), kac_fst_mem_zero 1⟩ ⊗ₜ[R] ⟨(0, 1), kac_snd_mem_one 1⟩, rfl⟩
  let Q1 := ((R × R) ⊗[R] (R × R)) ⧸ case4SocSubmodule R
  let Q2 := ((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R
  have hleft_not_soc : case4Left R ∉ case4SocSubmodule R := fun hl ↦
    one_ne_zero (α := R) (by simpa [hbLeft] using ((mem_case4SocSubmodule_iff R).mp hl).2.1)
  have hright_not_soc : case4Right R ∉ case4SocSubmodule R := fun hr ↦
    one_ne_zero (α := R) (by simpa [hbRight] using ((mem_case4SocSubmodule_iff R).mp hr).2.2)
  have htop_not_mid : case4Top R ∉ case4MidSubmodule R := fun ht ↦
    one_ne_zero (α := R) (by simpa [hbTop] using (mem_case4MidSubmodule_iff R).mp ht)
  have htop_mk_ne : (Submodule.Quotient.mk (case4Top R) : Q2) ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero _).not.mpr htop_not_mid
  have hleft_mk_ne : (Submodule.Quotient.mk (case4Left R) : Q1) ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero _).not.mpr hleft_not_soc
  have hright_mk_ne : (Submodule.Quotient.mk (case4Right R) : Q1) ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero _).not.mpr hright_not_soc
  have hspan_top : (R ∙ (Submodule.Quotient.mk (case4Top R) : Q2)) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ Submodule.Quotient.induction_on _ q fun z ↦
      Submodule.mem_span_singleton.mpr ⟨(case4CoordLin R z).1, by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_case4MidSubmodule_iff]
        simp [hbTop]⟩
  have hfin_Q2 : Module.finrank R Q2 = 1 := by
    rw [← finrank_top, ← hspan_top, finrank_span_singleton htop_mk_ne]
  have hfin_N2 : Module.finrank R (case4MidSubmodule R) = 3 := by
    have hq := Submodule.finrank_quotient_add_finrank (case4MidSubmodule R)
    rw [show Module.finrank R (((R × R) ⊗[R] (R × R)) ⧸ case4MidSubmodule R) = 1 from hfin_Q2,
      Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self] at hq; omega
  have hdisj : Disjoint (case4QuotLeftSubmodule R) (case4QuotRightSubmodule R) := by
    rw [Submodule.disjoint_def]; intro x hxL hxR
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxR
    have hmem : a • case4Left R - b • case4Right R ∈ case4SocSubmodule R := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hb, sub_self]
    simp [show a = 0 by simpa [hbLeft, hbRight] using ((mem_case4SocSubmodule_iff R).mp hmem).2.1]
  have hmap_eq : (case4MidSubmodule R).map (case4SocSubmodule R).mkQ =
      case4QuotLeftSubmodule R ⊔ case4QuotRightSubmodule R := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hrec := congrArg (case4SocSubmodule R).mkQ (case4_reconstruct R z).symm
      rw [(mem_case4MidSubmodule_iff R).mp hz, zero_smul, zero_add, map_add, map_add, map_smul,
        map_smul, map_smul] at hrec
      simp only [Submodule.mkQ_apply] at hrec ⊢
      rw [(Submodule.Quotient.mk_eq_zero (case4SocSubmodule R)).mpr (Submodule.subset_span rfl),
        smul_zero, add_zero] at hrec; rw [hrec]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rw [case4QuotLeftSubmodule, case4QuotRightSubmodule, sup_le_iff,
        Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨⟨case4Left R, Submodule.subset_span (by simp), rfl⟩,
        ⟨case4Right R, Submodule.subset_span (by simp), rfl⟩⟩
  have hfin_map : Module.finrank R ((case4MidSubmodule R).map (case4SocSubmodule R).mkQ) = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (case4QuotLeftSubmodule R) (case4QuotRightSubmodule R)
    rw [hmap_eq]; rw [hdisj.eq_bot, finrank_bot, add_zero, case4QuotLeftSubmodule,
      case4QuotRightSubmodule, finrank_span_singleton hleft_mk_ne,
      finrank_span_singleton hright_mk_ne] at hsup; exact hsup
  have hact1_Xp_left :
      case4QuotSocAct R lam mu rho XPlusEl (Submodule.Quotient.mk (case4Left R)) = 0 := by
    rw [case4QuotSocAct_mk, hXp_left, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hact1_Xm_left :
      case4QuotSocAct R lam mu rho XMinusEl (Submodule.Quotient.mk (case4Left R)) = 0 := by
    rw [case4QuotSocAct_mk, hXm_left, Submodule.Quotient.mk_zero]
  have hact1_Xm_right :
      case4QuotSocAct R lam mu rho XMinusEl (Submodule.Quotient.mk (case4Right R)) = 0 := by
    rw [case4QuotSocAct_mk, hXm_right, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  have hact1_Xp_right :
      case4QuotSocAct R lam mu rho XPlusEl (Submodule.Quotient.mk (case4Right R)) = 0 := by
    rw [case4QuotSocAct_mk, hXp_right, Submodule.Quotient.mk_zero]
  have hact2_Xm_top :
      case4QuotMidAct R lam mu rho XMinusEl (Submodule.Quotient.mk (case4Top R)) = 0 := by
    rw [case4QuotMidAct_mk, hXm_top, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hact2_Xp_top :
      case4QuotMidAct R lam mu rho XPlusEl (Submodule.Quotient.mk (case4Top R)) = 0 := by
    rw [case4QuotMidAct_mk, hXp_top, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hspan_qinv : ∀ u ∈ ({case4Top R, case4Left R, case4Right R, case4Soc R} :
        Set ((R × R) ⊗[R] (R × R))),
      case4QuotSocAct R lam mu rho XMinusEl (Submodule.Quotient.mk u) = 0 →
      case4QuotSocAct R lam mu rho XPlusEl (Submodule.Quotient.mk u) = 0 →
      IsGl11Invariant (case4QuotSocAct R lam mu rho) (R ∙ (Submodule.Quotient.mk u : Q1)) := by
    intro u hu hXm_u hXp_u X v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]; refine Submodule.smul_mem _ c ?_
    rw [show X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El + coeffH2 R X.1 • H2El +
      coeffXPlus R X.1 • XPlusEl from Subtype.ext (eq_linear_comb_gl11 X.2)]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hXm_u, hXp_u, smul_zero, zero_add, add_zero]
    obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.mp (hH1_gen u hu)
    obtain ⟨a2, ha2⟩ := Submodule.mem_span_singleton.mp (hH2_gen u hu)
    rw [case4QuotSocAct_mk, ← ha1, Submodule.Quotient.mk_smul,
      case4QuotSocAct_mk, ← ha2, Submodule.Quotient.mk_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ a1 (Submodule.subset_span rfl)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ a2 (Submodule.subset_span rfl)))
  refine ⟨⟨Submodule.mem_sup_right
        ⟨⟨(0, 1), kac_snd_mem_one 1⟩ ⊗ₜ[R] ⟨(0, 1), kac_snd_mem_one 1⟩, rfl⟩,
      Submodule.mem_sup_left ⟨⟨(1, 0), kac_fst_mem_zero 1⟩ ⊗ₜ[R] ⟨(1, 0), kac_fst_mem_zero 1⟩, rfl⟩,
      Submodule.sub_mem _ hm10 hm01, Submodule.add_mem _ hm10 hm01⟩,
    ⟨lt_of_le_of_ne bot_le fun h ↦
        hsoc_ne ((Submodule.mem_bot R).mp (h ▸ Submodule.subset_span rfl)),
      lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.subset_span (by simp))) fun h ↦
          hleft_not_soc (h ▸ Submodule.subset_span (by simp)),
      lt_of_le_of_ne le_top fun h ↦ htop_not_mid (h.symm ▸ Submodule.mem_top),
      finrank_span_singleton hsoc_ne, hfin_N2, hfin_map, hfin_Q2⟩,
    ⟨hmap_eq, hdisj, hspan_qinv (case4Left R) (by simp) hact1_Xm_left hact1_Xp_left,
      finrank_span_singleton hleft_mk_ne,
      hspan_qinv (case4Right R) (by simp) hact1_Xm_right hact1_Xp_right,
      finrank_span_singleton hright_mk_ne, hspan_top⟩,
    ⟨fun Y hY v hv ↦ sl11_act_zero_of_generators R _ hXm_soc (hE_zero _) hXp_soc hY hv,
      fun Y hY v hv ↦ sl11_act_zero_of_generators R _ hact1_Xm_left
        (by rw [case4QuotSocAct_mk, hE_zero, Submodule.Quotient.mk_zero]) hact1_Xp_left hY hv,
      fun Y hY v hv ↦ sl11_act_zero_of_generators R _ hact1_Xm_right
        (by rw [case4QuotSocAct_mk, hE_zero, Submodule.Quotient.mk_zero]) hact1_Xp_right hY hv,
      fun Y hY q ↦ sl11_act_zero_of_generators R _ hact2_Xm_top
        (by rw [case4QuotMidAct_mk, hE_zero, Submodule.Quotient.mk_zero])
        hact2_Xp_top hY (hspan_top.symm ▸ Submodule.mem_top)⟩,
    ⟨hsoc_ne, hleft_mk_ne, hright_mk_ne, htop_mk_ne, hH_soc,
      by rw [case4QuotSocAct_mk, hH_11, Submodule.Quotient.mk_smul],
      by rw [case4QuotSocAct_mk, hH_00, Submodule.Quotient.mk_smul],
      by rw [case4QuotMidAct_mk, hH_top, Submodule.Quotient.mk_smul]⟩⟩

end TensorDecompositions

end
end Papers.arxiv_2603_08280
