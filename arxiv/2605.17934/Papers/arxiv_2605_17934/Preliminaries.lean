module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries: Group-Theoretic Predictive Inference and Multi-Accuracy

This module formalizes the group-theoretic preliminaries (Appendix A) and the foundational
definitions, orbit-quantile coverage guarantee, split conformal connection, and multi-accuracy
equivalence theorem (Section 2) of Shen and Yu, *Conditional Predictive Inference for General
Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), under standard Lean axioms.

## Main declarations

* `permAction`: the coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → Z₀` defined
  by `(g • z)_i = z_{g⁻¹(i)}`.
* `funcAction`, `funcOrbit`, `funcStabilizer`: the induced left group action on functions
  `F : Z → W` defined by `(g • F)(z) = F(g⁻¹ • z)`, its orbit `O_F`, and its stabilizer subgroup
  `Stab(F) = {g ∈ G | ∀ z, F(g • z) = F(z)}`.
* `funcOrbitEquivQuotient`, `ncard_funcOrbit_mul_card_funcStabilizer`, `ncard_funcOrbit_eq_div`:
  the orbit-stabilizer bijection `O_F ≃ G ⧸ Stab(F)` and the finite-group cardinality formula
  `|O_F| = |G| / |Stab(F)|`.
* `lastCoordProj`, `lastCoordProj_stabilizer_iff`, `card_perm_apply_eq`, `card_perm_inv_apply_eq`:
  the last-coordinate projection `F(z) = z_n`, characterization of its stabilizer
  `{g ∈ S_n | g(n) = n}`, and the permutation fiber cardinalities `|{g ∈ S_{n+1} | g(i) = j}| = n!`
  and `|{g ∈ S_{n+1} | g⁻¹(i) = j}| = n!`.
* `IsDistInvariant`, `IsDetEquivariant`, `absResidualTransform`, `symmpiPredictionSet`,
  `symmpiPredictionSet_marginal_coverage`: `G`-distributional invariance, `G`-deterministic
  equivariance, the split conformal residual transform, the standard SymmPI prediction set, and its
  finite-group marginal coverage guarantee.
* `orbitMeasure`, `orbitQuantile`, `orbitQuantile_action`, `measurable_orbitQuantile`,
  `symmpiPredictionSet_orbitQuantile_marginal_coverage`: the uniform empirical orbit measure,
  the `(1 - α)` orbit-quantile threshold `t_{V(z)}`, its orbit invariance and measurability, and the
  unconditional SymmPI marginal coverage theorem.
* `splitConformalObs`, `orbitMeasure_permAction_lastCoordProj_absResidualTransform`,
  `splitConformalPredictionSet_eq`, `splitConformal_marginal_coverage`: specialization of the SymmPI
  orbit-quantile set and coverage guarantee to split conformal prediction.
* `covSet`, `covIndicator`, `IsAlmostSureCondCoverage`, `IsMultiAccurate`,
  `isAlmostSureCondCoverage_iff_isMultiAccurate`, `IsRelaxedMultiAccurate`: exact almost-sure
  conditional coverage, multi-accuracy, the equivalence between them, and `(F, ε)`-relaxed
  multi-accuracy.

## Source correspondence

* Appendix A: `permAction`,
  `funcAction`, `funcOrbit`, `funcStabilizer`, `funcOrbitEquivQuotient`,
  `ncard_funcOrbit_eq_div`, `lastCoordProj`, `card_perm_apply_eq`, `card_perm_inv_apply_eq`.
* Section 2.1:
  `IsDistInvariant`, `IsDetEquivariant`, `absResidualTransform`, `symmpiPredictionSet`,
  `symmpiPredictionSet_marginal_coverage`, `orbitMeasure`, `orbitQuantile`,
  `symmpiPredictionSet_orbitQuantile_marginal_coverage`, `splitConformalObs`,
  `splitConformalPredictionSet_eq`.
* Section 2.2 (`\label{sec:multi_accuracy}`, Proposition 2.1 `\label{prop:conditional_coverage}`,
  `\label{eq:relaxed_conditional_coverage}` and Appendix G.1
  `\label{sec:proof_conditional_coverage}`):
  `covSet`, `covIndicator`, `IsAlmostSureCondCoverage`, `IsMultiAccurate`,
  `isAlmostSureCondCoverage_iff_isMultiAccurate`, `IsRelaxedMultiAccurate`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2605_17934

/-! ### Appendix A: Coordinate Permutation Action -/

/-- The coordinate permutation action of the symmetric group `Equiv.Perm (Fin n)` on `n`-tuples
`z : Fin n → Z₀`, mapping coordinate `i` to `z (g⁻¹ i)`. -/
def permAction {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀) : Fin n → Z₀ :=
  fun i ↦ z (g⁻¹ i)

theorem permAction_def {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀) :
    permAction g z = fun i ↦ z (g⁻¹ i) := by unfold permAction; rfl

@[simp, grind =]
theorem permAction_apply {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀)
    (i : Fin n) : permAction g z i = z (g⁻¹ i) := by unfold permAction; rfl

@[simp, grind =]
theorem permAction_one {n : ℕ} {Z₀ : Type*} (z : Fin n → Z₀) :
    permAction (1 : Equiv.Perm (Fin n)) z = z := by
  ext i; simp [permAction]

theorem permAction_mul {n : ℕ} {Z₀ : Type*} (g₁ g₂ : Equiv.Perm (Fin n)) (z : Fin n → Z₀) :
    permAction (g₁ * g₂) z = permAction g₁ (permAction g₂ z) := by
  ext i; simp [permAction, mul_inv_rev]

@[simp, grind =]
theorem permAction_inv_self {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀) :
    permAction g⁻¹ (permAction g z) = z := by
  rw [← permAction_mul, inv_mul_cancel, permAction_one]

@[simp, grind =]
theorem permAction_self_inv {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀) :
    permAction g (permAction g⁻¹ z) = z := by
  rw [← permAction_mul, mul_inv_cancel, permAction_one]

/-- The `MulAction` structure induced by `permAction` on `Fin n → Z₀`. -/
@[instance_reducible]
def permMulAction (n : ℕ) (Z₀ : Type*) : MulAction (Equiv.Perm (Fin n)) (Fin n → Z₀) where
  smul := permAction
  one_smul := permAction_one
  mul_smul := permAction_mul

@[simp, grind =]
theorem permMulAction_smul {n : ℕ} {Z₀ : Type*} (g : Equiv.Perm (Fin n)) (z : Fin n → Z₀) :
    @HSMul.hSMul (Equiv.Perm (Fin n)) (Fin n → Z₀) (Fin n → Z₀)
      (@instHSMul _ _ (permMulAction n Z₀).toSMul) g z = permAction g z := by
  unfold permMulAction HSMul.hSMul instHSMul SMul.smul; rfl

theorem measurable_permAction {n : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (g : Equiv.Perm (Fin n)) : Measurable (permAction g : (Fin n → Z₀) → Fin n → Z₀) := by
  have heq : (permAction g : (Fin n → Z₀) → Fin n → Z₀) = fun z i ↦ z (g⁻¹ i) := by
    ext z i; simp
  rw [heq]
  exact Measurable.of_eval fun i ↦ measurable_pi_apply (g⁻¹ i)

/-! ### Appendix A: Induced Action on Functions, Orbits, and Stabilizers -/

/-- The natural left action of a group `G` on functions `F : Z → W` induced by a left action of `G`
on `Z`, defined by `(g • F)(z) = F(g⁻¹ • z)`. -/
def funcAction {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) : Z → W :=
  fun z ↦ F (g⁻¹ • z)

theorem funcAction_def {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) :
    funcAction g F = fun z ↦ F (g⁻¹ • z) := by unfold funcAction; rfl

@[simp, grind =]
theorem funcAction_apply {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) (z : Z) :
    funcAction g F z = F (g⁻¹ • z) := by unfold funcAction; rfl

@[simp, grind =]
theorem funcAction_one {G Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) :
    funcAction (1 : G) F = F := by
  ext z; simp [funcAction]

theorem funcAction_mul {G Z W : Type*} [Group G] [MulAction G Z] (g₁ g₂ : G) (F : Z → W) :
    funcAction (g₁ * g₂) F = funcAction g₁ (funcAction g₂ F) := by
  ext z; simp [funcAction, mul_inv_rev, mul_smul]

theorem funcAction_mul_apply {G Z W : Type*} [Group G] [MulAction G Z] (g₁ g₂ : G) (F : Z → W)
    (z : Z) : funcAction (g₁ * g₂) F z = funcAction g₁ (funcAction g₂ F) z := by
  rw [funcAction_mul]

@[simp, grind =]
theorem funcAction_inv_self {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) :
    funcAction g⁻¹ (funcAction g F) = F := by
  rw [← funcAction_mul, inv_mul_cancel, funcAction_one]

@[simp, grind =]
theorem funcAction_self_inv {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) :
    funcAction g (funcAction g⁻¹ F) = F := by
  rw [← funcAction_mul, mul_inv_cancel, funcAction_one]

/-- The `MulAction` of `G` on `Z → W` given by `funcAction`. -/
@[instance_reducible]
def funcMulAction (G Z W : Type*) [Group G] [MulAction G Z] : MulAction G (Z → W) where
  smul := funcAction
  one_smul := funcAction_one
  mul_smul := funcAction_mul

@[simp, grind =]
theorem funcMulAction_smul {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) :
    @HSMul.hSMul G (Z → W) (Z → W) (@instHSMul _ _ (funcMulAction G Z W).toSMul) g F =
      funcAction g F := by
  unfold funcMulAction HSMul.hSMul instHSMul SMul.smul; rfl

/-- The orbit `O_F = {g • F | g ∈ G}` of a function `F : Z → W` under `funcAction`. -/
def funcOrbit (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) : Set (Z → W) :=
  {F' | ∃ g : G, funcAction g F = F'}

theorem funcOrbit_def (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) :
    funcOrbit G F = {F' | ∃ g : G, funcAction g F = F'} := by unfold funcOrbit; rfl

@[simp, grind =]
theorem mem_funcOrbit_iff {G Z W : Type*} [Group G] [MulAction G Z] {F F' : Z → W} :
    F' ∈ funcOrbit G F ↔ ∃ g : G, funcAction g F = F' := by unfold funcOrbit; rfl

theorem self_mem_funcOrbit {G Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) :
    F ∈ funcOrbit G F := ⟨1, funcAction_one F⟩

theorem funcAction_mem_funcOrbit {G Z W : Type*} [Group G] [MulAction G Z] (g : G) (F : Z → W) :
    funcAction g F ∈ funcOrbit G F := ⟨g, rfl⟩

/-- The stabilizer subgroup `Stab(F) = {g ∈ G | ∀ z, F(g • z) = F(z)}` of a function
`F : Z → W`. -/
def funcStabilizer (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) :
    Subgroup G where
  carrier := {g : G | ∀ z : Z, F (g • z) = F z}
  one_mem' z := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ z := by rw [mul_smul, hg₁ (g₂ • z), hg₂ z]
  inv_mem' {g} hg z := by
    have h := hg (g⁻¹ • z)
    rwa [smul_inv_smul, eq_comm] at h

theorem mem_funcStabilizer_iff_forall {G Z W : Type*} [Group G] [MulAction G Z] {F : Z → W}
    {g : G} : g ∈ funcStabilizer G F ↔ ∀ z : Z, F (g • z) = F z := by
  unfold funcStabilizer; rfl

theorem funcStabilizer_carrier (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W) :
    (funcStabilizer G F : Set G) = {g : G | ∀ z : Z, F (g • z) = F z} := by
  unfold funcStabilizer; rfl

/-- An element `g ∈ G` belongs to `funcStabilizer G F` (defined by `∀ z, F (g • z) = F z`) if and
only if `funcAction g F = F` (i.e., `∀ z, F (g⁻¹ • z) = F z`). -/
@[simp, grind =]
theorem mem_funcStabilizer_iff {G Z W : Type*} [Group G] [MulAction G Z] {F : Z → W} {g : G} :
    g ∈ funcStabilizer G F ↔ funcAction g F = F := by
  constructor
  · intro hg
    have hg_inv : g⁻¹ ∈ funcStabilizer G F := (funcStabilizer G F).inv_mem hg
    ext z; exact (mem_funcStabilizer_iff_forall.mp hg_inv) z
  · intro hg z
    have h := congr_fun hg (g • z)
    simpa [funcAction, inv_smul_smul] using h.symm

/-- Two group elements `g₁, g₂ ∈ G` produce the same function in the orbit of `F` if and only if
`g₁⁻¹ * g₂ ∈ funcStabilizer G F`. -/
theorem funcAction_eq_iff {G Z W : Type*} [Group G] [MulAction G Z] {F : Z → W} {g₁ g₂ : G} :
    funcAction g₁ F = funcAction g₂ F ↔ g₁⁻¹ * g₂ ∈ funcStabilizer G F := by
  rw [mem_funcStabilizer_iff, funcAction_mul]
  refine ⟨fun h ↦ by rw [← h, funcAction_inv_self], fun h ↦ ?_⟩
  have h' := congr_arg (funcAction g₁) h
  simpa [funcAction_self_inv] using h'.symm

/-- Two group elements `g₁, g₂ ∈ G` produce the same function in the orbit of `F` if and only if
they lie in the same left coset of `funcStabilizer G F`. -/
theorem funcAction_eq_iff_leftRel {G Z W : Type*} [Group G] [MulAction G Z] {F : Z → W}
    {g₁ g₂ : G} :
    funcAction g₁ F = funcAction g₂ F ↔ (QuotientGroup.leftRel (funcStabilizer G F)) g₁ g₂ := by
  rw [funcAction_eq_iff, QuotientGroup.leftRel_apply]

/-- The natural map from the left coset space `G ⧸ funcStabilizer G F` to the function orbit
`funcOrbit G F`. -/
def quotientToFuncOrbit (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W)
    (q : G ⧸ funcStabilizer G F) : funcOrbit G F :=
  Quotient.liftOn' q (fun g ↦ ⟨funcAction g F, ⟨g, rfl⟩⟩) fun _ _ h ↦
    Subtype.ext (funcAction_eq_iff_leftRel.mpr h)

theorem quotientToFuncOrbit_mk_eq (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) (g : G) :
    quotientToFuncOrbit G F (QuotientGroup.mk g) =
      ⟨funcAction g F, funcAction_mem_funcOrbit g F⟩ := by
  unfold quotientToFuncOrbit; rfl

@[simp, grind =]
theorem quotientToFuncOrbit_mk (G : Type*) {Z W : Type*} [Group G] [MulAction G Z] (F : Z → W)
    (g : G) : (quotientToFuncOrbit G F (QuotientGroup.mk g) : Z → W) = funcAction g F := by
  rw [quotientToFuncOrbit_mk_eq]

theorem quotientToFuncOrbit_bijective (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) : Function.Bijective (quotientToFuncOrbit G F) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨_, g, rfl⟩ ↦
    ⟨QuotientGroup.mk g, Subtype.ext (quotientToFuncOrbit_mk G F g)⟩⟩
  induction q₁ using Quotient.inductionOn' with | h g₁ =>
  induction q₂ using Quotient.inductionOn' with | h g₂ =>
  exact Quotient.sound' (funcAction_eq_iff_leftRel.mp (congr_arg Subtype.val h))

/-- Orbit-stabilizer equivalence for functions: the function orbit `funcOrbit G F` is in natural
bijection with the quotient `G ⧸ funcStabilizer G F`. -/
noncomputable def funcOrbitEquivQuotient (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) : funcOrbit G F ≃ G ⧸ funcStabilizer G F :=
  (Equiv.ofBijective (quotientToFuncOrbit G F) (quotientToFuncOrbit_bijective G F)).symm

theorem funcOrbitEquivQuotient_symm_mk_eq (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) (g : G) :
    (funcOrbitEquivQuotient G F).symm (QuotientGroup.mk g) =
      ⟨funcAction g F, funcAction_mem_funcOrbit g F⟩ := by
  unfold funcOrbitEquivQuotient
  exact quotientToFuncOrbit_mk_eq G F g

@[simp, grind =]
theorem funcOrbitEquivQuotient_symm_mk (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) (g : G) :
    ((funcOrbitEquivQuotient G F).symm (QuotientGroup.mk g) : Z → W) = funcAction g F := by
  rw [funcOrbitEquivQuotient_symm_mk_eq]

@[simp, grind =]
theorem funcOrbitEquivQuotient_apply_funcAction (G : Type*) {Z W : Type*} [Group G] [MulAction G Z]
    (F : Z → W) (g : G) :
    funcOrbitEquivQuotient G F ⟨funcAction g F, funcAction_mem_funcOrbit g F⟩ =
      QuotientGroup.mk g := by
  apply (funcOrbitEquivQuotient G F).symm.injective
  rw [Equiv.symm_apply_apply, funcOrbitEquivQuotient_symm_mk_eq]

/-- Orbit-stabilizer cardinality identity for functions under a finite group action:
`|O_F| * |Stab(F)| = |G|`. -/
theorem ncard_funcOrbit_mul_card_funcStabilizer (G : Type*) {Z W : Type*} [Group G] [Fintype G]
    [MulAction G Z] (F : Z → W) :
    (funcOrbit G F).ncard * Nat.card (funcStabilizer G F) = Fintype.card G := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (funcOrbitEquivQuotient G F),
    ← Nat.card_eq_fintype_card]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (funcStabilizer G F)).symm

/-- Orbit-stabilizer quotient cardinality formula for functions under a finite group action:
`|O_F| = |G| / |Stab(F)|`. -/
theorem ncard_funcOrbit_eq_div (G : Type*) {Z W : Type*} [Group G] [Fintype G] [MulAction G Z]
    (F : Z → W) :
    (funcOrbit G F).ncard = Fintype.card G / Nat.card (funcStabilizer G F) := by
  rw [← ncard_funcOrbit_mul_card_funcStabilizer G F, Nat.mul_div_cancel _ Nat.card_pos]

/-! ### Appendix A: Coordinate Projection Example and Permutation Fiber Cardinality -/

/-- The `i`-th coordinate projection `z ↦ z i` on `Fin m → Z₀`. -/
def coordProj {m : ℕ} {Z₀ : Type*} (i : Fin m) (z : Fin m → Z₀) : Z₀ := z i

theorem coordProj_def {m : ℕ} {Z₀ : Type*} (i : Fin m) (z : Fin m → Z₀) :
    coordProj i z = z i := by unfold coordProj; rfl

@[simp, grind =]
theorem coordProj_apply {m : ℕ} {Z₀ : Type*} (i : Fin m) (z : Fin m → Z₀) :
    coordProj i z = z i := by unfold coordProj; rfl

/-- The last-coordinate projection `z ↦ z (Fin.last n)` on `Fin (n + 1) → Z₀`. -/
def lastCoordProj (n : ℕ) {Z₀ : Type*} (z : Fin (n + 1) → Z₀) : Z₀ := z (Fin.last n)

theorem lastCoordProj_def (n : ℕ) {Z₀ : Type*} (z : Fin (n + 1) → Z₀) :
    lastCoordProj n z = z (Fin.last n) := by unfold lastCoordProj; rfl

@[simp, grind =]
theorem lastCoordProj_apply (n : ℕ) {Z₀ : Type*} (z : Fin (n + 1) → Z₀) :
    lastCoordProj n z = z (Fin.last n) := by unfold lastCoordProj; rfl

/-- A permutation `g : Equiv.Perm (Fin m)` stabilizes `coordProj i` under `permAction` if and only
if `g i = i` (assuming `Z₀` is nontrivial). -/
theorem coordProj_stabilizer_iff {m : ℕ} {Z₀ : Type*} [Nontrivial Z₀] (i : Fin m)
    (g : Equiv.Perm (Fin m)) :
    (∀ z : Fin m → Z₀, coordProj i (permAction g z) = coordProj i z) ↔ g i = i := by
  constructor
  · intro h
    by_contra hne
    have hinv_ne : g⁻¹ i ≠ i := fun hinv ↦ hne (by simpa [eq_comm] using congr_arg g hinv)
    obtain ⟨a, b, hab⟩ := exists_pair_ne Z₀
    classical
    have hz := h (fun k ↦ if k = i then a else b)
    simp only [coordProj_apply, permAction_apply, ite_eq_right hinv_ne, ↓reduceIte] at hz
    exact hab hz.symm
  · intro hgi z
    have hinv : g⁻¹ i = i := by simpa [eq_comm] using congr_arg (⇑g⁻¹) hgi
    simp [coordProj, permAction, hinv]

/-- A permutation `g : Equiv.Perm (Fin (n + 1))` stabilizes `lastCoordProj n` under `permAction` if
and only if `g (Fin.last n) = Fin.last n` (assuming `Z₀` is nontrivial). -/
theorem lastCoordProj_stabilizer_iff {n : ℕ} {Z₀ : Type*} [Nontrivial Z₀]
    (g : Equiv.Perm (Fin (n + 1))) :
    (∀ z : Fin (n + 1) → Z₀, lastCoordProj n (permAction g z) = lastCoordProj n z) ↔
      g (Fin.last n) = Fin.last n :=
  coordProj_stabilizer_iff (Fin.last n) g

/-- For any `i, j₁, j₂ : Fin m`, the fiber `{g : Equiv.Perm (Fin m) | g i = j₁}` has the same
cardinality as `{g : Equiv.Perm (Fin m) | g i = j₂}` via left multiplication by
`Equiv.swap j₁ j₂`. -/
private theorem card_perm_apply_eq_congr {m : ℕ} (i j₁ j₂ : Fin m) :
    Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin m) ↦ g i = j₁) =
      Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin m) ↦ g i = j₂) := by
  classical
  refine Finset.card_bij (fun g _ ↦ Equiv.swap j₁ j₂ * g)
    (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h) (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [Equiv.Perm.mul_apply, hg, Equiv.swap_apply_left]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨Equiv.swap j₁ j₂ * g, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hg,
      Equiv.swap_apply_right]

/-- In `Equiv.Perm (Fin (n + 1))`, for any indices `i, j : Fin (n + 1)`, the number of permutations
`g` satisfying `g i = j` is `n!`. -/
theorem card_perm_apply_eq (n : ℕ) (i j : Fin (n + 1)) :
    Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g i = j) =
      n.factorial := by
  classical
  have hsum :
      (∑ k : Fin (n + 1),
        Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g i = k)) =
      Finset.card (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))) :=
    (Finset.card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm (Fin (n + 1)) ↦ g i)
      (s := Finset.univ) (t := Finset.univ) (fun g _ ↦ Finset.mem_univ (g i))).symm
  have hconst :
      (∑ k : Fin (n + 1),
        Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g i = k)) =
      (n + 1) * Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g i = j) := by
    simp [fun k ↦ card_perm_apply_eq_congr i k j]
  have huniv :
      Finset.card (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))) = (n + 1) * n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (hconst.symm.trans (hsum.trans huniv))

/-- In `Equiv.Perm (Fin (n + 1))`, for any indices `i, j : Fin (n + 1)`, the number of permutations
`g` satisfying `g⁻¹ i = j` is `n!`. -/
theorem card_perm_inv_apply_eq (n : ℕ) (i j : Fin (n + 1)) :
    Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ i = j) =
      n.factorial := by
  classical
  have hiff : ∀ g : Equiv.Perm (Fin (n + 1)), g⁻¹ i = j ↔ g j = i := fun g ↦ by
    constructor <;> (rintro rfl; simp)
  simp_rw [hiff]; exact card_perm_apply_eq n j i

/-- For any `m : ℕ` and indices `i, j : Fin m`, the number of permutations
`g : Equiv.Perm (Fin m)` satisfying `g i = j` is `(m - 1)!`. -/
theorem card_perm_apply_eq' {m : ℕ} (i j : Fin m) :
    Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin m) ↦ g i = j) = (m - 1).factorial := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n => simpa using card_perm_apply_eq n i j

/-- For any `m : ℕ` and indices `i, j : Fin m`, the number of permutations
`g : Equiv.Perm (Fin m)` satisfying `g⁻¹ i = j` is `(m - 1)!`. -/
theorem card_perm_inv_apply_eq' {m : ℕ} (i j : Fin m) :
    Finset.card (Finset.univ.filter fun g : Equiv.Perm (Fin m) ↦ g⁻¹ i = j) =
      (m - 1).factorial := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n => simpa using card_perm_inv_apply_eq n i j

/-- The number of permutations in `Equiv.Perm (Fin (n + 1))` fixing the last coordinate
`Fin.last n` is `n!`. -/
theorem card_perm_fix_last (n : ℕ) :
    Finset.card
        (Finset.univ.filter fun g : Equiv.Perm (Fin (n + 1)) ↦ g (Fin.last n) = Fin.last n) =
      n.factorial :=
  card_perm_apply_eq n (Fin.last n) (Fin.last n)

/-! ### Section 2.1: SymmPI Framework, Distributional Invariance, and Marginal Coverage -/

/-- A probability measure `P` on `Z` is `G`-distributionally invariant under an action
`ρ : G → Z → Z` if `Measure.map (ρ g) P = P` for every `g : G`. -/
def IsDistInvariant {G Z : Type*} [MeasurableSpace Z] (ρ : G → Z → Z) (P : Measure Z) : Prop :=
  ∀ g : G, Measure.map (ρ g) P = P

theorem isDistInvariant_def {G Z : Type*} [MeasurableSpace Z] (ρ : G → Z → Z) (P : Measure Z) :
    IsDistInvariant ρ P ↔ ∀ g : G, Measure.map (ρ g) P = P := by unfold IsDistInvariant; rfl

/-- `IsDistInvariant ρ P` is equivalent to `IdentDistrib (ρ g) id P P` for every `g : G` when each
`ρ g` is measurable. -/
theorem isDistInvariant_iff_identDistrib {G Z : Type*} [MeasurableSpace Z] {ρ : G → Z → Z}
    (hρ : ∀ g : G, Measurable (ρ g)) (P : Measure Z) :
    IsDistInvariant ρ P ↔ ∀ g : G, IdentDistrib (ρ g) id P P := by
  simp only [isDistInvariant_def]
  refine ⟨fun h g ↦ ⟨(hρ g).aemeasurable, measurable_id.aemeasurable, by simpa using h g⟩,
    fun h g ↦ by simpa using (h g).map_eq⟩

/-- Under `IsDistInvariant ρ P`, for any `g : G` with `Measurable (ρ g)`, `ρ g` and `id` are
identically distributed under `P`. -/
theorem IsDistInvariant.identDistrib {G Z : Type*} [MeasurableSpace Z] {ρ : G → Z → Z}
    {P : Measure Z} (h : IsDistInvariant ρ P) (g : G) (hg : Measurable (ρ g)) :
    IdentDistrib (ρ g) id P P :=
  ⟨hg.aemeasurable, measurable_id.aemeasurable, by simpa using h g⟩

/-- Under `IsDistInvariant ρ P`, the integral of `f (ρ g z)` equals the integral of `f z`. -/
theorem IsDistInvariant.integral_comp {G Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : G → Z → Z} {P : Measure Z}
    (h : IsDistInvariant ρ P) (g : G) (hg : AEMeasurable (ρ g) P) {f : Z → E}
    (hf : AEStronglyMeasurable f P) :
    ∫ z, f (ρ g z) ∂P = ∫ z, f z ∂P := by
  have hmap : ∫ z, f z ∂(Measure.map (ρ g) P) = ∫ z, f (ρ g z) ∂P :=
    integral_map hg (by rwa [h g])
  rw [← hmap, h g]

/-- Under `IsDistInvariant ρ P`, the measure of `ρ g ⁻¹' s` equals `P s` for any measurable `s`. -/
theorem IsDistInvariant.measure_preimage {G Z : Type*} [MeasurableSpace Z] {ρ : G → Z → Z}
    {P : Measure Z} (h : IsDistInvariant ρ P) (g : G) (hg : Measurable (ρ g)) {s : Set Z}
    (hs : MeasurableSet s) : P (ρ g ⁻¹' s) = P s := by
  rw [← Measure.map_apply hg hs, h g]

/-- Under `IsDistInvariant ρ P`, the real-valued measure of `ρ g ⁻¹' s` equals `P.real s` for any
measurable `s`. -/
theorem IsDistInvariant.measureReal_preimage {G Z : Type*} [MeasurableSpace Z] {ρ : G → Z → Z}
    {P : Measure Z} (h : IsDistInvariant ρ P) (g : G) (hg : Measurable (ρ g)) {s : Set Z}
    (hs : MeasurableSet s) : P.real (ρ g ⁻¹' s) = P.real s := by
  simp [Measure.real, h.measure_preimage g hg hs]

/-- A transformation `V : Z → Ztilde` is `G`-deterministically equivariant with respect to actions
`ρ : G → Z → Z` and `ρtilde : G → Ztilde → Ztilde` if `V (ρ g z) = ρtilde g (V z)` for all `g`
and `z`. -/
def IsDetEquivariant {G Z Ztilde : Type*} (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde)
    (V : Z → Ztilde) : Prop :=
  ∀ g : G, ∀ z : Z, V (ρ g z) = ρtilde g (V z)

theorem isDetEquivariant_def {G Z Ztilde : Type*} (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde)
    (V : Z → Ztilde) :
    IsDetEquivariant ρ ρtilde V ↔ ∀ g : G, ∀ z : Z, V (ρ g z) = ρtilde g (V z) := by
  unfold IsDetEquivariant; rfl

/-- In split conformal prediction, the coordinatewise absolute-residual transformation
`V(z)_i = |y_i - μhat(x_i)|` is `Equiv.Perm (Fin n)`-deterministically equivariant under
`permAction`. -/
def absResidualTransform {n : ℕ} {X : Type*} (μhat : X → ℝ) (z : Fin n → X × ℝ) : Fin n → ℝ :=
  fun i ↦ |(z i).2 - μhat (z i).1|

theorem absResidualTransform_def {n : ℕ} {X : Type*} (μhat : X → ℝ) (z : Fin n → X × ℝ) :
    absResidualTransform μhat z = fun i ↦ |(z i).2 - μhat (z i).1| := by
  unfold absResidualTransform; rfl

@[simp, grind =]
theorem absResidualTransform_apply {n : ℕ} {X : Type*} (μhat : X → ℝ) (z : Fin n → X × ℝ)
    (i : Fin n) : absResidualTransform μhat z i = |(z i).2 - μhat (z i).1| := by
  unfold absResidualTransform; rfl

theorem measurable_absResidualTransform {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μhat : X → ℝ} (hμ : Measurable μhat) :
    Measurable (absResidualTransform (n := n) μhat) := by
  have heq : (absResidualTransform (n := n) μhat) = fun z i ↦ |(z i).2 - μhat (z i).1| := by
    ext z i; simp
  rw [heq]
  refine Measurable.of_eval fun i ↦ ?_
  have hi : Measurable fun z : Fin n → X × ℝ ↦ z i := measurable_pi_apply i
  exact continuous_abs.measurable.comp
    ((measurable_snd.comp hi).sub (hμ.comp (measurable_fst.comp hi)))

theorem isDetEquivariant_absResidualTransform {n : ℕ} {X : Type*} (μhat : X → ℝ) :
    IsDetEquivariant (permAction (n := n) (Z₀ := X × ℝ)) (permAction (n := n) (Z₀ := ℝ))
      (absResidualTransform μhat) := fun g z ↦ by
  ext i; simp

/-- The standard SymmPI prediction set
`T^{SymmPI}(z_obs) = {z ∈ Z | ψ(V(z)) ≤ t(V(z)) ∧ obs(z) = z_obs}`. -/
def symmpiPredictionSet {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t : Ztilde → ℝ) (z_obs : O) : Set Z :=
  {z : Z | ψ (V z) ≤ t (V z) ∧ obs z = z_obs}

theorem symmpiPredictionSet_def {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t : Ztilde → ℝ) (z_obs : O) :
    symmpiPredictionSet obs V ψ t z_obs = {z : Z | ψ (V z) ≤ t (V z) ∧ obs z = z_obs} := by
  unfold symmpiPredictionSet; rfl

@[simp, grind =]
theorem mem_symmpiPredictionSet_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t : Ztilde → ℝ) (z_obs : O) (z : Z) :
    z ∈ symmpiPredictionSet obs V ψ t z_obs ↔ ψ (V z) ≤ t (V z) ∧ obs z = z_obs := by
  unfold symmpiPredictionSet; rfl

theorem mem_symmpiPredictionSet_self_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t : Ztilde → ℝ) (z : Z) :
    z ∈ symmpiPredictionSet obs V ψ t (obs z) ↔ ψ (V z) ≤ t (V z) := by simp [symmpiPredictionSet]

/-- Finite-group SymmPI marginal coverage guarantee: if `P` is a `G`-distributionally invariant
probability measure on `Z`, `V : Z → Ztilde` is `G`-deterministically equivariant, `t : Ztilde → ℝ`
is `ρtilde`-invariant along orbits, and `t (V z)` satisfies the `(1 - α)` orbit-quantile bound
`(1 - α) * |G| ≤ ∑_{g ∈ G} 1{ψ(ρtilde g (V z)) ≤ t(V z)}` for all `z`, then
`1 - α ≤ P(Z ∈ T^{SymmPI}(obs(Z)))`. -/
theorem symmpiPredictionSet_marginal_coverage {G Z O Ztilde : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t : Ztilde → ℝ) (α : ℝ)
    (hρ : ∀ g : G, Measurable (ρ g))
    (hS : MeasurableSet {z : Z | ψ (V z) ≤ t (V z)})
    (hdist : IsDistInvariant ρ P)
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (ht_inv : ∀ g : G, ∀ w : Ztilde, t (ρtilde g w) = t w)
    (hquant : ∀ z : Z, (1 - α) * (Fintype.card G : ℝ) ≤
      ∑ g : G, if ψ (ρtilde g (V z)) ≤ t (V z) then (1 : ℝ) else 0) :
    1 - α ≤ P.real {z : Z | z ∈ symmpiPredictionSet obs V ψ t (obs z)} := by
  classical
  let S : Set Z := {z : Z | ψ (V z) ≤ t (V z)}
  have hS_eq : {z : Z | z ∈ symmpiPredictionSet obs V ψ t (obs z)} = S := by ext z; simp [S]
  rw [hS_eq]
  have hind_eq : ∀ (g : G) (z : Z),
      (if ψ (ρtilde g (V z)) ≤ t (V z) then (1 : ℝ) else 0) =
        S.indicator (fun _ ↦ (1 : ℝ)) (ρ g z) := by
    intro g z
    have hmem : ρ g z ∈ S ↔ ψ (ρtilde g (V z)) ≤ t (V z) := by
      simp only [S, Set.mem_ofPred_eq, hequiv g z, ht_inv g (V z)]
    by_cases h : ψ (ρtilde g (V z)) ≤ t (V z)
    · rw [ite_eq_left h, Set.indicator_of_mem (hmem.mpr h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (hmem.not.mpr h)]
  have hint_g : ∀ g : G, Integrable (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ρ g z)) P := fun g ↦
    ((integrable_const (1 : ℝ)).indicator (hS.preimage (hρ g)))
  have h_int_each : ∀ g : G, (∫ z, S.indicator (fun _ ↦ (1 : ℝ)) (ρ g z) ∂P) = P.real S := by
    intro g
    rw [hdist.integral_comp g (hρ g).aemeasurable
      ((integrable_const (1 : ℝ)).indicator hS).aestronglyMeasurable,
      integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have h_int_sum :
      (∫ z, (∑ g : G, if ψ (ρtilde g (V z)) ≤ t (V z) then (1 : ℝ) else 0) ∂P) =
        (Fintype.card G : ℝ) * P.real S := by
    simp_rw [hind_eq]
    rw [integral_finsetSum Finset.univ (fun g _ ↦ hint_g g)]
    simp [h_int_each]
  have h_le_int :
      (1 - α) * (Fintype.card G : ℝ) ≤
        ∫ z, (∑ g : G, if ψ (ρtilde g (V z)) ≤ t (V z) then (1 : ℝ) else 0) ∂P := by
    have hconst : (1 - α) * (Fintype.card G : ℝ) =
        ∫ _ : Z, (1 - α) * (Fintype.card G : ℝ) ∂P := by simp
    rw [hconst]
    refine integral_mono (integrable_const _) ?_ hquant
    simp_rw [hind_eq]
    exact integrable_finsetSum Finset.univ (fun g _ ↦ hint_g g)
  rw [h_int_sum, mul_comm (Fintype.card G : ℝ) (P.real S)] at h_le_int
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  exact le_of_mul_le_mul_right h_le_int hcard_pos

/-- The uniform empirical orbit measure on `ℝ` induced by `G`-action `ρtilde` and test function
`ψ : Ztilde → ℝ` at a transformed point `w : Ztilde`:
`μ_w = |G|⁻¹ ∑_{g ∈ G} δ_{ψ(ρtilde g w)}`. -/
noncomputable def orbitMeasure {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (w : Ztilde) : Measure ℝ :=
  (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, Measure.dirac (ψ (ρtilde g w))

theorem orbitMeasure_def {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (w : Ztilde) :
    orbitMeasure ρtilde ψ w =
      (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, Measure.dirac (ψ (ρtilde g w)) := by
  unfold orbitMeasure; rfl

@[simp, grind =]
theorem orbitMeasure_apply {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (w : Ztilde) (s : Set ℝ) :
    orbitMeasure ρtilde ψ w s =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, Measure.dirac (ψ (ρtilde g w)) s := by
  simp [orbitMeasure]

/-- For a finite nonempty group `G`, `orbitMeasure ρtilde ψ w` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_orbitMeasure {G Ztilde : Type*} [Fintype G] [Nonempty G]
    (ρtilde : G → Ztilde → Ztilde) (ψ : Ztilde → ℝ) (w : Ztilde) :
    IsProbabilityMeasure (orbitMeasure ρtilde ψ w) := by
  refine ⟨?_⟩
  rw [orbitMeasure_apply]
  have hsum : ∑ g : G, Measure.dirac (ψ (ρtilde g w)) Set.univ = (Fintype.card G : ℝ≥0∞) := by
    simp
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- The real measure assigned by `orbitMeasure ρtilde ψ w` to `Set.Iic x` equals the empirical
fraction `|G|⁻¹ ∑_{g ∈ G} 1{ψ(ρtilde g w) ≤ x}`. -/
theorem orbitMeasure_real_Iic {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (w : Ztilde) (x : ℝ) :
    (orbitMeasure ρtilde ψ w).real (Set.Iic x) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, if ψ (ρtilde g w) ≤ x then (1 : ℝ) else 0 := by
  classical
  rw [Measure.real, orbitMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h : ψ (ρtilde g w) ≤ x
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem h, Pi.one_apply,
        ENNReal.toReal_one, ite_eq_left h]
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem h, ENNReal.toReal_zero,
        ite_eq_right h]
  · intro g _
    exact (measure_lt_top (Measure.dirac (ψ (ρtilde g w))) (Set.Iic x)).ne

/-- Cumulative distribution function formula for `orbitMeasure ρtilde ψ w`:
`cdf (orbitMeasure ρtilde ψ w) x = |G|⁻¹ ∑_{g ∈ G} 1{ψ(ρtilde g w) ≤ x}`. -/
theorem cdf_orbitMeasure {G Ztilde : Type*} [Fintype G] [Nonempty G]
    (ρtilde : G → Ztilde → Ztilde) (ψ : Ztilde → ℝ) (w : Ztilde) (x : ℝ) :
    cdf (orbitMeasure ρtilde ψ w) x =
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, if ψ (ρtilde g w) ≤ x then (1 : ℝ) else 0 := by
  rw [cdf_eq_real, orbitMeasure_real_Iic]

/-- If `ρtilde` is a left group action of `G` on `Ztilde`, then `orbitMeasure ρtilde ψ` is
invariant along `G`-orbits: `orbitMeasure ρtilde ψ (ρtilde g w) = orbitMeasure ρtilde ψ w`. -/
theorem orbitMeasure_action {G Ztilde : Type*} [Group G] [Fintype G]
    (ρtilde : G → Ztilde → Ztilde)
    (hact : ∀ g₁ g₂ : G, ∀ w : Ztilde, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (ψ : Ztilde → ℝ) (g : G) (w : Ztilde) :
    orbitMeasure ρtilde ψ (ρtilde g w) = orbitMeasure ρtilde ψ w := by
  ext s hs
  rw [orbitMeasure_apply, orbitMeasure_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  simp [hact h g w]

/-- If each `w ↦ ψ (ρtilde g w)` is measurable, then `w ↦ orbitMeasure ρtilde ψ w` is measurable
with respect to the Giry σ-algebra on `Measure ℝ`. -/
theorem measurable_orbitMeasure {G Ztilde : Type*} [Fintype G] [MeasurableSpace Ztilde]
    (ρtilde : G → Ztilde → Ztilde) (ψ : Ztilde → ℝ)
    (hψ : ∀ g : G, Measurable fun w : Ztilde ↦ ψ (ρtilde g w)) :
    Measurable (orbitMeasure ρtilde ψ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun w : Ztilde ↦ orbitMeasure ρtilde ψ w s) =
      fun w : Ztilde ↦ (Fintype.card G : ℝ≥0∞)⁻¹ *
        ∑ g : G, Set.indicator s (fun _ ↦ (1 : ℝ≥0∞)) (ψ (ρtilde g w)) := by
    ext w
    rw [orbitMeasure_apply]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Measure.dirac_apply' _ hs]; rfl
  rw [heq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun g _ ↦ ?_
  exact (measurable_const.indicator hs).comp (hψ g)

/-- The SymmPI `(1 - α)` orbit-quantile threshold `t_{V(z)} = Q_{1-α}(ψ(ρtilde(G) w), G ~ U)`,
defined as `(orbitMeasure ρtilde ψ w).quantile (1 - α)`. -/
noncomputable def orbitQuantile {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (w : Ztilde) : ℝ :=
  (orbitMeasure ρtilde ψ w).quantile (1 - α)

theorem orbitQuantile_def {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (w : Ztilde) :
    orbitQuantile ρtilde ψ α w = (orbitMeasure ρtilde ψ w).quantile (1 - α) := by
  unfold orbitQuantile; rfl

@[simp, grind =]
theorem orbitQuantile_apply {G Ztilde : Type*} [Fintype G] (ρtilde : G → Ztilde → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (w : Ztilde) :
    orbitQuantile ρtilde ψ α w = (orbitMeasure ρtilde ψ w).quantile (1 - α) := by
  unfold orbitQuantile; rfl

/-- If `ρtilde` is a left group action of `G` on `Ztilde`, then `orbitQuantile ρtilde ψ α` is
invariant along `G`-orbits: `orbitQuantile ρtilde ψ α (ρtilde g w) = orbitQuantile ρtilde ψ α w`. -/
theorem orbitQuantile_action {G Ztilde : Type*} [Group G] [Fintype G]
    (ρtilde : G → Ztilde → Ztilde)
    (hact : ∀ g₁ g₂ : G, ∀ w : Ztilde, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (ψ : Ztilde → ℝ) (α : ℝ) (g : G) (w : Ztilde) :
    orbitQuantile ρtilde ψ α (ρtilde g w) = orbitQuantile ρtilde ψ α w := by
  rw [orbitQuantile_apply, orbitQuantile_apply, orbitMeasure_action ρtilde hact ψ g w]

/-- The `(1 - α)` orbit-quantile `orbitQuantile ρtilde ψ α w` satisfies the empirical quantile
coverage bound `(1 - α) * |G| ≤ ∑_{g ∈ G} 1{ψ(ρtilde g w) ≤ orbitQuantile ρtilde ψ α w}` for every
`0 < α` and `w : Ztilde`. -/
theorem le_sum_orbitQuantile {G Ztilde : Type*} [Fintype G] [Nonempty G]
    (ρtilde : G → Ztilde → Ztilde) (ψ : Ztilde → ℝ) {α : ℝ} (hα : 0 < α) (w : Ztilde) :
    (1 - α) * (Fintype.card G : ℝ) ≤
      ∑ g : G, if ψ (ρtilde g w) ≤ orbitQuantile ρtilde ψ α w then (1 : ℝ) else 0 := by
  have h1 : 1 - α < 1 := sub_lt_self 1 hα
  have hcdf : 1 - α ≤ cdf (orbitMeasure ρtilde ψ w) (orbitQuantile ρtilde ψ α w) :=
    Measure.le_cdf_quantile (orbitMeasure ρtilde ψ w) h1
  rw [cdf_orbitMeasure, one_div] at hcdf
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hmul := mul_le_mul_of_nonneg_right hcdf hcard_pos.le
  rwa [inv_mul_eq_div, div_mul_cancel₀ _ hcard_pos.ne'] at hmul

/-- Measurability of `w ↦ orbitQuantile ρtilde ψ α w` whenever each `w ↦ ψ (ρtilde g w)` is
measurable. -/
theorem measurable_orbitQuantile {G Ztilde : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Ztilde] (ρtilde : G → Ztilde → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ)
    (hψ : ∀ g : G, Measurable fun w : Ztilde ↦ ψ (ρtilde g w)) :
    Measurable (orbitQuantile ρtilde ψ α) := by
  by_cases h0 : 1 - α ≤ 0
  · have hconst : orbitQuantile ρtilde ψ α = fun _ ↦ 0 := by
      ext w
      exact Measure.quantile_of_nonpos _ h0
    rw [hconst]
    exact measurable_const
  · by_cases h1 : 1 < 1 - α
    · have hconst : orbitQuantile ρtilde ψ α = fun _ ↦ 0 := by
        ext w
        exact Measure.quantile_of_one_lt _ h1
      rw [hconst]
      exact measurable_const
    · by_cases heq1 : 1 - α = 1
      · refine measurable_of_Iic fun x ↦ ?_
        have hset : orbitQuantile ρtilde ψ α ⁻¹' Set.Iic x =
            {w : Ztilde | ∀ g : G, ψ (ρtilde g w) ≤ x} := by
          ext w
          have hprob : IsProbabilityMeasure (orbitMeasure ρtilde ψ w) := inferInstance
          have hcdf1 : ∀ y : ℝ, cdf (orbitMeasure ρtilde ψ w) y = 1 ↔
              ∀ g : G, ψ (ρtilde g w) ≤ y := by
            intro y
            rw [cdf_orbitMeasure]
            have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
              exact_mod_cast Fintype.card_pos (α := G)
            constructor
            · intro h
              have hsum_eq : ∑ g : G, (if ψ (ρtilde g w) ≤ y then (1 : ℝ) else 0) =
                  (Fintype.card G : ℝ) := by
                have h' := congr_arg ((Fintype.card G : ℝ) * ·) h
                simpa [one_div, hcard_pos.ne'] using h'
              intro g
              by_contra hng
              have hlt : (∑ h : G, if ψ (ρtilde h w) ≤ y then (1 : ℝ) else 0) <
                  ∑ _h : G, (1 : ℝ) := by
                refine Finset.sum_lt_sum (fun h _ ↦ by split_ifs <;> norm_num) ?_
                exact ⟨g, Finset.mem_univ g, by simp [hng]⟩
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
              linarith
            · intro hall
              have hsum_eq : ∑ g : G, (if ψ (ρtilde g w) ≤ y then (1 : ℝ) else 0) =
                  (Fintype.card G : ℝ) := by
                simp [hall]
              rw [hsum_eq, one_div, inv_mul_cancel₀ hcard_pos.ne']
          have hq1 : (orbitMeasure ρtilde ψ w).quantile 1 ≤ x ↔
              cdf (orbitMeasure ρtilde ψ w) x = 1 := by
            have hle_one : ∀ y, cdf (orbitMeasure ρtilde ψ w) y ≤ 1 := cdf_le_one _
            constructor
            · intro hqx
              have hM_mem : ∀ y, (∀ g : G, ψ (ρtilde g w) ≤ y) →
                  1 ≤ cdf (orbitMeasure ρtilde ψ w) y := fun y hy ↦ ((hcdf1 y).mpr hy).ge
              have hnonempty : {y : ℝ | 1 ≤ cdf (orbitMeasure ρtilde ψ w) y}.Nonempty := by
                classical
                let M := (Finset.univ : Finset G).image (fun g ↦ ψ (ρtilde g w))
                have hne : M.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
                refine ⟨M.max' hne, hM_mem (M.max' hne) fun g ↦ ?_⟩
                exact Finset.le_max' M _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
              have hle_max : ∀ g : G, ψ (ρtilde g w) ≤ x := by
                intro g
                by_contra hng
                have hx_lt : x < ψ (ρtilde g w) := lt_of_not_ge hng
                have hlt_one : ∀ y < ψ (ρtilde g w), cdf (orbitMeasure ρtilde ψ w) y < 1 := by
                  intro y hy
                  refine lt_of_le_of_ne (hle_one y) fun heq ↦ ?_
                  exact hy.not_ge ((hcdf1 y).mp heq g)
                have hle_q : ψ (ρtilde g w) ≤ (orbitMeasure ρtilde ψ w).quantile 1 := by
                  rw [Measure.quantile_def]
                  refine le_csInf hnonempty fun y hy ↦ ?_
                  by_contra hlt_y
                  exact (hlt_one y (lt_of_not_ge hlt_y)).not_ge hy
                exact hx_lt.not_ge (hle_q.trans hqx)
              exact (hcdf1 x).mpr hle_max
            · intro hcx
              rw [Measure.quantile_def]
              exact csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hcx.ge
          simp only [Set.mem_preimage, Set.mem_Iic, orbitQuantile_apply, heq1]
          exact hq1.trans (hcdf1 x)
        rw [hset]
        have heq_iInter : {w : Ztilde | ∀ g : G, ψ (ρtilde g w) ≤ x} =
            ⋂ g : G, {w : Ztilde | ψ (ρtilde g w) ≤ x} := by ext w; simp
        rw [heq_iInter]
        exact MeasurableSet.iInter fun g ↦ (hψ g) measurableSet_Iic
      · have h0' : 0 < 1 - α := lt_of_not_ge h0
        have h1' : 1 - α < 1 := lt_of_le_of_ne (le_of_not_gt h1) heq1
        let lvl : Set.Ioo (0 : ℝ) 1 := ⟨1 - α, h0', h1'⟩
        have heq : orbitQuantile ρtilde ψ α =
            (fun q : Ztilde × Set.Ioo (0 : ℝ) 1 ↦ (orbitMeasure ρtilde ψ q.1).quantile q.2) ∘
              (fun w : Ztilde ↦ (w, lvl)) := rfl
        rw [heq]
        refine (Measure.measurable_quantile_cdf_family (orbitMeasure ρtilde ψ)
          (measurable_orbitMeasure ρtilde ψ hψ)
          (fun w ↦ isProbabilityMeasure_orbitMeasure ρtilde ψ w)).comp ?_
        exact measurable_id.prodMk measurable_const

/-- Unconditional SymmPI marginal coverage guarantee with the canonical orbit-quantile threshold
`t := orbitQuantile ρtilde ψ α`: if `P` is a `G`-distributionally invariant probability measure on
`Z` under a measurable action `ρ`, `V : Z → Ztilde` is `G`-deterministically equivariant and
measurable, `ρtilde` is a left group action with measurable `w ↦ ψ (ρtilde g w)`, and `0 < α`, then
`1 - α ≤ P.real {z : Z | z ∈ symmpiPredictionSet obs V ψ (orbitQuantile ρtilde ψ α) (obs z)}`. -/
theorem symmpiPredictionSet_orbitQuantile_marginal_coverage {G Z O Ztilde : Type*}
    [Group G] [Fintype G] [MeasurableSpace Z] [MeasurableSpace Ztilde]
    (P : Measure Z) [IsProbabilityMeasure P]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde)
    (hact : ∀ g₁ g₂ : G, ∀ w : Ztilde, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ)
    (hρ : ∀ g : G, Measurable (ρ g))
    (hV : Measurable V)
    (hψ : Measurable ψ)
    (hψ_comp : ∀ g : G, Measurable fun w : Ztilde ↦ ψ (ρtilde g w))
    (hdist : IsDistInvariant ρ P)
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (hα : 0 < α) :
    1 - α ≤
      P.real {z : Z | z ∈ symmpiPredictionSet obs V ψ (orbitQuantile ρtilde ψ α) (obs z)} := by
  have hS : MeasurableSet {z : Z | ψ (V z) ≤ orbitQuantile ρtilde ψ α (V z)} :=
    measurableSet_le (hψ.comp hV) ((measurable_orbitQuantile ρtilde ψ α hψ_comp).comp hV)
  exact symmpiPredictionSet_marginal_coverage P ρ ρtilde obs V ψ (orbitQuantile ρtilde ψ α) α
    hρ hS hdist hequiv (orbitQuantile_action ρtilde hact ψ α) (fun z ↦ le_sum_orbitQuantile
      ρtilde ψ hα (V z))

/-- In split conformal prediction with `n` calibration pairs and test feature `x_{n+1}`, the
observation map extracts `((X_1, Y_1), ..., (X_n, Y_n), X_{n+1})`. -/
def splitConformalObs (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) :
    (Fin n → X × ℝ) × X :=
  (fun i ↦ z i.castSucc, (z (Fin.last n)).1)

theorem splitConformalObs_def (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) :
    splitConformalObs n z = (fun i ↦ z i.castSucc, (z (Fin.last n)).1) := by
  unfold splitConformalObs; rfl

@[simp, grind =]
theorem splitConformalObs_apply (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) :
    splitConformalObs n z = (fun i ↦ z i.castSucc, (z (Fin.last n)).1) := by
  unfold splitConformalObs; rfl

/-- Evaluating `lastCoordProj n` on `absResidualTransform μhat z` gives the test point's
absolute residual `|(z (Fin.last n)).2 - μhat (z (Fin.last n)).1|`. -/
@[grind =]
theorem lastCoordProj_absResidualTransform (n : ℕ) {X : Type*} (μhat : X → ℝ)
    (z : Fin (n + 1) → X × ℝ) :
    lastCoordProj n (absResidualTransform μhat z) =
      |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1| := by
  simp [lastCoordProj_apply, absResidualTransform_apply]

/-- In split conformal prediction, the uniform `Equiv.Perm (Fin (n + 1))` orbit measure of
`lastCoordProj n` on `absResidualTransform μhat z` equals the empirical distribution of the `n + 1`
absolute residuals `|(z i).2 - μhat (z i).1|` (each coordinate appearing with multiplicity `n!`). -/
theorem orbitMeasure_permAction_lastCoordProj_absResidualTransform (n : ℕ) {X : Type*}
    (μhat : X → ℝ) (z : Fin (n + 1) → X × ℝ) :
    orbitMeasure (permAction (n := n + 1) (Z₀ := ℝ)) (lastCoordProj n)
        (absResidualTransform μhat z) =
      ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac |(z i).2 - μhat (z i).1| := by
  classical
  ext s hs
  rw [orbitMeasure_apply, smul_apply, smul_eq_mul]
  have hsum_eval : ∀ (t : Finset (Fin (n + 1))) (f : Fin (n + 1) → Measure ℝ),
      (∑ i ∈ t, f i) s = ∑ i ∈ t, f i s := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_eval]
  have hperm : ∀ g : Equiv.Perm (Fin (n + 1)),
      Measure.dirac (lastCoordProj n (permAction g (absResidualTransform μhat z))) s =
        Measure.dirac |(z (g⁻¹ (Fin.last n))).2 - μhat (z (g⁻¹ (Fin.last n))).1| s := by
    intro g
    simp [lastCoordProj_apply, permAction_apply, absResidualTransform_apply]
  simp_rw [hperm]
  have hfiber :
      ∑ g : Equiv.Perm (Fin (n + 1)),
        Measure.dirac |(z (g⁻¹ (Fin.last n))).2 - μhat (z (g⁻¹ (Fin.last n))).1| s =
      ∑ i : Fin (n + 1), ∑ _g ∈ Finset.univ.filter
          (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
        Measure.dirac |(z i).2 - μhat (z i).1| s := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))
      (g := fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n))
      (f := fun g : Equiv.Perm (Fin (n + 1)) ↦
        Measure.dirac |(z (g⁻¹ (Fin.last n))).2 - μhat (z (g⁻¹ (Fin.last n))).1| s)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
    rw [(Finset.mem_filter.mp hg).2]
  rw [hfiber]
  have hcount :
      ∑ i : Fin (n + 1), ∑ _g ∈ Finset.univ.filter
          (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
        Measure.dirac |(z i).2 - μhat (z i).1| s =
      (n.factorial : ℝ≥0∞) * ∑ i : Fin (n + 1), Measure.dirac |(z i).2 - μhat (z i).1| s := by
    simp only [Finset.sum_const, nsmul_eq_mul, card_perm_inv_apply_eq n (Fin.last n) _,
      Finset.mul_sum]
  rw [hcount, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hinv_mul : (((n : ℝ≥0∞) + 1) * (n.factorial : ℝ≥0∞))⁻¹ =
      ((n : ℝ≥0∞) + 1)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))
  rw [hinv_mul]
  have hfac_ne_zero : (n.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_ne_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((n : ℝ≥0∞) + 1)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ *
        ((n.factorial : ℝ≥0∞) * ∑ i : Fin (n + 1), Measure.dirac |(z i).2 - μhat (z i).1| s)
      = ((n : ℝ≥0∞) + 1)⁻¹ * (((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) *
          ∑ i : Fin (n + 1), Measure.dirac |(z i).2 - μhat (z i).1| s) := by ring
    _ = ((n : ℝ≥0∞) + 1)⁻¹ * ∑ i : Fin (n + 1), Measure.dirac |(z i).2 - μhat (z i).1| s := by
          rw [ENNReal.inv_mul_cancel hfac_ne_zero hfac_ne_top, one_mul]

/-- Substituting `z' = Fin.snoc (fun i ↦ z i.castSucc) ((z (Fin.last n)).1, y)` characterizes
the candidate outcomes `y : ℝ` included in the SymmPI split conformal prediction set
`symmpiPredictionSet (splitConformalObs n) (absResidualTransform μhat) (lastCoordProj n) ...`:
`|y - μhat x_{n+1}| ≤ Q_{1-α}({S_1, ..., S_n, |y - μhat x_{n+1}|})`. -/
theorem splitConformalPredictionSet_eq (n : ℕ) {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (z : Fin (n + 1) → X × ℝ) :
    {y : ℝ | Fin.snoc (fun i ↦ z i.castSucc) ((z (Fin.last n)).1, y) ∈
        symmpiPredictionSet (splitConformalObs n) (absResidualTransform μhat) (lastCoordProj n)
          (orbitQuantile (permAction (n := n + 1) (Z₀ := ℝ)) (lastCoordProj n) α)
          (splitConformalObs n z)} =
      {y : ℝ | |y - μhat (z (Fin.last n)).1| ≤
        (((n + 1 : ℝ≥0∞)⁻¹ •
            (∑ i : Fin n, Measure.dirac |(z i.castSucc).2 - μhat (z i.castSucc).1| +
              Measure.dirac |y - μhat (z (Fin.last n)).1|)).quantile (1 - α))} := by
  ext y
  let z' : Fin (n + 1) → X × ℝ :=
    Fin.snoc (fun i ↦ z i.castSucc) ((z (Fin.last n)).1, y)
  have hobs : splitConformalObs n z' = splitConformalObs n z := by
    rw [splitConformalObs_apply, splitConformalObs_apply]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp [z', Fin.snoc_castSucc]
    · simp [z', Fin.snoc_last]
  have hscore : lastCoordProj n (absResidualTransform μhat z') =
      |y - μhat (z (Fin.last n)).1| := by
    simp [z', Fin.snoc_last]
  have hmeas : orbitMeasure (permAction (n := n + 1) (Z₀ := ℝ)) (lastCoordProj n)
      (absResidualTransform μhat z') =
      (n + 1 : ℝ≥0∞)⁻¹ •
        (∑ i : Fin n, Measure.dirac |(z i.castSucc).2 - μhat (z i.castSucc).1| +
          Measure.dirac |y - μhat (z (Fin.last n)).1|) := by
    rw [orbitMeasure_permAction_lastCoordProj_absResidualTransform, Fin.sum_univ_castSucc]
    simp [z', Fin.snoc_castSucc, Fin.snoc_last]
  change (Fin.snoc (fun i ↦ z i.castSucc) ((z (Fin.last n)).1, y)) ∈
      symmpiPredictionSet (splitConformalObs n) (absResidualTransform μhat) (lastCoordProj n)
        (orbitQuantile (permAction (n := n + 1) (Z₀ := ℝ)) (lastCoordProj n) α)
        (splitConformalObs n z) ↔
    |y - μhat (z (Fin.last n)).1| ≤
      (((n + 1 : ℝ≥0∞)⁻¹ •
          (∑ i : Fin n, Measure.dirac |(z i.castSucc).2 - μhat (z i.castSucc).1| +
            Measure.dirac |y - μhat (z (Fin.last n)).1|)).quantile (1 - α))
  rw [mem_symmpiPredictionSet_iff, show (Fin.snoc (fun i ↦ z i.castSucc) ((z (Fin.last n)).1, y)) =
    z' from rfl, hobs]
  simp only [and_true, hscore, orbitQuantile_apply, hmeas]

/-- Marginal coverage guarantee for split conformal prediction deduced from
`symmpiPredictionSet_orbitQuantile_marginal_coverage` under `Equiv.Perm (Fin (n + 1))`
exchangeability. -/
theorem splitConformal_marginal_coverage (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P]
    (μhat : X → ℝ) (hμ : Measurable μhat) (α : ℝ) (hα : 0 < α)
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P) :
    1 - α ≤ P.real {z : Fin (n + 1) → X × ℝ |
      |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1| ≤
        (((n + 1 : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1),
          Measure.dirac |(z i).2 - μhat (z i).1|).quantile (1 - α))} := by
  have hcov := symmpiPredictionSet_orbitQuantile_marginal_coverage P
    (permAction (n := n + 1) (Z₀ := X × ℝ)) (permAction (n := n + 1) (Z₀ := ℝ))
    (fun g₁ g₂ w ↦ permAction_mul g₁ g₂ w) (splitConformalObs n)
    (absResidualTransform μhat) (lastCoordProj n) α
    (fun g ↦ measurable_permAction g) (measurable_absResidualTransform hμ)
    (measurable_pi_apply (Fin.last n))
    (fun g ↦ measurable_pi_apply (g⁻¹ (Fin.last n)))
    hexch (isDetEquivariant_absResidualTransform μhat) hα
  have heq :
      {z : Fin (n + 1) → X × ℝ |
        z ∈ symmpiPredictionSet (splitConformalObs n) (absResidualTransform μhat)
          (lastCoordProj n)
          (orbitQuantile (permAction (n := n + 1) (Z₀ := ℝ)) (lastCoordProj n) α)
          (splitConformalObs n z)} =
      {z : Fin (n + 1) → X × ℝ |
        |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1| ≤
          (((n + 1 : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1),
            Measure.dirac |(z i).2 - μhat (z i).1|).quantile (1 - α))} := by
    ext z
    simp [orbitQuantile_apply, orbitMeasure_permAction_lastCoordProj_absResidualTransform]
  rwa [← heq]


/-! ### Section 2.2: Multi-Accuracy and Equivalence with Conditional Coverage -/

/-- The coverage event `{z ∈ Z | z ∈ C (obs z)}` for a prediction set `C : O → Set Z`. -/
def covSet {Z O : Type*} (obs : Z → O) (C : O → Set Z) : Set Z := {z : Z | z ∈ C (obs z)}

theorem covSet_def {Z O : Type*} (obs : Z → O) (C : O → Set Z) :
    covSet obs C = {z : Z | z ∈ C (obs z)} := by unfold covSet; rfl

@[simp, grind =]
theorem mem_covSet_iff {Z O : Type*} (obs : Z → O) (C : O → Set Z) (z : Z) :
    z ∈ covSet obs C ↔ z ∈ C (obs z) := by unfold covSet; rfl

/-- The real-valued indicator `1{z ∈ C (obs z)}` of the coverage event `covSet obs C`. -/
noncomputable def covIndicator {Z O : Type*} (obs : Z → O) (C : O → Set Z) (z : Z) : ℝ :=
  (covSet obs C).indicator (fun _ ↦ (1 : ℝ)) z

theorem covIndicator_def {Z O : Type*} (obs : Z → O) (C : O → Set Z) :
    covIndicator obs C = (covSet obs C).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z; unfold covIndicator; rfl

@[simp, grind =]
theorem covIndicator_apply {Z O : Type*} (obs : Z → O) (C : O → Set Z) (z : Z) :
    covIndicator obs C z = (covSet obs C).indicator (fun _ ↦ (1 : ℝ)) z := by
  unfold covIndicator; rfl

theorem covIndicator_of_mem {Z O : Type*} {obs : Z → O} {C : O → Set Z} {z : Z}
    (hz : z ∈ C (obs z)) : covIndicator obs C z = 1 :=
  Set.indicator_of_mem (s := covSet obs C) hz _

theorem covIndicator_of_notMem {Z O : Type*} {obs : Z → O} {C : O → Set Z} {z : Z}
    (hz : z ∉ C (obs z)) : covIndicator obs C z = 0 :=
  Set.indicator_of_notMem (s := covSet obs C) hz _

theorem covIndicator_nonneg {Z O : Type*} (obs : Z → O) (C : O → Set Z) (z : Z) :
    0 ≤ covIndicator obs C z :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z

theorem covIndicator_le_one {Z O : Type*} (obs : Z → O) (C : O → Set Z) (z : Z) :
    covIndicator obs C z ≤ 1 := by
  by_cases hz : z ∈ covSet obs C <;> simp [covIndicator, hz]

/-- Exact almost-sure conditional coverage at level `1 - α` given `obs`: the conditional
expectation of `covIndicator obs C` with respect to the pullback σ-algebra
`MeasurableSpace.comap obs ‹MeasurableSpace O›` is `P`-almost everywhere equal to `1 - α`. -/
def IsAlmostSureCondCoverage {Z O : Type*} [MeasurableSpace Z] [MeasurableSpace O]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) : Prop :=
  P[covIndicator obs C | MeasurableSpace.comap obs ‹MeasurableSpace O›] =ᵐ[P] fun _ ↦ 1 - α

theorem isAlmostSureCondCoverage_def {Z O : Type*} [MeasurableSpace Z] [MeasurableSpace O]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) :
    IsAlmostSureCondCoverage P obs C α ↔
      P[covIndicator obs C | MeasurableSpace.comap obs ‹MeasurableSpace O›] =ᵐ[P]
        fun _ ↦ 1 - α := by
  unfold IsAlmostSureCondCoverage; rfl

/-- Multi-accuracy at level `1 - α`: for every bounded, non-negative, measurable weight function
`f : O → ℝ`, the weighted coverage residual has expectation zero:
`E[f(obs(Z)) (1{Z ∈ C(obs(Z))} - (1 - α))] = 0`. -/
def IsMultiAccurate {Z O : Type*} [MeasurableSpace Z] [MeasurableSpace O]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) : Prop :=
  ∀ f : O → ℝ, Measurable f → (∀ o, 0 ≤ f o) → (∃ B : ℝ, ∀ o, f o ≤ B) →
    ∫ z, f (obs z) * (covIndicator obs C z - (1 - α)) ∂P = 0

theorem isMultiAccurate_def {Z O : Type*} [MeasurableSpace Z] [MeasurableSpace O]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) :
    IsMultiAccurate P obs C α ↔
      ∀ f : O → ℝ, Measurable f → (∀ o, 0 ≤ f o) → (∃ B : ℝ, ∀ o, f o ≤ B) →
        ∫ z, f (obs z) * (covIndicator obs C z - (1 - α)) ∂P = 0 := by
  unfold IsMultiAccurate; rfl

/-- Equivalence of exact almost-sure conditional coverage and multi-accuracy:
`P(Z ∈ C(obs(Z)) | obs(Z)) = 1 - α` almost surely if and only if
`E[f(obs(Z)) (1{Z ∈ C(obs(Z))} - (1 - α))] = 0` for all bounded non-negative measurable functions
`f : O → ℝ`. -/
theorem isAlmostSureCondCoverage_iff_isMultiAccurate
    {Z O : Type*} [mZ : MeasurableSpace Z] [mO : MeasurableSpace O]
    (P : Measure Z) [IsProbabilityMeasure P] (obs : Z → O) (C : O → Set Z) (α : ℝ)
    (hobs : Measurable obs) (hC : MeasurableSet (covSet obs C)) :
    IsAlmostSureCondCoverage P obs C α ↔ IsMultiAccurate P obs C α := by
  simp only [isAlmostSureCondCoverage_def, isMultiAccurate_def]
  let m : MeasurableSpace Z := MeasurableSpace.comap obs mO
  have hm : m ≤ mZ := hobs.comap_le
  have h_trim_fin : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have h_ind_int : Integrable (covIndicator obs C) P := (integrable_const (1 : ℝ)).indicator hC
  have h_const_int : Integrable (fun _ : Z ↦ 1 - α) P := integrable_const (1 - α)
  have hg_int : Integrable (fun z : Z ↦ covIndicator obs C z - (1 - α)) P :=
    h_ind_int.sub h_const_int
  constructor
  · intro hcov f hf_meas hf_nonneg ⟨B, hf_bdd⟩
    have hF_meas : Measurable[m] (fun z ↦ f (obs z)) := hf_meas.comp (comap_measurable obs)
    have hF_m : StronglyMeasurable[m] (fun z ↦ f (obs z)) := hF_meas.stronglyMeasurable
    have hF_bound : ∀ᵐ z ∂P, ‖f (obs z)‖ ≤ B :=
      Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg (obs z))]; exact hf_bdd (obs z)
    have h_pull :
        P[fun z ↦ f (obs z) * (covIndicator obs C z - (1 - α)) | m] =ᵐ[P]
          fun z ↦ f (obs z) * P[fun z ↦ covIndicator obs C z - (1 - α) | m] z :=
      condExp_stronglyMeasurable_mul_of_bound hm hF_m hg_int B hF_bound
    have h_sub :
        P[fun z ↦ covIndicator obs C z - (1 - α) | m] =ᵐ[P]
          P[covIndicator obs C | m] - P[fun _ : Z ↦ 1 - α | m] :=
      condExp_sub h_ind_int h_const_int m
    have h_zero : P[fun z ↦ f (obs z) * (covIndicator obs C z - (1 - α)) | m] =ᵐ[P] 0 := by
      filter_upwards [h_pull, h_sub, hcov] with z hz_pull hz_sub hz_cov
      rw [hz_pull, hz_sub, Pi.sub_apply, hz_cov, condExp_const hm (1 - α), sub_self, mul_zero,
        Pi.zero_apply]
    rw [← integral_condExp hm, integral_congr_ae h_zero, integral_zero']
  · intro hmulti
    suffices h_symm : (fun _ : Z ↦ 1 - α) =ᵐ[P] P[covIndicator obs C | m] from h_symm.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm h_ind_int
      (fun _ _ _ ↦ h_const_int.integrableOn) ?_ aestronglyMeasurable_const
    intro s hs _
    rcases hs with ⟨B, hB, rfl⟩
    let f : O → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hf_meas : Measurable f := measurable_const.indicator hB
    have hf_nonneg : ∀ o : O, 0 ≤ f o := Set.indicator_nonneg (fun _ _ ↦ zero_le_one)
    have hf_bdd : ∃ M : ℝ, ∀ o : O, f o ≤ M :=
      ⟨1, fun o ↦ by by_cases ho : o ∈ B <;> simp [f, ho]⟩
    have hzero := hmulti f hf_meas hf_nonneg hf_bdd
    have hind_eq :
        (fun z : Z ↦ f (obs z) * (covIndicator obs C z - (1 - α))) =
          (obs ⁻¹' B).indicator (fun z ↦ covIndicator obs C z - (1 - α)) := by
      ext z; by_cases hz : obs z ∈ B <;> simp [f, hz]
    rw [hind_eq, integral_indicator (hB.preimage hobs),
      integral_sub h_ind_int.integrableOn h_const_int.integrableOn, sub_eq_zero] at hzero
    exact hzero.symm

/-- Relaxed conditional coverage (`(F, ε)`-multi-accuracy): for every function `f ∈ F`,
`|E[f(obs(Z)) (1{Z ∈ C(obs(Z))} - (1 - α))]| ≤ ε`. -/
def IsRelaxedMultiAccurate {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) (F : Set (O → ℝ)) (ε : ℝ) : Prop :=
  ∀ f ∈ F, |∫ z, f (obs z) * (covIndicator obs C z - (1 - α)) ∂P| ≤ ε

theorem isRelaxedMultiAccurate_def {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) (F : Set (O → ℝ)) (ε : ℝ) :
    IsRelaxedMultiAccurate P obs C α F ε ↔
      ∀ f ∈ F, |∫ z, f (obs z) * (covIndicator obs C z - (1 - α)) ∂P| ≤ ε := by
  unfold IsRelaxedMultiAccurate; rfl

@[simp]
theorem isRelaxedMultiAccurate_empty {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) (ε : ℝ) :
    IsRelaxedMultiAccurate P obs C α ∅ ε := fun _ hf ↦ False.elim hf

@[simp]
theorem isRelaxedMultiAccurate_singleton_iff {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (C : O → Set Z) (α : ℝ) (f : O → ℝ) (ε : ℝ) :
    IsRelaxedMultiAccurate P obs C α {f} ε ↔
      |∫ z, f (obs z) * (covIndicator obs C z - (1 - α)) ∂P| ≤ ε := by
  simp [IsRelaxedMultiAccurate]

/-- Monotonicity of `IsRelaxedMultiAccurate` in both the function class `F` (contravariant) and the
tolerance `ε` (covariant). -/
theorem IsRelaxedMultiAccurate.mono {Z O : Type*} [MeasurableSpace Z]
    {P : Measure Z} {obs : Z → O} {C : O → Set Z} {α : ℝ} {F₁ F₂ : Set (O → ℝ)} {ε₁ ε₂ : ℝ}
    (h : IsRelaxedMultiAccurate P obs C α F₂ ε₁) (hF : F₁ ⊆ F₂) (hε : ε₁ ≤ ε₂) :
    IsRelaxedMultiAccurate P obs C α F₁ ε₂ :=
  fun f hf ↦ (h f (hF hf)).trans hε

/-- Exact multi-accuracy implies `IsRelaxedMultiAccurate` with any non-negative tolerance `ε ≥ 0`
on any class `F` of bounded, non-negative, measurable functions. -/
theorem IsMultiAccurate.isRelaxedMultiAccurate {Z O : Type*} [MeasurableSpace Z] [MeasurableSpace O]
    {P : Measure Z} {obs : Z → O} {C : O → Set Z} {α : ℝ}
    (h : IsMultiAccurate P obs C α) {F : Set (O → ℝ)}
    (hF : ∀ f ∈ F, Measurable f ∧ (∀ o, 0 ≤ f o) ∧ ∃ B : ℝ, ∀ o, f o ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsRelaxedMultiAccurate P obs C α F ε := by
  intro f hf
  rcases hF f hf with ⟨hfm, hfn, hfb⟩
  rw [h f hfm hfn hfb, abs_zero]
  exact hε

end Papers.arxiv_2605_17934
