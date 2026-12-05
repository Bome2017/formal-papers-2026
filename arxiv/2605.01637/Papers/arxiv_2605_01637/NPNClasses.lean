module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01637.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin

/-!
# NPN Equivalence Group, Hypercube Actions, and Ternary PTF Mask Transport

Formalizes the finite NPN (negation-permutation-negation) transformation group, hypercube actions,
invariant preservation for influence and the BBT invariant, ternary PTF mask transport, and exact
orbit-counting infrastructure from Sections 6.2 and 7 of Gorgi Pavlov, *The Banach-Butterfly
Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions*
(`arXiv:2605.01637v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_01637.NPNTransform`, `Papers.arxiv_2605_01637.card_npnTransform`,
  `Papers.arxiv_2605_01637.npnInput`, `Papers.arxiv_2605_01637.npnActBool`,
  `Papers.arxiv_2605_01637.npnActFun`, `Papers.arxiv_2605_01637.NPNEquiv`.
- `Papers.arxiv_2605_01637.isBoolValued_npnActFun`,
  `Papers.arxiv_2605_01637.coordInf_npnActFun`,
  `Papers.arxiv_2605_01637.totalInf_npnActFun`,
  `Papers.arxiv_2605_01637.bbtInvariant_npnActFun`.
- `Papers.arxiv_2605_01637.npnActMask`, `Papers.arxiv_2605_01637.isTernaryWeight_npnActMask`,
  `Papers.arxiv_2605_01637.card_maskSupport_npnActMask`,
  `Papers.arxiv_2605_01637.isTernaryPTF_npnActMask`,
  `Papers.arxiv_2605_01637.hasTernaryPTF_of_npnEquiv`.
- `Papers.arxiv_2605_01637.cubeCodeEquiv`, `Papers.arxiv_2605_01637.truthTableEquiv`,
  `Papers.arxiv_2605_01637.decodeTruthTable`,
  `Papers.arxiv_2605_01637.rep3`, `Papers.arxiv_2605_01637.exists_mem_orbit_rep3`,
  `Papers.arxiv_2605_01637.card_npnClasses_fin3`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Section 6.2 (L540–544) & Section 7 (L678–680): `NPNTransform`, `NPNEquiv`,
    `isBoolValued_npnActFun`, `coordInf_npnActFun`, `totalInf_npnActFun`,
    `bbtInvariant_npnActFun`, `npnActMask`, `card_maskSupport_npnActMask`,
    `hasTernaryPTF_of_npnEquiv`, `card_npnClasses_fin3`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_01637

open scoped BigOperators
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

/-! ### Section 6.2 & Section 7: The NPN Transformation Group and Hypercube Actions -/

/-- An NPN (negation-permutation-negation) transformation on $n$-variable Boolean functions,
consisting of an input coordinate permutation `perm`, an input bit-flip mask `flip`, and an
output negation flag `neg`. -/
@[ext]
structure NPNTransform (n : ℕ) where
  /-- Permutation of the $n$ input coordinates. -/
  perm : Equiv.Perm (Fin n)
  /-- Coordinatewise input negation mask (`true` flips the bit). -/
  flip : Fin n → Bool
  /-- Output negation flag (`true` negates the function output). -/
  neg : Bool
  deriving DecidableEq

/-- Decomposition of `NPNTransform n` as a product of `Bool`, `Fin n → Bool`, and
`Equiv.Perm (Fin n)`. -/
def npnTransformEquivProd (n : ℕ) :
    NPNTransform n ≃ Bool × (Fin n → Bool) × Equiv.Perm (Fin n) where
  toFun g := (g.neg, g.flip, g.perm)
  invFun p := ⟨p.2.2, p.2.1, p.1⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Finite enumeration instance for `NPNTransform n`. -/
instance instFintypeNPNTransform (n : ℕ) : Fintype (NPNTransform n) :=
  Fintype.ofEquiv (Bool × (Fin n → Bool) × Equiv.Perm (Fin n)) (npnTransformEquivProd n).symm

/-- The NPN transformation group on $n$ variables has cardinality $2 \cdot 2^n \cdot n!$. -/
theorem card_npnTransform (n : ℕ) :
    Fintype.card (NPNTransform n) = 2 * 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (npnTransformEquivProd n), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, card_boolCube, Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- At $n = 3$, there are $2 \cdot 2^3 \cdot 3! = 96$ NPN transformations. -/
theorem card_npnTransform_three : Fintype.card (NPNTransform 3) = 96 := by
  rw [card_npnTransform]; rfl

/-- At $n = 4$, there are $2 \cdot 2^4 \cdot 4! = 768$ NPN transformations. -/
theorem card_npnTransform_four : Fintype.card (NPNTransform 4) = 768 := by
  rw [card_npnTransform]; rfl

/-- Group structure on `NPNTransform n` given by the semidirect product of coordinate permutations
and bit-flips together with output negation. -/
instance instGroupNPNTransform (n : ℕ) : Group (NPNTransform n) where
  one := ⟨1, fun _ ↦ false, false⟩
  mul g₁ g₂ :=
    ⟨g₁.perm * g₂.perm, fun i ↦ Bool.xor (g₁.flip (g₂.perm i)) (g₂.flip i),
      Bool.xor g₁.neg g₂.neg⟩
  inv g := ⟨g.perm⁻¹, fun i ↦ g.flip (g.perm.symm i), g.neg⟩
  mul_assoc g₁ g₂ g₃ := by
    apply NPNTransform.ext
    · exact mul_assoc g₁.perm g₂.perm g₃.perm
    · ext i; exact Bool.xor_assoc _ _ _
    · exact Bool.xor_assoc _ _ _
  one_mul g := by
    apply NPNTransform.ext
    · exact one_mul g.perm
    · ext i; exact Bool.false_xor _
    · exact Bool.false_xor _
  mul_one g := by
    apply NPNTransform.ext
    · exact mul_one g.perm
    · ext i; exact Bool.xor_false _
    · exact Bool.xor_false _
  inv_mul_cancel g := by
    apply NPNTransform.ext
    · exact inv_mul_cancel g.perm
    · ext i
      change Bool.xor (g.flip (g.perm.symm (g.perm i))) (g.flip i) = false
      simp
    · exact Bool.xor_self g.neg

@[simp] lemma npnTransform_one_perm (n : ℕ) : (1 : NPNTransform n).perm = 1 := by rfl
@[simp] lemma npnTransform_one_flip (n : ℕ) (i : Fin n) :
    (1 : NPNTransform n).flip i = false := by rfl
@[simp] lemma npnTransform_one_neg (n : ℕ) : (1 : NPNTransform n).neg = false := by rfl

@[simp] lemma npnTransform_mul_perm {n : ℕ} (g₁ g₂ : NPNTransform n) :
    (g₁ * g₂).perm = g₁.perm * g₂.perm := by rfl
@[simp] lemma npnTransform_mul_flip {n : ℕ} (g₁ g₂ : NPNTransform n) (i : Fin n) :
    (g₁ * g₂).flip i = Bool.xor (g₁.flip (g₂.perm i)) (g₂.flip i) := by rfl
@[simp] lemma npnTransform_mul_neg {n : ℕ} (g₁ g₂ : NPNTransform n) :
    (g₁ * g₂).neg = Bool.xor g₁.neg g₂.neg := by rfl

@[simp] lemma npnTransform_inv_perm {n : ℕ} (g : NPNTransform n) :
    (g⁻¹).perm = g.perm⁻¹ := by rfl
@[simp] lemma npnTransform_inv_flip {n : ℕ} (g : NPNTransform n) (i : Fin n) :
    (g⁻¹).flip i = g.flip (g.perm.symm i) := by rfl
@[simp] lemma npnTransform_inv_neg {n : ℕ} (g : NPNTransform n) :
    (g⁻¹).neg = g.neg := by rfl

/-- Action of an input permutation `σ` and bit-flip mask `flip` on hypercube inputs
$x \mapsto (x_{\sigma(i)} \oplus \mathrm{flip}_i)_i$. -/
def npnInput {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ Bool.xor (x (σ i)) (flip i)

lemma npnInput_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (x : Fin n → Bool) :
    npnInput σ flip x = fun i ↦ Bool.xor (x (σ i)) (flip i) := by rfl

@[simp, grind =] lemma npnInput_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (x : Fin n → Bool) (i : Fin n) :
    npnInput σ flip x i = Bool.xor (x (σ i)) (flip i) := by rfl

@[simp] lemma npnInput_one {n : ℕ} (x : Fin n → Bool) :
    npnInput (1 : Equiv.Perm (Fin n)) (fun _ ↦ false) x = x := by
  ext i; simp

lemma npnInput_comp {n : ℕ} (g₁ g₂ : NPNTransform n) (x : Fin n → Bool) :
    npnInput g₂.perm g₂.flip (npnInput g₁.perm g₁.flip x) =
      npnInput (g₁ * g₂).perm (g₁ * g₂).flip x := by
  ext i; simp

/-- Hypercube permutation induced by input permutation `σ` and bit-flip mask `flip`. -/
def npnInputEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Equiv.Perm (Fin n → Bool) where
  toFun := npnInput σ flip
  invFun := npnInput σ.symm (fun i ↦ flip (σ.symm i))
  left_inv x := by
    have h := npnInput_comp ⟨σ, flip, false⟩ ⟨σ⁻¹, fun i ↦ flip (σ.symm i), false⟩ x
    have hmul :
        (⟨σ, flip, false⟩ : NPNTransform n) * ⟨σ⁻¹, fun i ↦ flip (σ.symm i), false⟩ = 1 :=
      mul_inv_cancel (⟨σ, flip, false⟩ : NPNTransform n)
    rw [hmul, npnTransform_one_perm,
      show (1 : NPNTransform n).flip = fun _ ↦ false from funext (npnTransform_one_flip n),
      npnInput_one] at h
    exact h
  right_inv x := by
    have h := npnInput_comp ⟨σ⁻¹, fun i ↦ flip (σ.symm i), false⟩ ⟨σ, flip, false⟩ x
    have hmul :
        (⟨σ⁻¹, fun i ↦ flip (σ.symm i), false⟩ : NPNTransform n) * ⟨σ, flip, false⟩ = 1 :=
      inv_mul_cancel (⟨σ, flip, false⟩ : NPNTransform n)
    rw [hmul, npnTransform_one_perm,
      show (1 : NPNTransform n).flip = fun _ ↦ false from funext (npnTransform_one_flip n),
      npnInput_one] at h
    exact h

@[simp] lemma npnInputEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (x : Fin n → Bool) :
    npnInputEquiv σ flip x = npnInput σ flip x := by rfl

@[simp] lemma npnInputEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (x : Fin n → Bool) :
    (npnInputEquiv σ flip).symm x = npnInput σ.symm (fun i ↦ flip (σ.symm i)) x := by rfl

/-- Equivariance of `npnInput` with single-coordinate bit-flips `flipCoord`. -/
lemma npnInput_flipCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (i : Fin n) (x : Fin n → Bool) :
    npnInput σ flip (flipCoord (σ i) x) = flipCoord i (npnInput σ flip x) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp only [npnInput_apply, flipCoord_same]
    cases x (σ k) <;> cases flip k <;> rfl
  · have hσ : σ k ≠ σ i := σ.injective.ne hki
    simp [npnInput_apply, flipCoord_of_ne _ hki, flipCoord_of_ne _ hσ]

/-- Left action of `NPNTransform n` on Boolean truth tables
$b : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def npnActBool {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Bool :=
  Bool.xor g.neg (b (npnInput g.perm g.flip x))

lemma npnActBool_def {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool) :
    npnActBool g b = fun x ↦ Bool.xor g.neg (b (npnInput g.perm g.flip x)) := by rfl

@[simp, grind =] lemma npnActBool_apply {n : ℕ} (g : NPNTransform n)
    (b : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    npnActBool g b x = Bool.xor g.neg (b (npnInput g.perm g.flip x)) := by rfl

/-- Left `MulAction` of `NPNTransform n` on Boolean truth tables
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
instance instMulActionNPNBool (n : ℕ) :
    MulAction (NPNTransform n) ((Fin n → Bool) → Bool) where
  smul := npnActBool
  one_smul b := by
    ext x
    change npnActBool (1 : NPNTransform n) b x = b x
    rw [npnActBool_apply, npnTransform_one_neg, npnTransform_one_perm,
      show (1 : NPNTransform n).flip = fun _ ↦ false from funext (npnTransform_one_flip n),
      npnInput_one, Bool.false_xor]
  mul_smul g₁ g₂ b := by
    ext x
    change npnActBool (g₁ * g₂) b x = npnActBool g₁ (npnActBool g₂ b) x
    rw [npnActBool_apply, npnTransform_mul_neg, npnActBool_apply, npnActBool_apply,
      npnInput_comp, Bool.xor_assoc]

@[simp] lemma npnActBool_smul_apply {n : ℕ} (g : NPNTransform n)
    (b : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (g • b) x = Bool.xor g.neg (b (npnInput g.perm g.flip x)) := by rfl

/-- Decidability of the NPN orbit equivalence relation on Boolean truth tables. -/
instance instDecidableRelOrbitRelNPN (n : ℕ) :
    DecidableRel (MulAction.orbitRel (NPNTransform n) ((Fin n → Bool) → Bool)).r :=
  fun a b ↦
    decidable_of_iff (∃ g : NPNTransform n, g • b = a) MulAction.mem_orbit_iff.symm

noncomputable section

/-! ### Real Hypercube NPN Action, BBT Invariance, and Ternary PTF Mask Transport -/

/-- Left action of `NPNTransform n` on real-valued hypercube functions
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, sending $f$ to
$x \mapsto (-1)^{\mathrm{neg}} f(\mathrm{npnInput}\,\sigma\,\mathrm{flip}\,x)$. -/
def npnActFun {n : ℕ} (g : NPNTransform n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (if g.neg then -1 else 1) * f (npnInput g.perm g.flip x)

lemma npnActFun_def {n : ℕ} (g : NPNTransform n) (f : (Fin n → Bool) → ℝ) :
    npnActFun g f = fun x ↦ (if g.neg then -1 else 1) * f (npnInput g.perm g.flip x) := by rfl

@[simp, grind =] lemma npnActFun_apply {n : ℕ} (g : NPNTransform n)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    npnActFun g f x = (if g.neg then -1 else 1) * f (npnInput g.perm g.flip x) := by rfl

private lemma negSign_xor (a b : Bool) :
    (if Bool.xor a b then (-1 : ℝ) else 1) =
      (if a then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) := by
  cases a <;> cases b <;> norm_num

private lemma negSign_sq (a : Bool) : (if a then (-1 : ℝ) else 1) ^ 2 = 1 := by
  cases a <;> norm_num

/-- Left `MulAction` of `NPNTransform n` on real hypercube functions
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$. -/
instance instMulActionNPNFun (n : ℕ) :
    MulAction (NPNTransform n) ((Fin n → Bool) → ℝ) where
  smul := npnActFun
  one_smul f := by
    ext x
    change npnActFun (1 : NPNTransform n) f x = f x
    rw [npnActFun_apply, npnTransform_one_neg, npnTransform_one_perm,
      show (1 : NPNTransform n).flip = fun _ ↦ false from funext (npnTransform_one_flip n),
      npnInput_one]
    simp
  mul_smul g₁ g₂ f := by
    ext x
    change npnActFun (g₁ * g₂) f x = npnActFun g₁ (npnActFun g₂ f) x
    rw [npnActFun_apply, npnTransform_mul_neg, npnActFun_apply, npnActFun_apply,
      npnInput_comp, negSign_xor, mul_assoc]

@[simp] lemma npnActFun_one {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    npnActFun (1 : NPNTransform n) f = f :=
  one_smul (NPNTransform n) f

lemma npnActFun_mul {n : ℕ} (g₁ g₂ : NPNTransform n) (f : (Fin n → Bool) → ℝ) :
    npnActFun (g₁ * g₂) f = npnActFun g₁ (npnActFun g₂ f) :=
  mul_smul g₁ g₂ f

/-- Compatibility between the Boolean truth-table action `•` and `npnActFun` under `boolSign`. -/
lemma boolSign_npnActBool {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool) :
    (fun x ↦ boolSign ((g • b) x)) = npnActFun g (fun x ↦ boolSign (b x)) := by
  ext x
  simp only [npnActBool_smul_apply, npnActFun_apply]
  cases g.neg <;> cases b (npnInput g.perm g.flip x) <;> simp

/-- NPN equivalence relation on real-valued hypercube functions: $f_1$ and $f_2$ lie in the same
`NPNTransform n`-orbit. -/
def NPNEquiv {n : ℕ} (f₁ f₂ : (Fin n → Bool) → ℝ) : Prop :=
  ∃ g : NPNTransform n, npnActFun g f₁ = f₂

lemma npnEquiv_def {n : ℕ} (f₁ f₂ : (Fin n → Bool) → ℝ) :
    NPNEquiv f₁ f₂ = ∃ g : NPNTransform n, npnActFun g f₁ = f₂ := by rfl

@[simp, grind =] lemma npnEquiv_iff {n : ℕ} {f₁ f₂ : (Fin n → Bool) → ℝ} :
    NPNEquiv f₁ f₂ ↔ ∃ g : NPNTransform n, npnActFun g f₁ = f₂ := by rfl

/-- Reflexivity of `NPNEquiv`. -/
theorem npnEquiv_refl {n : ℕ} (f : (Fin n → Bool) → ℝ) : NPNEquiv f f :=
  ⟨1, npnActFun_one f⟩

/-- Symmetry of `NPNEquiv`. -/
theorem NPNEquiv.symm {n : ℕ} {f₁ f₂ : (Fin n → Bool) → ℝ} (h : NPNEquiv f₁ f₂) :
    NPNEquiv f₂ f₁ := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [← npnActFun_mul, inv_mul_cancel, npnActFun_one]⟩

/-- Transitivity of `NPNEquiv`. -/
theorem NPNEquiv.trans {n : ℕ} {f₁ f₂ f₃ : (Fin n → Bool) → ℝ}
    (h₁₂ : NPNEquiv f₁ f₂) (h₂₃ : NPNEquiv f₂ f₃) : NPNEquiv f₁ f₃ := by
  obtain ⟨g₁, rfl⟩ := h₁₂
  obtain ⟨g₂, rfl⟩ := h₂₃
  exact ⟨g₂ * g₁, npnActFun_mul g₂ g₁ f₁⟩

/-- `NPNEquiv` is an equivalence relation on
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$. -/
theorem equivalence_npnEquiv (n : ℕ) :
    Equivalence (fun f₁ f₂ : (Fin n → Bool) → ℝ ↦ NPNEquiv f₁ f₂) :=
  ⟨npnEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- NPN transformations preserve $\{-1, +1\}$-valuedness. -/
theorem isBoolValued_npnActFun {n : ℕ} (g : NPNTransform n)
    (f : (Fin n → Bool) → ℝ) :
    IsBoolValued (npnActFun g f) ↔ IsBoolValued f := by
  simp only [isBoolValued_iff_sq_eq_one, npnActFun_apply]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h ((npnInputEquiv g.perm g.flip).symm x)
    have heq : npnInput g.perm g.flip ((npnInputEquiv g.perm g.flip).symm x) = x :=
      (npnInputEquiv g.perm g.flip).apply_symm_apply x
    rw [heq, mul_pow, negSign_sq, one_mul] at hx
    exact hx
  · rw [mul_pow, negSign_sq, one_mul]
    exact h _

/-- Coordinate influence transforms equivariantly along the input coordinate permutation:
$\mathrm{Inf}_{\sigma(\ell)}(g \cdot f) = \mathrm{Inf}_\ell(f)$. -/
theorem coordInf_perm_npnActFun {n : ℕ} (g : NPNTransform n)
    (f : (Fin n → Bool) → ℝ) (ℓ : Fin n) :
    coordInf (g.perm ℓ) (npnActFun g f) = coordInf ℓ f := by
  rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq,
    coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  congr 1
  have hpoint : (fun x : Fin n → Bool ↦
      (npnActFun g f x - npnActFun g f (flipCoord (g.perm ℓ) x)) ^ 2) =
      fun x ↦ (f (npnInputEquiv g.perm g.flip x) -
        f (flipCoord ℓ (npnInputEquiv g.perm g.flip x))) ^ 2 := by
    ext x
    simp only [npnActFun_apply, npnInputEquiv_apply, npnInput_flipCoord]
    have hmul : (if g.neg then (-1 : ℝ) else 1) * f (npnInput g.perm g.flip x) -
        (if g.neg then (-1 : ℝ) else 1) * f (flipCoord ℓ (npnInput g.perm g.flip x)) =
        (if g.neg then (-1 : ℝ) else 1) *
          (f (npnInput g.perm g.flip x) - f (flipCoord ℓ (npnInput g.perm g.flip x))) := by ring
    rw [hmul, mul_pow, negSign_sq, one_mul]
  rw [hpoint]
  exact cubeExpect_comp_equiv (npnInputEquiv g.perm g.flip)
    (fun y ↦ (f y - f (flipCoord ℓ y)) ^ 2)

/-- Coordinate influence at coordinate $\ell$ after applying `g` equals the coordinate influence of
$f$ at $g.\mathrm{perm}^{-1}(\ell)$. -/
@[simp] theorem coordInf_npnActFun {n : ℕ} (g : NPNTransform n)
    (f : (Fin n → Bool) → ℝ) (ℓ : Fin n) :
    coordInf ℓ (npnActFun g f) = coordInf (g.perm.symm ℓ) f := by
  simpa using coordInf_perm_npnActFun g f (g.perm.symm ℓ)

/-- Total influence $I(f) = \sum_\ell \mathrm{Inf}_\ell(f)$ is invariant under NPN
transformations. -/
@[simp] theorem totalInf_npnActFun {n : ℕ} (g : NPNTransform n) (f : (Fin n → Bool) → ℝ) :
    totalInf (npnActFun g f) = totalInf f := by
  rw [totalInf_def, totalInf_def]
  simp_rw [coordInf_npnActFun]
  exact Equiv.sum_comp g.perm.symm (fun ℓ ↦ coordInf ℓ f)

/-- The Banach–Butterfly contraction invariant $\mu(f)$ is invariant under NPN transformations. -/
@[simp] theorem bbtInvariant_npnActFun {n : ℕ} (g : NPNTransform n) (f : (Fin n → Bool) → ℝ) :
    bbtInvariant (npnActFun g f) = bbtInvariant f := by
  rw [bbtInvariant_def, bbtInvariant_def]
  simp_rw [coordInf_npnActFun]
  exact Equiv.prod_comp g.perm.symm
    (fun ℓ ↦ (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f))))

/-- Dual action of an NPN transformation `g` on Walsh weight masks
$w : \mathrm{Finset}\,(\mathrm{Fin}\,n) \to \mathbb{Z}$, permuting subsets along `g.perm` and
multiplying by $(-1)^{\mathrm{neg}} \chi_{\sigma^{-1}(S)}(\mathrm{flip})$. -/
def npnActMask {n : ℕ} (g : NPNTransform n) (w : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) : ℤ :=
  (if g.neg then -1 else 1) *
    walshCharInt (S.map g.perm.symm.toEmbedding) g.flip *
    w (S.map g.perm.symm.toEmbedding)

lemma npnActMask_def {n : ℕ} (g : NPNTransform n) (w : Finset (Fin n) → ℤ) :
    npnActMask g w = fun S ↦
      (if g.neg then -1 else 1) *
        walshCharInt (S.map g.perm.symm.toEmbedding) g.flip *
        w (S.map g.perm.symm.toEmbedding) := by rfl

@[simp, grind =] lemma npnActMask_apply {n : ℕ} (g : NPNTransform n)
    (w : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :
    npnActMask g w S =
      (if g.neg then -1 else 1) *
        walshCharInt (S.map g.perm.symm.toEmbedding) g.flip *
        w (S.map g.perm.symm.toEmbedding) := by rfl

private lemma walshCharInt_eq_one_or_neg_one {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    walshCharInt S x = 1 ∨ walshCharInt S x = -1 := by
  rcases walshChar_eq_one_or_neg_one S x with h | h <;> rw [← cast_walshCharInt] at h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

private lemma walshCharInt_npnInput {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip x : Fin n → Bool)
    (T : Finset (Fin n)) :
    walshCharInt T (npnInput σ flip x) =
      walshCharInt T flip * walshCharInt (T.map σ.toEmbedding) x := by
  rw [walshCharInt_def, walshCharInt_def, walshCharInt_def, Finset.prod_map,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Equiv.toEmbedding_apply, npnInput_apply]
  cases x (σ i) <;> cases flip i <;> rfl

private def finsetPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n) ≃ Finset (Fin n) where
  toFun S := S.map σ.toEmbedding
  invFun S := S.map σ.symm.toEmbedding
  left_inv S := by ext i; simp
  right_inv S := by ext i; simp

/-- Exact equivariance of integer Walsh evaluation:
$(H_n (\mathrm{npnActMask}\,g\,w))_x = (-1)^{\mathrm{neg}} (H_n w)_{\mathrm{npnInput}\,g\,x}$. -/
theorem walshEval_npnActMask {n : ℕ} (g : NPNTransform n) (w : Finset (Fin n) → ℤ)
    (x : Fin n → Bool) :
    walshEval (npnActMask g w) x =
      (if g.neg then -1 else 1) * walshEval w (npnInput g.perm g.flip x) := by
  rw [walshEval_def, walshEval_def, Finset.mul_sum]
  let e : Finset (Fin n) ≃ Finset (Fin n) := finsetPermEquiv g.perm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hmap : (e T).map g.perm.symm.toEmbedding = T := e.left_inv T
  have he : e T = T.map g.perm.toEmbedding := rfl
  rw [npnActMask_apply, hmap, he, walshCharInt_npnInput]
  ring

/-- `npnActMask` preserves the ternary weight condition $w \in \{-1, 0, +1\}^{2^n}$. -/
theorem isTernaryWeight_npnActMask {n : ℕ} (g : NPNTransform n)
    (w : Finset (Fin n) → ℤ) :
    IsTernaryWeight (npnActMask g w) ↔ IsTernaryWeight w := by
  have hunit : ∀ S : Finset (Fin n),
      (if g.neg then (-1 : ℤ) else 1) * walshCharInt (S.map g.perm.symm.toEmbedding) g.flip = 1 ∨
      (if g.neg then (-1 : ℤ) else 1) * walshCharInt (S.map g.perm.symm.toEmbedding) g.flip = -1 :=
    fun S ↦ by
      rcases walshCharInt_eq_one_or_neg_one (S.map g.perm.symm.toEmbedding) g.flip with h | h <;>
        cases g.neg <;> simp [h]
  rw [isTernaryWeight_iff, isTernaryWeight_iff]
  refine ⟨fun hw T ↦ ?_, fun hw S ↦ ?_⟩
  · have hS := hw (T.map g.perm.toEmbedding)
    have hmap : (T.map g.perm.toEmbedding).map g.perm.symm.toEmbedding = T := by ext i; simp
    rw [npnActMask_apply] at hS
    rcases hunit (T.map g.perm.toEmbedding) with hu | hu <;> rw [hu, hmap] at hS <;> omega
  · rw [npnActMask_apply]
    rcases hunit S with hu | hu <;>
      rcases hw (S.map g.perm.symm.toEmbedding) with hm | hz | hp <;>
      rw [hu] <;> omega

/-- `npnActMask` preserves mask support cardinality $|\mathrm{supp}(w)|$. -/
@[simp] theorem card_maskSupport_npnActMask {n : ℕ} (g : NPNTransform n)
    (w : Finset (Fin n) → ℤ) :
    (maskSupport (npnActMask g w)).card = (maskSupport w).card := by
  let e : Finset (Fin n) ≃ Finset (Fin n) := finsetPermEquiv g.perm
  have hmem : ∀ T : Finset (Fin n), e T ∈ maskSupport (npnActMask g w) ↔ T ∈ maskSupport w := by
    intro T
    have hmap : (e T).map g.perm.symm.toEmbedding = T := e.left_inv T
    simp only [mem_maskSupport_iff, npnActMask_apply, hmap]
    rcases walshCharInt_eq_one_or_neg_one T g.flip with hc | hc <;> cases g.neg <;> simp [hc]
  have himg : maskSupport (npnActMask g w) = (maskSupport w).map e.toEmbedding := by
    ext S
    refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · refine Finset.mem_map.mpr ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      exact (hmem (e.symm S)).mp (by simpa using hS)
    · rcases Finset.mem_map.mp hS with ⟨T, hT, rfl⟩
      exact (hmem T).mpr hT
  rw [himg, Finset.card_map]

private lemma realSign_negSign_mul (neg : Bool) (t : ℝ) :
    realSign ((if neg then (-1 : ℝ) else 1) * t) =
      (if neg then (-1 : ℝ) else 1) * realSign t := by
  cases neg
  · simp
  · simp only [↓reduceIte, neg_one_mul, realSign_apply]
    split_ifs <;> linarith

/-- Transport of ternary PTF certificates along `NPNTransform n`: if $w$ represents $f$, then
`npnActMask g w` represents `npnActFun g f`. -/
theorem isTernaryPTF_npnActMask {n : ℕ} (g : NPNTransform n) {f : (Fin n → Bool) → ℝ}
    {w : Finset (Fin n) → ℤ} (hw : IsTernaryPTF f w) :
    IsTernaryPTF (npnActFun g f) (npnActMask g w) := by
  rw [isTernaryPTF_iff] at hw ⊢
  refine ⟨(isTernaryWeight_npnActMask g w).mpr hw.1, fun x ↦ ?_⟩
  rw [← cast_walshEval, walshEval_npnActMask, Int.cast_mul]
  have hneg : (((if g.neg then (-1 : ℤ) else 1) : ℤ) : ℝ) = if g.neg then (-1 : ℝ) else 1 := by
    cases g.neg <;> norm_num
  rw [hneg, cast_walshEval, realSign_negSign_mul, hw.2 (npnInput g.perm g.flip x), npnActFun_apply]

/-- NPN-equivalent functions share ternary PTF representability. -/
theorem hasTernaryPTF_of_npnEquiv {n : ℕ} {f₁ f₂ : (Fin n → Bool) → ℝ}
    (heq : NPNEquiv f₁ f₂) (h₁ : HasTernaryPTF f₁) : HasTernaryPTF f₂ := by
  rw [hasTernaryPTF_iff] at h₁ ⊢
  obtain ⟨g, rfl⟩ := heq
  obtain ⟨w, hw⟩ := h₁
  exact ⟨npnActMask g w, isTernaryPTF_npnActMask g hw⟩

end

/-! ### Bitwise Hypercube Encodings and Computable NPN Orbit Infrastructure -/

/-- Recursive little-endian bit encoding
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Fin}\,(2^n)$. -/
@[expose] def bitEncode : {n : ℕ} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, x =>
    ⟨(if x 0 then 1 else 0) + 2 * (bitEncode (fun i : Fin n ↦ x i.succ)).val, by
      have h := (bitEncode (fun i : Fin n ↦ x i.succ)).isLt
      rw [Nat.pow_succ]
      cases x 0 <;> simp <;> omega⟩

lemma bitEncode_testBit :
    ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n), (bitEncode x).val.testBit i.val = x i
  | 0, _, i => i.elim0
  | n + 1, x, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [bitEncode, Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [bitEncode, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * (bitEncode (fun k : Fin n ↦ x k.succ)).val) / 2 =
          (bitEncode (fun k : Fin n ↦ x k.succ)).val := by
        cases hx : x 0
        · simp
        · simp; omega
      rw [hdiv]
      exact bitEncode_testBit (fun k : Fin n ↦ x k.succ) j

/-- Computable binary-bit equivalence $(\mathrm{Fin}\,n \to \mathrm{Bool}) \simeq
\mathrm{Fin}\,(2^n)$ mapping $k$ to $i \mapsto \mathrm{testBit}\,k\,i$. -/
def cubeCodeEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := bitEncode
  invFun k i := k.val.testBit i.val
  left_inv x := funext fun i ↦ bitEncode_testBit x i
  right_inv k := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · exact bitEncode_testBit (fun i : Fin n ↦ k.val.testBit i.val) ⟨j, hj⟩
    · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitEncode _).isLt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le k.isLt hpow)]

@[simp] lemma cubeCodeEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (cubeCodeEquiv n).symm k i = k.val.testBit i.val := by rfl

lemma cubeCodeEquiv_testBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (cubeCodeEquiv n x).val.testBit i.val = x i :=
  bitEncode_testBit x i

private lemma cubeCodeEquiv_flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (cubeCodeEquiv n (flipCoord i x)).val = (cubeCodeEquiv n x).val ^^^ (1 <<< i.val) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hj : j < n
  · rw [cubeCodeEquiv_testBit (flipCoord i x) ⟨j, hj⟩, cubeCodeEquiv_testBit x ⟨j, hj⟩,
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hij : j = i.val
    · have hfin : (⟨j, hj⟩ : Fin n) = i := Fin.ext hij
      subst hfin
      simp [flipCoord_same]
    · have hfin : (⟨j, hj⟩ : Fin n) ≠ i := fun h ↦ hij (congrArg Fin.val h)
      have hdec : (decide (i.val = j)) = false := decide_eq_false (Ne.symm hij)
      simp [flipCoord_of_ne x hfin, hdec]
  · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hshift : 1 <<< i.val < 2 ^ j := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) i.isLt) hpow
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (cubeCodeEquiv n _).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cubeCodeEquiv n x).isLt hpow),
      Nat.testBit_lt_two_pow hshift]
    rfl

/-- Computable binary truth-table equivalence
$((\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}) \simeq \mathrm{Fin}\,(2^{2^n})$. -/
def truthTableEquiv (n : ℕ) : ((Fin n → Bool) → Bool) ≃ Fin (2 ^ (2 ^ n)) :=
  ((cubeCodeEquiv n).arrowCongr (Equiv.refl Bool)).trans (cubeCodeEquiv (2 ^ n))

/-- Decodes a natural number `r` as an $n$-variable Boolean truth table via binary bit lookup. -/
def decodeTruthTable (n : ℕ) (r : ℕ) (x : Fin n → Bool) : Bool :=
  r.testBit (cubeCodeEquiv n x).val

@[simp] lemma decodeTruthTable_apply (n : ℕ) (r : ℕ) (x : Fin n → Bool) :
    decodeTruthTable n r x = r.testBit (cubeCodeEquiv n x).val := by rfl

lemma truthTableEquiv_symm_eq_decodeTruthTable (n : ℕ) (k : Fin (2 ^ (2 ^ n))) :
    (truthTableEquiv n).symm k = decodeTruthTable n k.val := by
  ext x
  simp [truthTableEquiv, Equiv.arrowCongr]

lemma card_boolTruthTables (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
  rw [Fintype.card_congr (truthTableEquiv n), Fintype.card_fin]

/-- Fast recursive sum over `Fin m → ℕ`. -/
@[expose] def finSum : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => finSum m (fun i ↦ f i.castSucc) + f (Fin.last m)

lemma finSum_zero (f : Fin 0 → ℕ) : finSum 0 f = 0 := by rfl

lemma finSum_succ (m : ℕ) (f : Fin (m + 1) → ℕ) :
    finSum (m + 1) f = finSum m (fun i ↦ f i.castSucc) + f (Fin.last m) := by rfl

lemma sum_fin_eq_finSum : ∀ (m : ℕ) (f : Fin m → ℕ), (∑ i : Fin m, f i) = finSum m f
  | 0, _ => by simp [finSum]
  | m + 1, f => by rw [Fin.sum_univ_castSucc, sum_fin_eq_finSum m, finSum]

/-- Fast recursive sum over `Fin m → ℤ`. -/
@[expose] def finSumInt : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | m + 1, f => finSumInt m (fun i ↦ f i.castSucc) + f (Fin.last m)

lemma sum_fin_eq_finSumInt :
    ∀ (m : ℕ) (f : Fin m → ℤ), (∑ i : Fin m, f i) = finSumInt m f
  | 0, _ => by simp [finSumInt]
  | m + 1, f => by rw [Fin.sum_univ_castSucc, sum_fin_eq_finSumInt m, finSumInt]

/-- Fast recursive `Bool` conjunction over `Fin m → Bool`. -/
@[expose] def finAll : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, p => p 0 && finAll m (fun i ↦ p i.succ)

lemma finAll_zero (p : Fin 0 → Bool) : finAll 0 p = true := by rfl

lemma finAll_succ (m : ℕ) (p : Fin (m + 1) → Bool) :
    finAll (m + 1) p = (p 0 && finAll m (fun i ↦ p i.succ)) := by rfl

lemma finAll_eq_true_iff :
    ∀ (m : ℕ) (p : Fin m → Bool), finAll m p = true ↔ ∀ i : Fin m, p i = true
  | 0, _ => by simp [finAll]
  | m + 1, p => by
    simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff m]
    exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

/-! #### Algebraic NPN-Invariant Signature Separating Distinct Orbits -/

private def eqBit {n : ℕ} (b : (Fin n → Bool) → Bool) (x y : Fin n → Bool) : ℕ :=
  if b x == b y then 1 else 0

private def vertexScore {n : ℕ} (b : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n,
    (eqBit b x (flipCoord i x) + 2) *
      ∑ j : Fin n,
        (eqBit b x (flipCoord i x) + 2 * eqBit b x (flipCoord j x) +
          4 * eqBit b x (flipCoord i (flipCoord j x)) + 1) ^ 2

/-- Algebraic NPN-invariant integer signature separating distinct NPN orbits at $n \le 4$. -/
def npnSignature {n : ℕ} (b : (Fin n → Bool) → Bool) : ℕ :=
  ∑ x : Fin n → Bool, vertexScore b x * vertexScore b x * (vertexScore b x + 3)

private lemma eqBit_smul {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) :
    eqBit (g • b) x y = eqBit b (npnInput g.perm g.flip x) (npnInput g.perm g.flip y) := by
  simp only [eqBit, npnActBool_smul_apply]
  cases hneg : g.neg <;> cases hx : b (npnInput g.perm g.flip x) <;>
    cases hy : b (npnInput g.perm g.flip y) <;> rfl

private lemma vertexScore_smul {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    vertexScore (g • b) x = vertexScore b (npnInput g.perm g.flip x) := by
  unfold vertexScore
  rw [← Equiv.sum_comp g.perm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eqBit_smul, npnInput_flipCoord]
  congr 1
  rw [← Equiv.sum_comp g.perm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eqBit_smul, eqBit_smul, npnInput_flipCoord, npnInput_flipCoord, npnInput_flipCoord]

lemma npnSignature_smul {n : ℕ} (g : NPNTransform n) (b : (Fin n → Bool) → Bool) :
    npnSignature (g • b) = npnSignature b := by
  unfold npnSignature
  simp_rw [vertexScore_smul]
  exact Equiv.sum_comp (npnInputEquiv g.perm g.flip)
    (fun y ↦ vertexScore b y * vertexScore b y * (vertexScore b y + 3))

/-- Bit-level vertex neighborhood score used by `fastNpnSig`. -/
@[expose] def fastVertexScore (n r x : ℕ) : ℕ :=
  finSum n fun i ↦
    let ai := if r.testBit x == r.testBit (x ^^^ (1 <<< i.val)) then 1 else 0
    (ai + 2) *
      finSum n fun j ↦
        let aj := if r.testBit x == r.testBit (x ^^^ (1 <<< j.val)) then 1 else 0
        let cij :=
          if r.testBit x == r.testBit ((x ^^^ (1 <<< j.val)) ^^^ (1 <<< i.val)) then 1 else 0
        (ai + 2 * aj + 4 * cij + 1) ^ 2

/-- Bit-level computable evaluator for `npnSignature (decodeTruthTable n r)`. -/
@[expose] def fastNpnSig (n r : ℕ) : ℕ :=
  finSum (2 ^ n) fun x ↦
    let v := fastVertexScore n r x.val
    v * v * (v + 3)

lemma npnSignature_decodeTruthTable (n r : ℕ) :
    npnSignature (decodeTruthTable n r) = fastNpnSig n r := by
  unfold npnSignature fastNpnSig
  rw [← Equiv.sum_comp (cubeCodeEquiv n).symm, sum_fin_eq_finSum]
  congr 1
  ext x
  have hv : vertexScore (decodeTruthTable n r) ((cubeCodeEquiv n).symm x) =
      fastVertexScore n r x.val := by
    unfold vertexScore fastVertexScore
    rw [sum_fin_eq_finSum]
    congr 1
    ext i
    have hx : (cubeCodeEquiv n ((cubeCodeEquiv n).symm x)).val = x.val := by
      rw [(cubeCodeEquiv n).apply_symm_apply]
    have hai : eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
        (flipCoord i ((cubeCodeEquiv n).symm x)) =
        (if r.testBit x.val == r.testBit (x.val ^^^ (1 <<< i.val)) then 1 else 0) := by
      simp only [eqBit, decodeTruthTable_apply, cubeCodeEquiv_flipCoord, hx]
    rw [hai]
    congr 1
    rw [sum_fin_eq_finSum]
    congr 1
    ext j
    have haj : eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
        (flipCoord j ((cubeCodeEquiv n).symm x)) =
        (if r.testBit x.val == r.testBit (x.val ^^^ (1 <<< j.val)) then 1 else 0) := by
      simp only [eqBit, decodeTruthTable_apply, cubeCodeEquiv_flipCoord, hx]
    have hcij : eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
        (flipCoord i (flipCoord j ((cubeCodeEquiv n).symm x))) =
        (if r.testBit x.val == r.testBit ((x.val ^^^ (1 <<< j.val)) ^^^ (1 <<< i.val))
          then 1 else 0) := by
      simp only [eqBit, decodeTruthTable_apply, cubeCodeEquiv_flipCoord, hx]
    have hpow : (eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
          (flipCoord i ((cubeCodeEquiv n).symm x)) +
        2 * eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
          (flipCoord j ((cubeCodeEquiv n).symm x)) +
        4 * eqBit (decodeTruthTable n r) ((cubeCodeEquiv n).symm x)
          (flipCoord i (flipCoord j ((cubeCodeEquiv n).symm x))) + 1) ^ 2 =
      ((if r.testBit x.val == r.testBit (x.val ^^^ (1 <<< i.val)) then 1 else 0) +
        2 * (if r.testBit x.val == r.testBit (x.val ^^^ (1 <<< j.val)) then 1 else 0) +
        4 * (if r.testBit x.val == r.testBit ((x.val ^^^ (1 <<< j.val)) ^^^ (1 <<< i.val))
          then 1 else 0) + 1) ^ 2 := by
      rw [hai, haj, hcij]
    simpa [hai] using hpow
  rw [hv]

/-! #### Fast Computable Stabilizer Enumeration via `Equiv.Perm.decomposeFin` -/

/-- Recursive extension map sending `(p, e)` to a map `Fin (n + 1) → Fin (n + 1)`. -/
@[expose] def stepPermMap {n : ℕ} (p : Fin (n + 1)) (e : Fin n → Fin n) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.cases p (fun x ↦ if (e x).succ = p then 0 else (e x).succ)

private lemma coe_decomposeFin_symm {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    (⇑(Equiv.Perm.decomposeFin.symm (p, e)) : Fin (n + 1) → Fin (n + 1)) =
      stepPermMap p (⇑e) := by
  ext i
  refine Fin.cases ?_ (fun x ↦ ?_) i
  · simp [stepPermMap]
  · simp only [Equiv.Perm.decomposeFin_symm_apply_succ, stepPermMap, Fin.cases_succ]
    by_cases hxp : (e x).succ = p
    · simp only [hxp, ↓reduceIte, Equiv.swap_apply_right]
    · simp only [hxp, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (e x)) hxp]

/-- Computable sum over all functions representing permutations in `Equiv.Perm (Fin n)`. -/
def forPermSum : (n : ℕ) → ((Fin n → Fin n) → ℕ) → ℕ
  | 0, F => F Fin.elim0
  | n + 1, F => finSum (n + 1) fun p ↦ forPermSum n fun e ↦ F (stepPermMap p e)

lemma forPermSum_zero (F : (Fin 0 → Fin 0) → ℕ) :
    forPermSum 0 F = F Fin.elim0 := by rfl

lemma forPermSum_succ (n : ℕ) (F : (Fin (n + 1) → Fin (n + 1)) → ℕ) :
    forPermSum (n + 1) F = finSum (n + 1) fun p ↦ forPermSum n fun e ↦ F (stepPermMap p e) := by
  rfl

private lemma sum_perm_eq_forPermSum :
    ∀ (n : ℕ) (F : (Fin n → Fin n) → ℕ),
      (∑ σ : Equiv.Perm (Fin n), F (⇑σ)) = forPermSum n F
  | 0, F => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    have h0 : (⇑(default : Equiv.Perm (Fin 0)) : Fin 0 → Fin 0) = Fin.elim0 := by
      ext i; exact i.elim0
    rw [h0, forPermSum]
  | n + 1, F => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, sum_fin_eq_finSum,
      forPermSum]
    congr 1
    ext p
    simp_rw [coe_decomposeFin_symm]
    exact sum_perm_eq_forPermSum n (fun e ↦ F (stepPermMap p e))

/-- Computable stabilizer order counter for `decodeTruthTable n r` under `NPNTransform n`. -/
def fastStabCount (n r : ℕ) : ℕ :=
  let b0 := r.testBit 0
  forPermSum n fun σ ↦
    finSum (2 ^ n) fun fCode ↦
      let neg := Bool.xor (r.testBit fCode.val) b0
      if finAll (2 ^ n) (fun x ↦
          let px := (bitEncode (fun i : Fin n ↦ x.val.testBit (σ i).val)).val
          Bool.xor neg (r.testBit (px ^^^ fCode.val)) == r.testBit x.val)
        then 1 else 0

lemma fastStabCount_def (n r : ℕ) :
    fastStabCount n r =
      let b0 := r.testBit 0
      forPermSum n fun σ ↦
        finSum (2 ^ n) fun fCode ↦
          let neg := Bool.xor (r.testBit fCode.val) b0
          if finAll (2 ^ n) (fun x ↦
              let px := (bitEncode (fun i : Fin n ↦ x.val.testBit (σ i).val)).val
              Bool.xor neg (r.testBit (px ^^^ fCode.val)) == r.testBit x.val)
            then 1 else 0 := by rfl

private lemma npnInput_code_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (fCode x : Fin (2 ^ n)) :
    (cubeCodeEquiv n
        (npnInput σ ((cubeCodeEquiv n).symm fCode) ((cubeCodeEquiv n).symm x))).val =
      (bitEncode (fun i : Fin n ↦ x.val.testBit (σ i).val)).val ^^^ fCode.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hj : j < n
  · rw [cubeCodeEquiv_testBit _ ⟨j, hj⟩,
      bitEncode_testBit (fun i : Fin n ↦ x.val.testBit (σ i).val) ⟨j, hj⟩]
    have hf : fCode.val.testBit j = ((cubeCodeEquiv n).symm fCode) ⟨j, hj⟩ := rfl
    rw [hf]; rfl
  · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (cubeCodeEquiv n _).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitEncode _).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le fCode.isLt hpow)]
    rfl

lemma card_stabilizer_decodeTruthTable (n r : ℕ) :
    Fintype.card (MulAction.stabilizer (NPNTransform n) (decodeTruthTable n r)) =
      fastStabCount n r := by
  set b := decodeTruthTable n r
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun g : NPNTransform n ↦ g • b = b))
    (fun g ↦ by simp [MulAction.mem_stabilizer_iff]), Finset.card_filter]
  rw [← Equiv.sum_comp (npnTransformEquivProd n).symm]
  rw [show (∑ p : Bool × (Fin n → Bool) × Equiv.Perm (Fin n),
        if (npnTransformEquivProd n).symm p • b = b then 1 else 0) =
      ∑ neg : Bool, ∑ f : Fin n → Bool, ∑ σ : Equiv.Perm (Fin n),
        if (npnTransformEquivProd n).symm (neg, f, σ) • b = b then 1 else 0 from by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Fintype.sum_prod_type _]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext f
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold fastStabCount
  rw [← sum_perm_eq_forPermSum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Equiv.sum_comp (cubeCodeEquiv n).symm, sum_fin_eq_finSum]
  congr 1
  ext fCode
  set flip := (cubeCodeEquiv n).symm fCode
  let z0 : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  have hpz0 : (bitEncode (fun i : Fin n ↦ z0.val.testBit (σ i).val)).val = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · simpa [z0] using bitEncode_testBit (fun i : Fin n ↦ z0.val.testBit (σ i).val) ⟨j, hj⟩
    · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitEncode _).isLt hpow)]
  set neg₀ := Bool.xor (r.testBit fCode.val) (r.testBit 0)
  have hiff_eq : ∀ neg : Bool,
      ((⟨σ, flip, neg⟩ : NPNTransform n) • b = b) ↔
        (neg = neg₀ ∧
          finAll (2 ^ n) (fun x ↦
            let px := (bitEncode (fun i : Fin n ↦ x.val.testBit (σ i).val)).val
            Bool.xor neg₀ (r.testBit (px ^^^ fCode.val)) == r.testBit x.val) = true) := by
    intro neg
    rw [finAll_eq_true_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hneg, hall⟩ ↦ ?_⟩
    · have hneg : neg = neg₀ := by
        have h0 := congrFun h ((cubeCodeEquiv n).symm z0)
        simp only [npnActBool_smul_apply, b, decodeTruthTable_apply,
          (cubeCodeEquiv n).apply_symm_apply] at h0
        rw [npnInput_code_eq σ fCode z0, hpz0, Nat.zero_xor] at h0
        change Bool.xor neg (r.testBit fCode.val) = r.testBit 0 at h0
        cases hnegc : neg <;> cases hf : r.testBit fCode.val <;> cases h0c : r.testBit 0 <;>
          simp [neg₀, hnegc, hf, h0c] at h0 ⊢
      subst hneg
      refine ⟨rfl, fun x ↦ ?_⟩
      have hx := congrFun h ((cubeCodeEquiv n).symm x)
      simp only [npnActBool_smul_apply, b, decodeTruthTable_apply,
        (cubeCodeEquiv n).apply_symm_apply] at hx
      rw [npnInput_code_eq σ fCode x] at hx
      exact beq_iff_eq.mpr hx
    · subst hneg
      ext y
      have hy := beq_iff_eq.mp (hall (cubeCodeEquiv n y))
      simp only [npnActBool_smul_apply, b, decodeTruthTable_apply]
      have harg : (cubeCodeEquiv n (npnInput σ flip y)).val =
          (bitEncode (fun i : Fin n ↦ (cubeCodeEquiv n y).val.testBit (σ i).val)).val ^^^
            fCode.val := by
        simpa [flip, (cubeCodeEquiv n).symm_apply_apply] using
          npnInput_code_eq σ fCode (cubeCodeEquiv n y)
      rw [harg]
      exact hy
  have hsum_bool : (∑ neg : Bool,
      if (npnTransformEquivProd n).symm (neg, flip, σ) • b = b then 1 else 0) =
      if (⟨σ, flip, neg₀⟩ : NPNTransform n) • b = b then 1 else 0 := by
    rw [Fintype.sum_bool]
    cases h0 : neg₀
    · have ht : ¬((⟨σ, flip, true⟩ : NPNTransform n) • b = b) := by
        rw [hiff_eq true, h0]; simp
      have heq : (npnTransformEquivProd n).symm (true, flip, σ) = ⟨σ, flip, true⟩ := rfl
      have heq' : (npnTransformEquivProd n).symm (false, flip, σ) = ⟨σ, flip, false⟩ := rfl
      simp [heq, heq', ht]
    · have hf : ¬((⟨σ, flip, false⟩ : NPNTransform n) • b = b) := by
        rw [hiff_eq false, h0]; simp
      have heq : (npnTransformEquivProd n).symm (true, flip, σ) = ⟨σ, flip, true⟩ := rfl
      have heq' : (npnTransformEquivProd n).symm (false, flip, σ) = ⟨σ, flip, false⟩ := rfl
      simp [heq, heq', hf]
  rw [hsum_bool]
  by_cases hcond : finAll (2 ^ n) (fun x ↦
      let px := (bitEncode (fun i : Fin n ↦ x.val.testBit (σ i).val)).val
      Bool.xor neg₀ (r.testBit (px ^^^ fCode.val)) == r.testBit x.val) = true
  · have hfix : (⟨σ, flip, neg₀⟩ : NPNTransform n) • b = b :=
      (hiff_eq neg₀).mpr ⟨rfl, hcond⟩
    simp [hcond, hfix]
  · have hnfix : ¬((⟨σ, flip, neg₀⟩ : NPNTransform n) • b = b) := by
      rw [hiff_eq neg₀]; simp [hcond]
    simp [hcond, hnfix]

/-! #### General Orbit-Counting Certificate Theorem -/

private lemma strictMono_of_lt_succ :
    ∀ {m : ℕ} {f : Fin (m + 1) → ℕ},
      (∀ k : Fin m, f k.castSucc < f k.succ) → StrictMono f
  | 0, _, _ => fun i j hij ↦ by omega
  | m + 1, f, h => fun i j hij ↦ by
    have ih := strictMono_of_lt_succ (m := m) (f := fun x : Fin (m + 1) ↦ f x.castSucc)
      (fun k ↦ h k.castSucc)
    by_cases hj : j.val = m + 1
    · have hlast : j = Fin.last (m + 1) := Fin.ext hj
      subst hlast
      by_cases hi : i.val = m
      · have hcast : i = (Fin.last m).castSucc := Fin.ext hi
        subst hcast
        exact h (Fin.last m)
      · have hilt : i.val < m := by omega
        have hstep1 : f (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc <
            f (Fin.last m).castSucc := ih (by simp [Fin.lt_def, hilt])
        exact lt_trans (by simpa using hstep1) (h (Fin.last m))
    · have hjlt : j.val < m + 1 := by omega
      have hilt : i.val < m + 1 := by omega
      exact ih (a := ⟨i.val, hilt⟩) (b := ⟨j.val, hjlt⟩) hij

lemma npn_orbits_partition_and_card {n m : ℕ}
    (rep : Fin (m + 1) → ((Fin n → Bool) → Bool)) (stab : Fin (m + 1) → ℕ)
    (hsig : ∀ k : Fin m, npnSignature (rep k.castSucc) < npnSignature (rep k.succ))
    (hstab : ∀ i : Fin (m + 1),
      Fintype.card (MulAction.stabilizer (NPNTransform n) (rep i)) = stab i)
    (hsum : finSum (m + 1) (fun i ↦ (2 * 2 ^ n * n.factorial) / stab i) = 2 ^ (2 ^ n)) :
    (∀ b : (Fin n → Bool) → Bool, ∃ i : Fin (m + 1), b ∈ MulAction.orbit (NPNTransform n) (rep i)) ∧
      Fintype.card
        (Quotient (MulAction.orbitRel (NPNTransform n) ((Fin n → Bool) → Bool))) = m + 1 := by
  classical
  have hinj_sig : Function.Injective (fun i : Fin (m + 1) ↦ npnSignature (rep i)) :=
    (strictMono_of_lt_succ hsig).injective
  have hdisj_orb : ∀ ⦃i j : Fin (m + 1)⦄, i ≠ j →
      Disjoint (MulAction.orbit (NPNTransform n) (rep i)).toFinset
        (MulAction.orbit (NPNTransform n) (rep j)).toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro b hbi hbj
    rw [Set.mem_toFinset, MulAction.mem_orbit_iff] at hbi hbj
    obtain ⟨g₁, rfl⟩ := hbi
    obtain ⟨g₂, hg₂⟩ := hbj
    apply hij
    apply hinj_sig
    calc
      npnSignature (rep i) = npnSignature (g₁ • rep i) := (npnSignature_smul g₁ _).symm
      _ = npnSignature (g₂ • rep j) := by rw [hg₂]
      _ = npnSignature (rep j) := npnSignature_smul g₂ _
  have hcard_orb : ∀ i : Fin (m + 1),
      (MulAction.orbit (NPNTransform n) (rep i)).toFinset.card =
        (2 * 2 ^ n * n.factorial) / stab i := by
    intro i
    rw [Set.toFinset_card]
    have hmul :=
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group (NPNTransform n) (rep i)
    have hpos : 0 < stab i := by
      rw [← hstab i]
      exact Fintype.card_pos
    rw [hstab i, card_npnTransform] at hmul
    exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmul
  let U := Finset.univ.biUnion fun i : Fin (m + 1) ↦
    (MulAction.orbit (NPNTransform n) (rep i)).toFinset
  have hcard_U : U.card = Fintype.card ((Fin n → Bool) → Bool) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_orb hij)]
    simp_rw [hcard_orb]
    rw [sum_fin_eq_finSum, hsum, card_boolTruthTables]
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hcard_U
  have hsurj_orb : ∀ b : (Fin n → Bool) → Bool,
      ∃ i : Fin (m + 1), b ∈ MulAction.orbit (NPNTransform n) (rep i) := by
    intro b
    have hb : b ∈ U := by rw [hU_univ]; exact Finset.mem_univ b
    rcases Finset.mem_biUnion.mp hb with ⟨i, _, hbi⟩
    exact ⟨i, Set.mem_toFinset.mp hbi⟩
  refine ⟨hsurj_orb, ?_⟩
  let φ : Fin (m + 1) →
      Quotient (MulAction.orbitRel (NPNTransform n) ((Fin n → Bool) → Bool)) :=
    fun i ↦ Quotient.mk _ (rep i)
  have hinj_φ : Function.Injective φ := by
    intro i j hij
    have hrel : (MulAction.orbitRel (NPNTransform n) ((Fin n → Bool) → Bool)) (rep i) (rep j) :=
      Quotient.exact hij
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
    apply hinj_sig
    calc
      npnSignature (rep i) = npnSignature (g • rep j) := by rw [hg]
      _ = npnSignature (rep j) := npnSignature_smul g _
  have hsurj_φ : Function.Surjective φ := by
    intro q
    refine Quotient.inductionOn q fun b ↦ ?_
    obtain ⟨i, hbi⟩ := hsurj_orb b
    exact ⟨i, (Quotient.sound hbi).symm⟩
  let eqv := Equiv.ofBijective φ ⟨hinj_φ, hsurj_φ⟩
  rw [← Fintype.card_fin (m + 1)]
  exact (Fintype.card_congr eqv).symm

/-! ### Exact NPN Equivalence Class Count at $n = 3$ ($14$ Classes) -/

/-- Truth-table codes of the $14$ canonical NPN equivalence class representatives at $n = 3$. -/
@[expose] def rep3CodeList : List ℕ :=
  [105, 60, 30, 25, 27, 22, 23, 24, 7, 15, 6, 3, 1, 0]

private def stab3List : List ℕ :=
  [48, 16, 4, 2, 4, 6, 12, 12, 2, 16, 4, 4, 6, 48]

/-- Canonical representatives of the $14$ NPN equivalence classes of $3$-variable Boolean
functions. -/
def rep3 (i : Fin 14) : (Fin 3 → Bool) → Bool :=
  decodeTruthTable 3 (rep3CodeList.getD i.val 0)

lemma rep3_def (i : Fin 14) :
    rep3 i = decodeTruthTable 3 (rep3CodeList.getD i.val 0) := by rfl

private lemma rep3_sig_lt :
    ∀ k : Fin 13,
      fastNpnSig 3 (rep3CodeList.getD k.castSucc.val 0) <
        fastNpnSig 3 (rep3CodeList.getD k.succ.val 0) := by
  decide

private lemma rep3_stab_eq :
    ∀ i : Fin 14, fastStabCount 3 (rep3CodeList.getD i.val 0) = stab3List.getD i.val 0 := by
  decide

private lemma rep3_orbit_sum :
    finSum 14 (fun i ↦ (2 * 2 ^ 3 * Nat.factorial 3) / stab3List.getD i.val 0) = 2 ^ (2 ^ 3) := by
  decide

/-- Every $3$-variable Boolean function lies in the `NPNTransform 3`-orbit of `rep3 i` for some
$i \in \mathrm{Fin}\,14$. -/
theorem exists_mem_orbit_rep3 (b : (Fin 3 → Bool) → Bool) :
    ∃ i : Fin 14, b ∈ MulAction.orbit (NPNTransform 3) (rep3 i) := by
  refine (npn_orbits_partition_and_card rep3 (fun i ↦ stab3List.getD i.val 0)
    (fun k ↦ ?_) (fun i ↦ ?_) rep3_orbit_sum).1 b
  · rw [rep3_def, rep3_def, npnSignature_decodeTruthTable, npnSignature_decodeTruthTable]
    exact rep3_sig_lt k
  · rw [rep3_def, card_stabilizer_decodeTruthTable]
    exact rep3_stab_eq i

/-- Under NPN equivalence, the $256$ Boolean functions on $n = 3$ variables partition into
exactly $14$ equivalence classes. -/
theorem card_npnClasses_fin3 :
    Fintype.card
      (Quotient (MulAction.orbitRel (NPNTransform 3) ((Fin 3 → Bool) → Bool))) = 14 := by
  refine (npn_orbits_partition_and_card rep3 (fun i ↦ stab3List.getD i.val 0)
    (fun k ↦ ?_) (fun i ↦ ?_) rep3_orbit_sum).2
  · rw [rep3_def, rep3_def, npnSignature_decodeTruthTable, npnSignature_decodeTruthTable]
    exact rep3_sig_lt k
  · rw [rep3_def, card_stabilizer_decodeTruthTable]
    exact rep3_stab_eq i

end Papers.arxiv_2605_01637
end
