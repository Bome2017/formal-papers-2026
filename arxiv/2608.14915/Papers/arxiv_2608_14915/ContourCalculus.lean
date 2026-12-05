module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Order.Hom.WithTopBot
public import Papers.arxiv_2608_14915.Contours

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calculus of Contours: Order-Isomorphism Actions, Truncation, Translation, and Reparameterization

This module formalizes Sections 6.7–6.11 of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`),
developing the calculus of operations that produce new contours from existing ones:

- Order-isomorphism conjugation `c.conjExtOrderIso` and `c.conjOrderIso`, the group action of
  `ParamPoset ℓ ≃o ParamPoset ℓ` on `Contour ℓ`, step-function equivariance, and stabilizer
  characterizations for arbitrary, trivial, and standard contours.
- Finite truncation `c.truncate Γ` and its step function formula.
- Lattice-join translation `c.translate x` and its step function formula.
- Contour-type functions `IsContourType` and time-reparameterization `c.reparam f hf`.
- Coordinatewise product contours `Contour.coordwise` and the coupled two-parameter contour
  `Persistence.coupledContour`.

## Main declarations

- `Persistence.ExtParamPoset.liftOrderIso`: canonical extension of `ParamPoset ℓ ≃o ParamPoset ℓ`
  to `ExtParamPoset ℓ ≃o ExtParamPoset ℓ`.
- `Persistence.Contour.conjExtOrderIso`, `Persistence.Contour.conjOrderIso`,
  `Persistence.Contour.conjOrderIso_eq_top_iff`, `Persistence.Contour.instMulActionOrderIso`,
  `Persistence.Contour.conjOrderIso_eq_self_iff`, `Persistence.Contour.mem_stabilizer_iff`,
  `Persistence.Contour.conjOrderIso_trivial`,
  `Persistence.Contour.conjOrderIso_standard_eq_self_iff`,
  `Persistence.Contour.eq_of_conjOrderIso_standard_eq_self_of_eq_on_boundary`,
  `Persistence.Contour.eq_of_mem_stabilizer_standard_of_eq_on_boundary`,
  `Persistence.Contour.conjOrderIso_standard_dim_one_eq_refl`: order-isomorphism action on
  contours, boundary determination of standard-contour stabilizers, and stabilizer
  characterizations.
- `Persistence.Contour.truncate`, `Persistence.Contour.stepFunction_truncate`: finite truncation.
- `Persistence.Contour.translate`, `Persistence.Contour.stepFunction_translate`: join translation.
- `Persistence.IsContourType`, `Persistence.IsContourType.apply_zero_eq_zero_or_const_top`,
  `Persistence.Contour.reparam`, `Persistence.Contour.stepFunction_reparam`: contour-type time
  reparameterization.
- `Persistence.Contour.coordwise`, `Persistence.coupledContour`: coordinatewise contours and the
  coupled `2`-dimensional contour.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{sdgdghj}` (Section 6.7): `Persistence.ExtParamPoset.orderIso_apply_zero`,
    `Persistence.ExtParamPoset.orderIso_apply_top`, `Persistence.ExtParamPoset.liftOrderIso`,
    `Persistence.Contour.conjExtOrderIso`, `Persistence.Contour.conjOrderIso`,
    `Persistence.Contour.conjOrderIso_eq_top_iff`,
    `Persistence.Contour.stepFunction_conjExtOrderIso`,
    `Persistence.Contour.stepFunction_conjOrderIso`,
    `Persistence.Contour.conjOrderIso_conjOrderIso`, `Persistence.Contour.conjOrderIso_refl`,
    `Persistence.Contour.instMulActionOrderIso`, `Persistence.Contour.conjOrderIso_eq_self_iff`,
    `Persistence.Contour.mem_stabilizer_iff`, `Persistence.Contour.conjOrderIso_trivial`,
    `Persistence.Contour.conjOrderIso_standard_eq_self_iff`,
    `Persistence.Contour.eq_of_conjOrderIso_standard_eq_self_of_eq_on_boundary`,
    `Persistence.Contour.eq_of_mem_stabilizer_standard_of_eq_on_boundary`,
    `Persistence.Contour.conjOrderIso_standard_dim_one_eq_refl`.
  - `\label{asdfdfhdghj}` (Section 6.8): `Persistence.Contour.truncate`,
    `Persistence.Contour.stepFunction_truncate`.
  - `\label{dsdgdfh}` (Section 6.9): `Persistence.Contour.translate`,
    `Persistence.Contour.stepFunction_translate`.
  - `\label{lbacmgocbd}` (Section 6.10): `Persistence.IsContourType`,
    `Persistence.IsContourType.apply_zero_eq_zero_or_const_top`, `Persistence.Contour.reparam`,
    `Persistence.Contour.threshold_reparam`, `Persistence.Contour.stepFunction_reparam`.
  - `\label{mgdfdokobh}` (Section 6.11): `Persistence.Contour.coordwise`,
    `Persistence.coupledContour`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2608_14915.Persistence

/-! ### Order-isomorphism action and stabilizers -/

namespace ExtParamPoset

variable {ℓ : ℕ}

/-- Every order isomorphism `φ : [0, ∞)^ℓ_∞ ≃o [0, ∞)^ℓ_∞` fixes `⊥ = ↑0`. -/
theorem orderIso_apply_zero (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) :
    φ (0 : ParamPoset ℓ) = (0 : ParamPoset ℓ) :=
  φ.map_bot

/-- Every order isomorphism `φ : [0, ∞)^ℓ_∞ ≃o [0, ∞)^ℓ_∞` fixes `⊤`. -/
theorem orderIso_apply_top (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) :
    φ ⊤ = ⊤ :=
  φ.map_top

/-- Canonical extension of an order isomorphism of `[0, ∞)^ℓ` to `[0, ∞)^ℓ_∞`. -/
def liftOrderIso (φ : ParamPoset ℓ ≃o ParamPoset ℓ) : ExtParamPoset ℓ ≃o ExtParamPoset ℓ :=
  φ.withTopCongr

lemma liftOrderIso_def (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    liftOrderIso φ = φ.withTopCongr := rfl

@[simp]
lemma liftOrderIso_coe (φ : ParamPoset ℓ ≃o ParamPoset ℓ) (v : ParamPoset ℓ) :
    liftOrderIso φ (v : ExtParamPoset ℓ) = (φ v : ExtParamPoset ℓ) := rfl

@[simp]
lemma liftOrderIso_top (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    liftOrderIso φ ⊤ = ⊤ := rfl

@[simp]
lemma liftOrderIso_symm (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (liftOrderIso φ).symm = liftOrderIso φ.symm :=
  (OrderIso.withTopCongr_symm φ).symm

lemma liftOrderIso_inv (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (liftOrderIso φ)⁻¹ = liftOrderIso φ⁻¹ :=
  liftOrderIso_symm φ

@[simp]
lemma liftOrderIso_refl :
    liftOrderIso (OrderIso.refl (ParamPoset ℓ)) = OrderIso.refl (ExtParamPoset ℓ) :=
  OrderIso.withTopCongr_refl

lemma liftOrderIso_one :
    liftOrderIso (1 : ParamPoset ℓ ≃o ParamPoset ℓ) = 1 :=
  liftOrderIso_refl

@[simp]
lemma liftOrderIso_trans (φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    liftOrderIso (φ.trans ψ) = (liftOrderIso φ).trans (liftOrderIso ψ) :=
  OrderIso.withTopCongr_trans φ ψ

lemma liftOrderIso_mul (φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    liftOrderIso (φ * ψ) = liftOrderIso φ * liftOrderIso ψ :=
  OrderIso.withTopCongr_trans ψ φ

end ExtParamPoset

namespace Contour

variable {ℓ : ℕ}

/-- Conjugate a contour `c` by an order isomorphism `φ : [0, ∞)^ℓ_∞ ≃o [0, ∞)^ℓ_∞`:
`v *^φ t = φ⁻¹ (φ v * t)`. -/
def conjExtOrderIso (c : Contour ℓ) (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) : Contour ℓ where
  act v t := φ.symm (c (φ v) t)
  le_act v t := φ.le_symm_apply.mpr (c.le_act (φ v) t)
  mono v w hvw s t hst := φ.symm.monotone (c.mono (φ.monotone hvw) hst)
  act_act_le v s t := by
    simp only [OrderIso.apply_symm_apply]
    exact φ.symm.monotone (c.act_act_le (φ v) s t)
  closed_ray v w := by
    have hset : {t : ℝ≥0 | w ≤ φ.symm (c (φ v) t)} = {t : ℝ≥0 | φ w ≤ c (φ v) t} := by
      ext t
      exact φ.le_symm_apply
    rw [hset]
    exact c.closed_ray_apply (φ v) (φ w)

@[simp, grind =]
lemma conjExtOrderIso_apply (c : Contour ℓ) (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.conjExtOrderIso φ v t = φ.symm (c (φ v) t) := rfl

/-- Step function of `c.conjExtOrderIso φ`: `δ^φ(v, w) = δ(φ v, φ w)`. -/
@[simp]
theorem stepFunction_conjExtOrderIso (c : Contour ℓ) (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ)
    (v w : ExtParamPoset ℓ) :
    (c.conjExtOrderIso φ).stepFunction v w = c.stepFunction (φ v) (φ w) :=
  stepFunction_eq_of_threshold_eq fun t ↦ by
    simp only [conjExtOrderIso_apply]
    exact φ.le_symm_apply

/-- Conjugate a contour `c` by an order isomorphism `φ : [0, ∞)^ℓ ≃o [0, ∞)^ℓ`. -/
def conjOrderIso (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ) : Contour ℓ :=
  c.conjExtOrderIso (ExtParamPoset.liftOrderIso φ)

lemma conjOrderIso_def (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    c.conjOrderIso φ = c.conjExtOrderIso (ExtParamPoset.liftOrderIso φ) := rfl

@[simp]
lemma conjOrderIso_apply (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.conjOrderIso φ v t =
      (ExtParamPoset.liftOrderIso φ).symm (c (ExtParamPoset.liftOrderIso φ v) t) := rfl

lemma conjOrderIso_apply_top (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ) (t : ℝ≥0) :
    c.conjOrderIso φ ⊤ t = ⊤ := by
  simp

/-- Characterization of when `c.conjOrderIso φ v t = ⊤`: either `v = ⊤`, or `v` is finite and
`c ↑(φ v₀) t = ⊤`. -/
theorem conjOrderIso_eq_top_iff (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.conjOrderIso φ v t = ⊤ ↔
      v = ⊤ ∨ ∃ v₀ : ParamPoset ℓ,
        v = (v₀ : ExtParamPoset ℓ) ∧ c (φ v₀ : ExtParamPoset ℓ) t = ⊤ := by
  induction v using WithTop.recTopCoe with
  | top => simp
  | coe v₀ =>
    have hinv : (ExtParamPoset.liftOrderIso φ).symm = ExtParamPoset.liftOrderIso φ.symm :=
      ExtParamPoset.liftOrderIso_symm φ
    simp only [conjOrderIso_apply, ExtParamPoset.liftOrderIso_coe, hinv, WithTop.coe_ne_top,
      WithTop.coe_inj, exists_eq_left', false_or]
    induction h : c (φ v₀ : ExtParamPoset ℓ) t using WithTop.recTopCoe <;> simp

@[simp]
lemma stepFunction_conjOrderIso (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ)
    (v w : ExtParamPoset ℓ) :
    (c.conjOrderIso φ).stepFunction v w =
      c.stepFunction (ExtParamPoset.liftOrderIso φ v) (ExtParamPoset.liftOrderIso φ w) :=
  c.stepFunction_conjExtOrderIso (ExtParamPoset.liftOrderIso φ) v w

/-- Composition law `(c^φ)^ψ = c^(ψ.trans φ)` (which equals `c^(φ * ψ)` under composition
multiplication on `ParamPoset ℓ ≃o ParamPoset ℓ`). -/
@[simp]
theorem conjOrderIso_conjOrderIso (c : Contour ℓ) (φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (c.conjOrderIso φ).conjOrderIso ψ = c.conjOrderIso (ψ.trans φ) := by
  ext v t
  simp [OrderIso.trans_apply]

theorem conjOrderIso_mul (c : Contour ℓ) (φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (c.conjOrderIso φ).conjOrderIso ψ = c.conjOrderIso (φ * ψ) :=
  c.conjOrderIso_conjOrderIso φ ψ

@[simp]
theorem conjOrderIso_refl (c : Contour ℓ) :
    c.conjOrderIso (OrderIso.refl (ParamPoset ℓ)) = c := by
  ext v t
  simp

theorem conjOrderIso_one (c : Contour ℓ) :
    c.conjOrderIso (1 : ParamPoset ℓ ≃o ParamPoset ℓ) = c :=
  c.conjOrderIso_refl

/-- Left `MulAction` of the order-automorphism group `ParamPoset ℓ ≃o ParamPoset ℓ` on
`Contour ℓ`, defined by `φ • c = c.conjOrderIso φ⁻¹` (corresponding to the right action
`c ↦ c^φ`). -/
instance instMulActionOrderIso : MulAction (ParamPoset ℓ ≃o ParamPoset ℓ) (Contour ℓ) where
  smul φ c := c.conjOrderIso φ⁻¹
  one_smul c := by
    change c.conjOrderIso (1⁻¹ : ParamPoset ℓ ≃o ParamPoset ℓ) = c
    rw [inv_one, conjOrderIso_one]
  mul_smul φ ψ c := by
    change c.conjOrderIso (φ * ψ)⁻¹ = (c.conjOrderIso ψ⁻¹).conjOrderIso φ⁻¹
    rw [mul_inv_rev, conjOrderIso_mul]

lemma smul_def (φ : ParamPoset ℓ ≃o ParamPoset ℓ) (c : Contour ℓ) :
    φ • c = c.conjOrderIso φ⁻¹ := rfl

/-- Characterization of fixed contours `c.conjOrderIso φ = c`: `c ↑v t = ⊤ ↔ c ↑(φ v) t = ⊤`,
and whenever `c ↑v t = ↑u` is finite, `c ↑(φ v) t = ↑(φ u)`. -/
theorem conjOrderIso_eq_self_iff (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    c.conjOrderIso φ = c ↔
      ∀ (v : ParamPoset ℓ) (t : ℝ≥0),
        (c (v : ExtParamPoset ℓ) t = ⊤ ↔ c (φ v : ExtParamPoset ℓ) t = ⊤) ∧
          ∀ u : ParamPoset ℓ, c (v : ExtParamPoset ℓ) t = ↑u →
            c (φ v : ExtParamPoset ℓ) t = ↑(φ u) := by
  constructor
  · intro h v t
    have hv : (ExtParamPoset.liftOrderIso φ).symm (c (φ v : ExtParamPoset ℓ) t) =
        c (v : ExtParamPoset ℓ) t := by
      have h' := congr_fun (DFunLike.congr_fun h (v : ExtParamPoset ℓ)) t
      simpa using h'
    have hv' : c (φ v : ExtParamPoset ℓ) t =
        ExtParamPoset.liftOrderIso φ (c (v : ExtParamPoset ℓ) t) := by
      rw [← hv, OrderIso.apply_symm_apply]
    refine ⟨?_, ?_⟩
    · rw [hv']
      induction (c (v : ExtParamPoset ℓ) t) using WithTop.recTopCoe <;> simp
    · intro u hu
      rw [hv', hu, ExtParamPoset.liftOrderIso_coe]
  · intro h
    ext v t
    induction v using WithTop.recTopCoe with
    | top => simp
    | coe v₀ =>
      obtain ⟨htop, hfin⟩ := h v₀ t
      rcases eq_or_ne (c (v₀ : ExtParamPoset ℓ) t) ⊤ with h₁ | h₁
      · have h₂ : c (φ v₀ : ExtParamPoset ℓ) t = ⊤ := htop.mp h₁
        simp [h₁, h₂]
      · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp h₁
        have h₂ : c (φ v₀ : ExtParamPoset ℓ) t = ↑(φ u) := hfin u hu.symm
        simp [← hu, h₂]

/-- Membership in `MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) c`. -/
theorem mem_stabilizer_iff (c : Contour ℓ) (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    φ ∈ MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) c ↔
      ∀ (v : ParamPoset ℓ) (t : ℝ≥0),
        (c (v : ExtParamPoset ℓ) t = ⊤ ↔ c (φ v : ExtParamPoset ℓ) t = ⊤) ∧
          ∀ u : ParamPoset ℓ, c (v : ExtParamPoset ℓ) t = ↑u →
            c (φ v : ExtParamPoset ℓ) t = ↑(φ u) := by
  rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, smul_def, inv_inv,
    conjOrderIso_eq_self_iff]

/-- The trivial contour is fixed by every order isomorphism. -/
@[simp]
theorem conjOrderIso_trivial (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (trivial ℓ).conjOrderIso φ = trivial ℓ := by
  ext v t
  simp

@[simp]
theorem stabilizer_trivial :
    MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) (trivial ℓ) = ⊤ := by
  ext φ
  rw [MulAction.mem_stabilizer_iff, smul_def, conjOrderIso_trivial]
  simp

/-- An order isomorphism `φ` fixes the standard contour if and only if
`φ (v + diag ℓ t) = φ v + diag ℓ t` for all `v ∈ [0, ∞)^ℓ` and `t ∈ [0, ∞)`. -/
theorem conjOrderIso_standard_eq_self_iff (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    (standard ℓ).conjOrderIso φ = standard ℓ ↔
      ∀ (v : ParamPoset ℓ) (t : ℝ≥0), φ (v + ParamPoset.diag ℓ t) = φ v + ParamPoset.diag ℓ t := by
  rw [conjOrderIso_eq_self_iff]
  constructor
  · intro h v t
    have h₂ := (h v t).2 (v + ParamPoset.diag ℓ t) rfl
    rw [standard_apply_coe, WithTop.coe_inj] at h₂
    exact h₂.symm
  · intro h v t
    refine ⟨by simp, fun u hu ↦ ?_⟩
    rw [standard_apply_coe, WithTop.coe_inj] at hu
    subst hu
    rw [standard_apply_coe, h v t]

/-- Characterization of the stabilizer of `standard ℓ`. -/
theorem mem_stabilizer_standard_iff (φ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    φ ∈ MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) (standard ℓ) ↔
      ∀ (v : ParamPoset ℓ) (t : ℝ≥0), φ (v + ParamPoset.diag ℓ t) = φ v + ParamPoset.diag ℓ t := by
  rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, smul_def, inv_inv,
    conjOrderIso_standard_eq_self_iff]

/-- Every element `v : ParamPoset ℓ` decomposes as `u + ParamPoset.diag ℓ t` with `u` on the
coordinate boundary `{u | ∃ i : Fin ℓ, u i = 0}` whenever `0 < ℓ`. -/
lemma eq_boundary_add_diag {ℓ : ℕ} (hℓ : 0 < ℓ) (v : ParamPoset ℓ) :
    ∃ (u : ParamPoset ℓ) (t : ℝ≥0), (∃ i : Fin ℓ, u i = 0) ∧ v = u + ParamPoset.diag ℓ t := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ v hne
  refine ⟨fun j ↦ v j - v i₀, v i₀, ⟨i₀, tsub_self _⟩, funext fun j ↦ ?_⟩
  exact (tsub_add_cancel_of_le (hi₀ j (Finset.mem_univ j))).symm

/-- Order isomorphisms fixing `standard ℓ` are uniquely determined by their values on the
boundary `{v ∈ [0, ∞)^ℓ | ∃ i, v i = 0}`. -/
theorem eq_of_conjOrderIso_standard_eq_self_of_eq_on_boundary
    {φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ}
    (hφ : (standard ℓ).conjOrderIso φ = standard ℓ)
    (hψ : (standard ℓ).conjOrderIso ψ = standard ℓ)
    (hb : ∀ v : ParamPoset ℓ, (∃ i : Fin ℓ, v i = 0) → φ v = ψ v) :
    φ = ψ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · ext v i; exact Fin.elim0 i
  · have hshiftφ := (conjOrderIso_standard_eq_self_iff φ).mp hφ
    have hshiftψ := (conjOrderIso_standard_eq_self_iff ψ).mp hψ
    ext v i
    obtain ⟨u, t, hu, rfl⟩ := eq_boundary_add_diag hℓ v
    rw [hshiftφ u t, hshiftψ u t, hb u hu]

/-- Elements of `MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) (standard ℓ)` are uniquely
determined by their values on the boundary `{v ∈ [0, ∞)^ℓ | ∃ i, v i = 0}`. -/
theorem eq_of_mem_stabilizer_standard_of_eq_on_boundary
    {φ ψ : ParamPoset ℓ ≃o ParamPoset ℓ}
    (hφ : φ ∈ MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) (standard ℓ))
    (hψ : ψ ∈ MulAction.stabilizer (ParamPoset ℓ ≃o ParamPoset ℓ) (standard ℓ))
    (hb : ∀ v : ParamPoset ℓ, (∃ i : Fin ℓ, v i = 0) → φ v = ψ v) :
    φ = ψ :=
  eq_of_conjOrderIso_standard_eq_self_of_eq_on_boundary
    (by rwa [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, smul_def, inv_inv] at hφ)
    (by rwa [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, smul_def, inv_inv] at hψ)
    hb

/-- In dimension `ℓ = 1`, only the identity order isomorphism fixes the standard contour. -/
theorem conjOrderIso_standard_dim_one_eq_refl {φ : ParamPoset 1 ≃o ParamPoset 1}
    (hφ : (standard 1).conjOrderIso φ = standard 1) :
    φ = OrderIso.refl (ParamPoset 1) := by
  refine eq_of_conjOrderIso_standard_eq_self_of_eq_on_boundary hφ (conjOrderIso_refl (standard 1))
    fun v ⟨i, hi⟩ ↦ ?_
  have hv0 : v = 0 := funext fun j ↦ by obtain rfl : j = i := Subsingleton.elim j i; exact hi
  subst hv0
  exact φ.map_bot.trans (OrderIso.refl (ParamPoset 1)).map_bot.symm

@[simp]
theorem stabilizer_standard_dim_one :
    MulAction.stabilizer (ParamPoset 1 ≃o ParamPoset 1) (standard 1) = ⊥ := by
  ext φ
  rw [MulAction.mem_stabilizer_iff, smul_def, Subgroup.mem_bot, ← inv_eq_one]
  refine ⟨fun h ↦ conjOrderIso_standard_dim_one_eq_refl h, fun h ↦ ?_⟩
  rw [h]
  exact conjOrderIso_refl (standard 1)

/-! ### Truncation and translation -/

/-- Underlying action of finite truncation `c_{/Γ}`. -/
noncomputable def truncateAct (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    (v : ExtParamPoset ℓ) (t : ℝ≥0) : ExtParamPoset ℓ :=
  @ite _ (∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) (Classical.propDecidable _) ⊤ (c v t)

lemma truncateAct_def (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    truncateAct c Γ v t =
      @ite _ (∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) (Classical.propDecidable _) ⊤ (c v t) :=
  rfl

private lemma truncateAct_of_exists {c : Contour ℓ} {Γ : Finset (ParamPoset ℓ)}
    {v : ExtParamPoset ℓ} {t : ℝ≥0} (h : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) :
    truncateAct c Γ v t = ⊤ := by
  classical
  simp [truncateAct, h]

private lemma truncateAct_of_not_exists {c : Contour ℓ} {Γ : Finset (ParamPoset ℓ)}
    {v : ExtParamPoset ℓ} {t : ℝ≥0} (h : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) :
    truncateAct c Γ v t = c v t := by
  classical
  simp [truncateAct, h]

private lemma finset_inf_le_coe_iff (Γ : Finset (ParamPoset ℓ)) (f : ParamPoset ℓ → ℝ≥0∞)
    (t : ℝ≥0) :
    Γ.inf f ≤ (t : ℝ≥0∞) ↔ ∃ x ∈ Γ, f x ≤ (t : ℝ≥0∞) := by
  classical
  induction Γ using Finset.induction with
  | empty => simp
  | insert x s hxs ih =>
    simp only [Finset.inf_insert, inf_le_iff, ih, Finset.mem_insert, exists_eq_or_imp]

/-- Truncation `c_{/Γ}` of a contour `c` by a finite subset `Γ : Finset (ParamPoset ℓ)`:
`v *_{/Γ} t = ⊤` if `∃ x ∈ Γ, ↑x ≤ c v t`, and `c v t` otherwise. -/
noncomputable def truncate (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ)) : Contour ℓ where
  act := truncateAct c Γ
  le_act v t := by
    by_cases h : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t
    · rw [truncateAct_of_exists h]
      exact le_top
    · rw [truncateAct_of_not_exists h]
      exact c.le_act v t
  mono v w hvw s t hst := by
    by_cases hw : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c w t
    · rw [truncateAct_of_exists hw]
      exact le_top
    · have hv : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v s := by
        rintro ⟨x, hx, hle⟩
        exact hw ⟨x, hx, hle.trans (c.mono hvw hst)⟩
      rw [truncateAct_of_not_exists hv, truncateAct_of_not_exists hw]
      exact c.mono hvw hst
  act_act_le v s t := by
    by_cases hst : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v (s + t)
    · rw [truncateAct_of_exists hst]
      exact le_top
    · have hs : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v s := by
        rintro ⟨x, hx, hle⟩
        exact hst ⟨x, hx, hle.trans (c.mono_right v le_self_add)⟩
      have hss : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c (c v s) t := by
        rintro ⟨x, hx, hle⟩
        exact hst ⟨x, hx, hle.trans (c.act_act_le v s t)⟩
      rw [truncateAct_of_not_exists hs, truncateAct_of_not_exists hss,
        truncateAct_of_not_exists hst]
      exact c.act_act_le v s t
  closed_ray v w := by
    let d : ℝ≥0∞ := min (c.stepFunction v w) (Γ.inf fun x ↦ c.stepFunction v ↑x)
    have hmem_iff : ∀ t : ℝ≥0, w ≤ truncateAct c Γ v t ↔ d ≤ (t : ℝ≥0∞) := by
      intro t
      by_cases hex : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t
      · rw [truncateAct_of_exists hex]
        simp only [le_top, true_iff, d, min_le_iff]
        right
        obtain ⟨x, hx, hle⟩ := hex
        exact (Finset.inf_le hx).trans ((c.stepFunction_le_coe_iff v ↑x t).mpr hle)
      · rw [truncateAct_of_not_exists hex]
        simp only [d, min_le_iff, c.stepFunction_le_coe_iff,
          finset_inf_le_coe_iff Γ (fun x ↦ c.stepFunction v ↑x) t]
        constructor
        · exact Or.inl
        · rintro (hw | ⟨x, hx, hle⟩)
          · exact hw
          · exact absurd ⟨x, hx, hle⟩ hex
    rcases eq_top_or_lt_top d with htop | hlt
    · refine Or.inl ?_
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hmem_iff, htop]
      exact ENNReal.not_top_le_coe
    · refine Or.inr ⟨d.toNNReal, ?_⟩
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, hmem_iff]
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]

@[simp]
theorem truncate_apply_of_exists (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    {v : ExtParamPoset ℓ} {t : ℝ≥0} (h : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) :
    c.truncate Γ v t = ⊤ :=
  truncateAct_of_exists h

@[simp]
theorem truncate_apply_of_not_exists (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    {v : ExtParamPoset ℓ} {t : ℝ≥0} (h : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t) :
    c.truncate Γ v t = c v t :=
  truncateAct_of_not_exists h

theorem le_truncate_iff (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    (v w : ExtParamPoset ℓ) (t : ℝ≥0) :
    w ≤ c.truncate Γ v t ↔ w ≤ c v t ∨ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t := by
  by_cases h : ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c v t
  · simp [truncate_apply_of_exists c Γ h, h]
  · simp [truncate_apply_of_not_exists c Γ h, h]

/-- Step function of the truncated contour `c.truncate Γ`:
`δ_{/Γ}(v, w) = min(δ(v, w), inf_{x ∈ Γ} δ(v, x))`. -/
theorem stepFunction_truncate (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    (v w : ExtParamPoset ℓ) :
    (c.truncate Γ).stepFunction v w =
      min (c.stepFunction v w) (Γ.inf fun x ↦ c.stepFunction v (x : ExtParamPoset ℓ)) := by
  refine ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ ?_
  rw [stepFunction_le_coe_iff, le_truncate_iff, min_le_iff, stepFunction_le_coe_iff,
    finset_inf_le_coe_iff]
  simp only [stepFunction_le_coe_iff]

/-- Translation `c_{∨ x}` of a contour `c` by `x ∈ [0, ∞)^ℓ_∞`: `v *_{∨ x} t = (v ⊔ x) * t`. -/
def translate (c : Contour ℓ) (x : ExtParamPoset ℓ) : Contour ℓ where
  act v t := c (v ⊔ x) t
  le_act v t := le_sup_left.trans (c.le_act (v ⊔ x) t)
  mono v w hvw s t hst := c.mono (sup_le_sup_right hvw x) hst
  act_act_le v s t := by
    have hx : x ≤ c (v ⊔ x) s := le_sup_right.trans (c.le_act (v ⊔ x) s)
    rw [sup_eq_left.mpr hx]
    exact c.act_act_le (v ⊔ x) s t
  closed_ray v w := c.closed_ray_apply (v ⊔ x) w

@[simp, grind =]
lemma translate_apply (c : Contour ℓ) (x v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.translate x v t = c (v ⊔ x) t := rfl

/-- Step function of the translated contour `c.translate x`: `δ_{∨ x}(v, w) = δ(v ⊔ x, w)`. -/
@[simp]
theorem stepFunction_translate (c : Contour ℓ) (x v w : ExtParamPoset ℓ) :
    (c.translate x).stepFunction v w = c.stepFunction (v ⊔ x) w :=
  stepFunction_eq_of_threshold_eq fun t ↦ by simp

end Contour

/-! ### Contour-type time reparameterizations -/

/-- A function `f : [0, ∞) → [0, ∞]` is of contour type if it is super-additive
(`f s + f t ≤ f (s + t)`) and right-continuous in the sense that `sInf (f '' T) = f (sInf T)` for
every nonempty `T ⊆ [0, ∞)`. -/
structure IsContourType (f : ℝ≥0 → ℝ≥0∞) : Prop where
  /-- Super-additivity: `f s + f t ≤ f (s + t)`. -/
  superadditive : ∀ s t : ℝ≥0, f s + f t ≤ f (s + t)
  /-- Right-continuity: `sInf (f '' T) = f (sInf T)` for every nonempty `T ⊆ [0, ∞)`. -/
  sInf_image : ∀ T : Set ℝ≥0, T.Nonempty → sInf (f '' T) = f (sInf T)

namespace IsContourType

lemma mono {f : ℝ≥0 → ℝ≥0∞} (hf : IsContourType f) : Monotone f := by
  intro s t hst
  have h : s + (t - s) = t := add_tsub_cancel_of_le hst
  calc
    f s ≤ f s + f (t - s) := le_self_add
    _ ≤ f (s + (t - s)) := hf.superadditive s (t - s)
    _ = f t := by rw [h]

/-- Super-additivity implies that either `f 0 = 0` or `f` is constantly `⊤`. -/
theorem apply_zero_eq_zero_or_const_top {f : ℝ≥0 → ℝ≥0∞} (hf : IsContourType f) :
    f 0 = 0 ∨ ∀ t : ℝ≥0, f t = ⊤ := by
  rcases eq_or_ne (f 0) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have htop : f 0 = ⊤ := by
      by_contra hne
      have hle : f 0 + f 0 ≤ f 0 + 0 := by
        simpa using hf.superadditive 0 0
      have hlt : f 0 + 0 < f 0 + f 0 :=
        ENNReal.add_lt_add_left hne (pos_iff_ne_zero.mpr h0)
      exact not_lt_of_ge hle hlt
    intro t
    exact top_le_iff.mp (htop ▸ hf.mono bot_le)

end IsContourType

namespace Contour

variable {ℓ : ℕ}

/-- Action of a contour `c` extended to `ℝ≥0∞` scale values (`c v t` for finite `t`, `⊤` at
`⊤`). -/
noncomputable def actENNReal (c : Contour ℓ) (v : ExtParamPoset ℓ) (a : ℝ≥0∞) : ExtParamPoset ℓ :=
  match a with
  | ⊤ => ⊤
  | (t : ℝ≥0) => c v t

lemma actENNReal_def (c : Contour ℓ) (v : ExtParamPoset ℓ) (a : ℝ≥0∞) :
    c.actENNReal v a = match a with | ⊤ => ⊤ | (t : ℝ≥0) => c v t := rfl

@[simp]
lemma actENNReal_top (c : Contour ℓ) (v : ExtParamPoset ℓ) : c.actENNReal v ⊤ = ⊤ := rfl

@[simp]
lemma actENNReal_coe (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.actENNReal v (t : ℝ≥0∞) = c v t := rfl

lemma le_actENNReal_iff_stepFunction_le (c : Contour ℓ) (v w : ExtParamPoset ℓ) (a : ℝ≥0∞) :
    w ≤ c.actENNReal v a ↔ c.stepFunction v w ≤ a := by
  induction a with
  | top => simp
  | coe t => exact (c.stepFunction_le_coe_iff v w t).symm

/-- Time-reparameterization `c_f` of a contour `c` by a contour-type function `f : ℝ≥0 → ℝ≥0∞`. -/
noncomputable def reparam (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f) : Contour ℓ :=
  ofInfPreserving
    (fun v t ↦ c.actENNReal v (f t))
    (fun v t ↦ by
      cases hft : f t with
      | top => exact le_top
      | coe s => exact c.le_act v s)
    (fun v w hvw s t hst ↦ by
      have hfs : f s ≤ f t := hf.mono hst
      cases hft : f t with
      | top => exact le_top
      | coe b =>
        rw [hft] at hfs
        cases hfs_eq : f s with
        | top =>
          rw [hfs_eq] at hfs
          exact absurd hfs ENNReal.not_top_le_coe
        | coe a =>
          rw [hfs_eq] at hfs
          exact c.mono hvw (ENNReal.coe_le_coe.mp hfs))
    (fun v s t ↦ by
      have hsup : f s + f t ≤ f (s + t) := hf.superadditive s t
      cases hfst : f (s + t) with
      | top => exact le_top
      | coe u =>
        rw [hfst] at hsup
        cases hfs : f s with
        | top =>
          rw [hfs, top_add] at hsup
          exact absurd hsup ENNReal.not_top_le_coe
        | coe a =>
          cases hft : f t with
          | top =>
            rw [hft, add_top] at hsup
            exact absurd hsup ENNReal.not_top_le_coe
          | coe b =>
            rw [hfs, hft, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hsup
            exact (c.act_act_le v a b).trans (c.mono_right v hsup))
    (fun v T hT ↦ by
      apply le_antisymm
      · refine ExtParamPoset.le_sInf_of_forall ?_
        rintro _ ⟨t, ht, rfl⟩
        have hle : f (sInf T) ≤ f t := hf.mono (csInf_le (OrderBot.bddBelow T) ht)
        exact (c.le_actENNReal_iff_stepFunction_le v _ (f t)).mpr
          (((c.le_actENNReal_iff_stepFunction_le v _ (f (sInf T))).mp le_rfl).trans hle)
      · rw [c.le_actENNReal_iff_stepFunction_le, ← hf.sInf_image T hT]
        refine le_sInf ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [← c.le_actENNReal_iff_stepFunction_le]
        exact ExtParamPoset.sInf_le_of_mem ⟨t, ht, rfl⟩)

@[simp, grind =]
lemma reparam_apply (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.reparam f hf v t = c.actENNReal v (f t) := rfl

/-- Threshold set characterization for `c.reparam f hf`:
`{t | w ≤ c.reparam f hf v t} = {t | c.stepFunction v w ≤ f t}`. -/
theorem threshold_reparam (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f)
    (v w : ExtParamPoset ℓ) :
    {t : ℝ≥0 | w ≤ c.reparam f hf v t} = {t : ℝ≥0 | c.stepFunction v w ≤ f t} := by
  ext t
  exact c.le_actENNReal_iff_stepFunction_le v w (f t)

/-- Step function of the time-reparameterized contour:
`δ_{c_f}(v, w) = ⨅ {t ∈ [0, ∞) | δ(v, w) ≤ f t}`. -/
theorem stepFunction_reparam (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f)
    (v w : ExtParamPoset ℓ) :
    (c.reparam f hf).stepFunction v w =
      sInf ((ENNReal.ofNNReal) '' {t : ℝ≥0 | c.stepFunction v w ≤ f t}) := by
  rw [(c.reparam f hf).stepFunction_def, threshold_reparam]

theorem stepFunction_reparam_lt_coe_iff (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f)
    (v w : ExtParamPoset ℓ) (t : ℝ≥0) :
    (c.reparam f hf).stepFunction v w < (t : ℝ≥0∞) ↔
      ∃ s : ℝ≥0, s < t ∧ c.stepFunction v w ≤ f s := by
  rw [stepFunction_lt_coe_iff]
  simp only [reparam_apply, le_actENNReal_iff_stepFunction_le]

/-! ### Coordinatewise and coupled contours -/

/-- Underlying action of the coordinatewise contour `coordwise cs`. -/
noncomputable def coordwiseAct (cs : Fin ℓ → Contour 1) (v : ExtParamPoset ℓ)
    (t : ℝ≥0) : ExtParamPoset ℓ :=
  match v with
  | ⊤ => ⊤
  | (v₀ : ParamPoset ℓ) => by
      classical
      exact if h : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤ then
        ↑(fun i : Fin ℓ ↦ ((cs i (fun _ ↦ v₀ i : ParamPoset 1) t).untop (h i).ne) 0)
      else ⊤

private lemma coordwiseAct_top (cs : Fin ℓ → Contour 1) (t : ℝ≥0) :
    coordwiseAct cs ⊤ t = ⊤ := rfl

private lemma coordwiseAct_coe_of_lt_top (cs : Fin ℓ → Contour 1) (v₀ : ParamPoset ℓ)
    (t : ℝ≥0) (h : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤) :
    coordwiseAct cs (v₀ : ExtParamPoset ℓ) t =
      ↑(fun i : Fin ℓ ↦ ((cs i (fun _ ↦ v₀ i : ParamPoset 1) t).untop (h i).ne) 0) := by
  classical
  simp [coordwiseAct, h]

private lemma coordwiseAct_coe_of_not_lt_top (cs : Fin ℓ → Contour 1) (v₀ : ParamPoset ℓ)
    (t : ℝ≥0) (h : ¬ ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤) :
    coordwiseAct cs (v₀ : ExtParamPoset ℓ) t = ⊤ := by
  classical
  simp [coordwiseAct, h]

private lemma param1_eq_const (x : ParamPoset 1) : x = fun _ : Fin 1 ↦ x 0 := by
  ext j
  fin_cases j
  rfl

private lemma untop_param1_coe {x : ExtParamPoset 1} (hx : x < ⊤) :
    (↑(fun _ : Fin 1 ↦ (x.untop hx.ne) 0) : ExtParamPoset 1) = x := by
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp hx.ne
  rw [WithTop.untop_coe]
  exact congrArg (WithTop.some) (param1_eq_const y).symm

private lemma sInf_image_const_top {T : Set ℝ≥0}
    (f : ℝ≥0 → ExtParamPoset ℓ) (hf : ∀ t ∈ T, f t = ⊤) :
    sInf (f '' T) = ⊤ := by
  refine top_le_iff.mp (ExtParamPoset.le_sInf_of_forall fun x hx ↦ ?_)
  rcases hx with ⟨t, ht, rfl⟩
  exact (hf t ht).ge

private lemma eq_top_of_not_lt_top {α : Type*} [Preorder α] {x : WithTop α} (h : ¬ x < ⊤) :
    x = ⊤ :=
  not_ne_iff.mp (WithTop.lt_top_iff_ne_top.not.mp h)

private lemma coe_le_coordwiseAct_iff (cs : Fin ℓ → Contour 1) (v₀ w₀ : ParamPoset ℓ)
    (t : ℝ≥0) :
    (w₀ : ExtParamPoset ℓ) ≤ coordwiseAct cs (v₀ : ExtParamPoset ℓ) t ↔
      (∃ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t = ⊤) ∨
        ∀ i : Fin ℓ, (fun _ ↦ w₀ i : ParamPoset 1) ≤ cs i (fun _ ↦ v₀ i : ParamPoset 1) t := by
  by_cases h : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤
  · rw [coordwiseAct_coe_of_lt_top cs v₀ t h, WithTop.coe_le_coe]
    have hno : ¬ ∃ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t = ⊤ := by
      rintro ⟨i, hi⟩
      exact (h i).ne hi
    simp only [hno, false_or]
    refine forall_congr' fun i ↦ ?_
    rw [← untop_param1_coe (h i), WithTop.coe_le_coe]
    simp [Pi.le_def]
  · have hex : ∃ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t = ⊤ := by
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, eq_top_of_not_lt_top hi⟩
    rw [coordwiseAct_coe_of_not_lt_top cs v₀ t h]
    simp [hex]

private lemma coordwiseAct_sInf_coe (cs : Fin ℓ → Contour 1) (v₀ : ParamPoset ℓ)
    {T : Set ℝ≥0} (hT : T.Nonempty) :
    coordwiseAct cs (v₀ : ExtParamPoset ℓ) (sInf T) =
      sInf ((coordwiseAct cs (v₀ : ExtParamPoset ℓ)) '' T) := by
  apply le_antisymm
  · refine ExtParamPoset.le_sInf_of_forall ?_
    intro _ hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have hst : sInf T ≤ t := csInf_le (OrderBot.bddBelow T) ht
    by_cases h₂ : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤
    · have h₁ : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) (sInf T) < ⊤ := fun i ↦
        lt_of_le_of_lt ((cs i).mono_right _ hst) (h₂ i)
      rw [coordwiseAct_coe_of_lt_top cs v₀ (sInf T) h₁, coe_le_coordwiseAct_iff]
      right
      intro i
      rw [untop_param1_coe (h₁ i)]
      exact (cs i).mono_right _ hst
    · rw [coordwiseAct_coe_of_not_lt_top cs v₀ t h₂]
      exact le_top
  · by_cases hinf : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) (sInf T) < ⊤
    · have hlt_all : ∃ t ∈ T, ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤ := by
        have hex : ∀ i : Fin ℓ, ∃ t ∈ T, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤ := by
          intro i
          by_contra! hall
          have heq := (cs i).apply_sInf (fun _ ↦ v₀ i : ParamPoset 1) hT
          have htop : sInf ((cs i (fun _ ↦ v₀ i : ParamPoset 1)) '' T) = ⊤ :=
            sInf_image_const_top _ fun t ht ↦ eq_top_of_not_lt_top (hall t ht)
          rw [htop] at heq
          exact (hinf i).ne heq
        choose t_of ht_mem ht_lt using hex
        rcases isEmpty_or_nonempty (Fin ℓ) with hemp | _
        · obtain ⟨t₀, ht₀⟩ := hT
          exact ⟨t₀, ht₀, fun i ↦ hemp.elim i⟩
        · let t_min := Finset.univ.inf' Finset.univ_nonempty t_of
          have ht_min_mem : t_min ∈ T := by
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t_of
            change Finset.univ.inf' Finset.univ_nonempty t_of = t_of i₀ at hi₀
            rw [show t_min = t_of i₀ from hi₀]
            exact ht_mem i₀
          exact ⟨t_min, ht_min_mem, fun i ↦ lt_of_le_of_lt
            ((cs i).mono_right _ (Finset.inf'_le t_of (Finset.mem_univ i))) (ht_lt i)⟩
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := hlt_all
      have hval_lt : sInf ((coordwiseAct cs (v₀ : ExtParamPoset ℓ)) '' T) < ⊤ := by
        refine lt_of_le_of_lt (ExtParamPoset.sInf_le_of_mem ⟨t₁, ht₁_mem, rfl⟩) ?_
        rw [coordwiseAct_coe_of_lt_top cs v₀ t₁ ht₁_lt]
        exact WithTop.coe_lt_top _
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hval_lt.ne
      rw [← hu, coordwiseAct_coe_of_lt_top cs v₀ (sInf T) hinf, WithTop.coe_le_coe]
      intro i
      have hi_le : (↑(fun _ : Fin 1 ↦ u i) : ExtParamPoset 1) ≤
          cs i (fun _ ↦ v₀ i : ParamPoset 1) (sInf T) := by
        rw [(cs i).apply_sInf (fun _ ↦ v₀ i : ParamPoset 1) hT]
        refine ExtParamPoset.le_sInf_of_forall ?_
        intro _ hmem
        obtain ⟨t, ht, rfl⟩ := hmem
        rcases le_total t t₁ with h_le | h_ge
        · have ht_ok : ∀ j : Fin ℓ, cs j (fun _ ↦ v₀ j : ParamPoset 1) t < ⊤ := fun j ↦
            lt_of_le_of_lt ((cs j).mono_right _ h_le) (ht₁_lt j)
          have hu_le : (↑u : ExtParamPoset ℓ) ≤
              ↑(fun j : Fin ℓ ↦
                ((cs j (fun _ ↦ v₀ j : ParamPoset 1) t).untop (ht_ok j).ne) 0) := by
            rw [hu, ← coordwiseAct_coe_of_lt_top cs v₀ t ht_ok]
            exact ExtParamPoset.sInf_le_of_mem ⟨t, ht, rfl⟩
          rw [← untop_param1_coe (ht_ok i), WithTop.coe_le_coe]
          intro j; fin_cases j; exact WithTop.coe_le_coe.mp hu_le i
        · have hu_le₁ : (↑u : ExtParamPoset ℓ) ≤
              ↑(fun j : Fin ℓ ↦
                ((cs j (fun _ ↦ v₀ j : ParamPoset 1) t₁).untop (ht₁_lt j).ne) 0) := by
            rw [hu, ← coordwiseAct_coe_of_lt_top cs v₀ t₁ ht₁_lt]
            exact ExtParamPoset.sInf_le_of_mem ⟨t₁, ht₁_mem, rfl⟩
          refine le_trans ?_ ((cs i).mono_right _ h_ge)
          rw [← untop_param1_coe (ht₁_lt i), WithTop.coe_le_coe]
          intro j; fin_cases j; exact WithTop.coe_le_coe.mp hu_le₁ i
      rw [← untop_param1_coe (hinf i), WithTop.coe_le_coe] at hi_le
      exact hi_le 0
    · rw [coordwiseAct_coe_of_not_lt_top cs v₀ (sInf T) hinf]
      exact le_top

/-- Coordinatewise contour built from `ℓ` one-dimensional contours `cs : Fin ℓ → Contour 1`,
sending `⊤` to `⊤` and finite `v` to `⊤` if any coordinate reaches `⊤`, or to the tuple of
coordinatewise values otherwise. -/
noncomputable def coordwise (cs : Fin ℓ → Contour 1) : Contour ℓ :=
  ofInfPreserving
    (coordwiseAct cs)
    (fun v t ↦ by
      induction v using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe v₀ =>
        rw [coe_le_coordwiseAct_iff]
        exact Or.inr fun i ↦ (cs i).le_act (fun _ ↦ v₀ i : ParamPoset 1) t)
    (fun v w hvw s t hst ↦ by
      induction w using WithTop.recTopCoe with
      | top => exact le_top
      | coe w₀ =>
        induction v using WithTop.recTopCoe with
        | top => exact absurd hvw (WithTop.not_top_le_coe w₀)
        | coe v₀ =>
          by_cases hw : ∀ i : Fin ℓ, cs i (fun _ ↦ w₀ i : ParamPoset 1) t < ⊤
          · have hv : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) s < ⊤ := fun i ↦
              lt_of_le_of_lt
                ((cs i).mono (WithTop.coe_le_coe.mpr fun _ ↦ WithTop.coe_le_coe.mp hvw i) hst)
                (hw i)
            rw [coordwiseAct_coe_of_lt_top cs v₀ s hv, coe_le_coordwiseAct_iff]
            right
            intro i
            rw [untop_param1_coe (hv i)]
            exact (cs i).mono
              (WithTop.coe_le_coe.mpr fun _ ↦ WithTop.coe_le_coe.mp hvw i) hst
          · rw [coordwiseAct_coe_of_not_lt_top cs w₀ t hw]
            exact le_top)
    (fun v s t ↦ by
      induction v using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe v₀ =>
        by_cases hst : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) (s + t) < ⊤
        · have hs : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) s < ⊤ := fun i ↦
            lt_of_le_of_lt ((cs i).mono_right _ le_self_add) (hst i)
          let u₀ : ParamPoset ℓ := fun i ↦
            ((cs i (fun _ ↦ v₀ i : ParamPoset 1) s).untop (hs i).ne) 0
          have hu_eq : ∀ i : Fin ℓ,
              (↑(fun _ : Fin 1 ↦ u₀ i) : ExtParamPoset 1) =
                cs i (fun _ ↦ v₀ i : ParamPoset 1) s := fun i ↦
            untop_param1_coe (hs i)
          have hss : ∀ i : Fin ℓ, cs i (fun _ ↦ u₀ i : ParamPoset 1) t < ⊤ := fun i ↦ by
            rw [hu_eq i]
            exact lt_of_le_of_lt ((cs i).act_act_le _ s t) (hst i)
          rw [coordwiseAct_coe_of_lt_top cs v₀ s hs, coordwiseAct_coe_of_lt_top cs u₀ t hss,
            coe_le_coordwiseAct_iff]
          right
          intro i
          rw [untop_param1_coe (hss i), hu_eq i]
          exact (cs i).act_act_le _ s t
        · rw [coordwiseAct_coe_of_not_lt_top cs v₀ (s + t) hst]
          exact le_top)
    (fun v T hT ↦ by
      induction v using WithTop.recTopCoe with
      | top =>
        rw [coordwiseAct_top]
        exact (sInf_image_const_top _ fun _ _ ↦ rfl).symm
      | coe v₀ => exact coordwiseAct_sInf_coe cs v₀ hT)

lemma coordwise_apply_top (cs : Fin ℓ → Contour 1) (t : ℝ≥0) :
    coordwise cs ⊤ t = ⊤ := rfl

lemma coordwise_apply_coe_of_lt_top (cs : Fin ℓ → Contour 1) (v₀ : ParamPoset ℓ) (t : ℝ≥0)
    (h : ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤) :
    coordwise cs (v₀ : ExtParamPoset ℓ) t =
      ↑(fun i : Fin ℓ ↦ ((cs i (fun _ ↦ v₀ i : ParamPoset 1) t).untop (h i).ne) 0) :=
  coordwiseAct_coe_of_lt_top cs v₀ t h

lemma coordwise_apply_coe_of_not_lt_top (cs : Fin ℓ → Contour 1) (v₀ : ParamPoset ℓ) (t : ℝ≥0)
    (h : ¬ ∀ i : Fin ℓ, cs i (fun _ ↦ v₀ i : ParamPoset 1) t < ⊤) :
    coordwise cs (v₀ : ExtParamPoset ℓ) t = ⊤ :=
  coordwiseAct_coe_of_not_lt_top cs v₀ t h

end Contour

private lemma coupled_sInf_coe (v₀ : ParamPoset 2) {T : Set ℝ≥0} (hT : T.Nonempty) :
    WithTop.map (fun w ↦ ![w 0 + sInf T, w 1 + w 0 * sInf T + sInf T ^ 2 / 2])
      (v₀ : ExtParamPoset 2) =
      sInf ((fun t ↦ WithTop.map (fun w ↦ ![w 0 + t, w 1 + w 0 * t + t ^ 2 / 2])
        (v₀ : ExtParamPoset 2)) '' T) := by
  let g : ℝ≥0 → ParamPoset 2 := fun t ↦ ![v₀ 0 + t, v₀ 1 + v₀ 0 * t + t ^ 2 / 2]
  have himg : ((fun t ↦ (WithTop.map (fun w ↦ ![w 0 + t, w 1 + w 0 * t + t ^ 2 / 2])
      (v₀ : ExtParamPoset 2))) '' T) = (↑) '' (g '' T) := by ext x; simp [g]
  rw [WithTop.map_coe, himg, ← ExtParamPoset.coe_sInf_of_nonempty (hT.image g), WithTop.coe_inj]
  apply le_antisymm
  · refine le_csInf (hT.image g) fun _ hmem ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hmem
    have hle : sInf T ≤ t := csInf_le (OrderBot.bddBelow T) ht
    intro i; fin_cases i
    · exact add_le_add_right hle (v₀ 0)
    · simp only [g, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; gcongr
  · intro i
    by_contra! hlt
    set d := sInf T
    fin_cases i
    · set u := (sInf (g '' T)) 0
      let ε : ℝ≥0 := u - (v₀ 0 + d)
      obtain ⟨t, htT, htd⟩ := exists_lt_of_csInf_lt hT (lt_add_of_pos_right d (tsub_pos_of_lt hlt))
      have hgt_le : u ≤ v₀ 0 + t := (csInf_le (OrderBot.bddBelow (g '' T)) ⟨t, htT, rfl⟩) 0
      have hlt' : v₀ 0 + t < u := calc
        v₀ 0 + t < v₀ 0 + (d + ε) := add_lt_add_right htd (v₀ 0)
        _ = (v₀ 0 + d) + ε := by ac_rfl
        _ = u := add_tsub_cancel_of_le (le_of_lt hlt)
      exact not_lt_of_ge hgt_le hlt'
    · set u := (sInf (g '' T)) 1
      let Δ : ℝ := (u : ℝ) - (v₀ 1 + v₀ 0 * d + d ^ 2 / 2 : ℝ≥0)
      have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      let M : ℝ := (v₀ 0 : ℝ) + (d : ℝ) + 1
      have hM : 0 < M := by positivity
      let δr : ℝ := min 1 (Δ / (2 * M))
      have hδr : 0 < δr := lt_min zero_lt_one (div_pos hΔ (by positivity))
      let δn : ℝ≥0 := ⟨δr, hδr.le⟩
      have hδn : (0 : ℝ≥0) < δn := NNReal.coe_lt_coe.mp hδr
      obtain ⟨t, htT, htd⟩ := exists_lt_of_csInf_lt hT (lt_add_of_pos_right d hδn)
      let η : ℝ≥0 := t - d
      have ht_eq : t = d + η := (add_tsub_cancel_of_le (csInf_le (OrderBot.bddBelow T) htT)).symm
      have hη_lt : (η : ℝ) < δr :=
        NNReal.coe_lt_coe.mpr (lt_of_add_lt_add_left (ht_eq ▸ htd : d + η < d + δn))
      have hη_le_one : (η : ℝ) ≤ 1 := hη_lt.le.trans (min_le_left _ _)
      have hgt_le : (u : ℝ) ≤ (g t 1 : ℝ≥0) :=
        NNReal.coe_le_coe.mpr ((csInf_le (OrderBot.bddBelow (g '' T)) ⟨t, htT, rfl⟩) 1)
      have hexpand : ((g t 1 : ℝ≥0) : ℝ) - (v₀ 1 + v₀ 0 * d + d ^ 2 / 2 : ℝ≥0) =
          (η : ℝ) * ((v₀ 0 : ℝ) + (d : ℝ) + (η : ℝ) / 2) := by
        simp only [g, ht_eq, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
      have hdiff : ((g t 1 : ℝ≥0) : ℝ) - (v₀ 1 + v₀ 0 * d + d ^ 2 / 2 : ℝ≥0) < Δ := by
        rw [hexpand]
        calc (η : ℝ) * ((v₀ 0 : ℝ) + (d : ℝ) + (η : ℝ) / 2) ≤ (η : ℝ) * M :=
            mul_le_mul_of_nonneg_left (by simp only [M]; linarith) η.coe_nonneg
          _ < δr * M := mul_lt_mul_of_pos_right hη_lt hM
          _ ≤ (Δ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
          _ = Δ / 2 := by field_simp
          _ < Δ := half_lt_self hΔ
      linarith

/-- The coupled two-parameter contour:
`v * t = (v₁ + t, v₂ + v₁ * t + t² / 2)` for finite `v = (v₁, v₂) ∈ [0, ∞)²`, and `⊤` for
`v = ⊤`. -/
noncomputable def coupledContour : Contour 2 :=
  Contour.ofInfPreserving
    (fun v t ↦ v.map fun v₀ ↦ ![v₀ 0 + t, v₀ 1 + v₀ 0 * t + t ^ 2 / 2])
    (fun v t ↦ by
      induction v using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe v₀ =>
        rw [WithTop.map_coe, WithTop.coe_le_coe]; intro i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, add_assoc]
          exact le_self_add)
    (fun v w hvw s t hst ↦ by
      induction w using WithTop.recTopCoe with
      | top => exact le_top
      | coe w₀ =>
        induction v using WithTop.recTopCoe with
        | top => exact absurd hvw (WithTop.not_top_le_coe w₀)
        | coe v₀ =>
          have hvw' := WithTop.coe_le_coe.mp hvw
          rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]; intro i; fin_cases i
          · exact add_le_add (hvw' 0) hst
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            gcongr; exacts [hvw' 1, hvw' 0])
    (fun v s t ↦ by
      induction v using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe v₀ =>
        rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
        intro i; fin_cases i
        · simp [add_assoc]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          apply le_of_eq; ext; push_cast; ring)
    (fun v T hT ↦ by
      induction v using WithTop.recTopCoe with
      | top =>
        dsimp only; rw [WithTop.map_top]
        exact (Contour.sInf_image_const_top _ fun _ _ ↦ rfl).symm
      | coe v₀ => exact coupled_sInf_coe v₀ hT)

lemma coupledContour_apply_top (t : ℝ≥0) : coupledContour ⊤ t = ⊤ := rfl

@[simp]
lemma coupledContour_apply_coe (v : ParamPoset 2) (t : ℝ≥0) :
    coupledContour (v : ExtParamPoset 2) t =
      ↑(![v 0 + t, v 1 + v 0 * t + t ^ 2 / 2] : ParamPoset 2) := rfl

end Papers.arxiv_2608_14915.Persistence
