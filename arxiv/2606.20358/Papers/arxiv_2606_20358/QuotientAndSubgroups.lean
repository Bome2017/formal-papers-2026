module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Kenneth W. Shum, "Formalizing
   Extended Complex Numbers, Mobius Transformations, and Cross Ratio in Lean 4",
   arXiv:2606.20358, https://arxiv.org/abs/2606.20358. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import «Papers».arxiv_2606_20358.LinearFracTrans

/-!
# Quotient Group `Quotient lftsetoid`, `PGL(2, ℂ)` / `PSL(2, ℂ)` Isomorphisms, and `S₄` Subgroup

This module formalizes Section 4.3 (and the $S_4$ subgroup construction announced in Sections 1
and 7) of Yan and Shum (`arXiv:2606.20358`):

* Proportionality of coefficient quadruples (`Proportional`) and its equivalence with functional
  equality (`funEq_iff_proportional`).
* The setoid `lftsetoid`, well-definedness of multiplication and inversion modulo proportionality
  (`proportional_mul`, `proportional_inv`), the quotient operations (`quotMul`, `quotInv`,
  `quotOne`), the group instance `Group (Quotient lftsetoid)`, and the faithful group action
  `MulAction (Quotient lftsetoid) EComplex`.
* Canonical group isomorphisms `quotientEquivPGL : Quotient lftsetoid ≃* PGL(2, ℂ)` and
  `pslEquivQuotient : PSL(2, ℂ) ≃* Quotient lftsetoid` intertwining the Möbius actions on
  `OnePoint ℂ`.
* An explicit realization of the symmetric group $S_4$ (`Equiv.Perm (Fin 4)`) as a subgroup of
  `Quotient lftsetoid` via the octahedral subgroup (`s4ToQuotient`, `s4ToQuotient_injective`).

## Main declarations

* `Papers.arxiv_2606_20358.LinearFracTrans.Proportional` — nonzero scalar proportionality of two
  `LinearFracTrans` coefficient quadruples.
* `Papers.arxiv_2606_20358.LinearFracTrans.funEq_iff_proportional` —
  `FunEq f₁ f₂ ↔ Proportional f₁ f₂`.
* `Papers.arxiv_2606_20358.LinearFracTrans.lftsetoid`, `quotMul`, `quotInv`, `quotOne`, and
  `Group (Quotient lftsetoid)` — the projective Möbius group.
* `Papers.arxiv_2606_20358.LinearFracTrans.quotientEquivPGL` and `pslEquivQuotient` — group
  isomorphisms with `PGL(2, ℂ)` and `PSL(2, ℂ)`.
* `Papers.arxiv_2606_20358.LinearFracTrans.s4ToQuotient` and `s4ToQuotient_injective` — embedding
  of $S_4$ into `Quotient lftsetoid`.

## Source correspondence

* Section 1 (line 174) & Section 7 (line 722): subgroup isomorphic to $S_4$.
* Section 4.3 (`Proportional`, `funEq_iff_proportional`, `lftEquiv`, `lftsetoid`, `quotMul`,
  `quotInv`, `quotOne`, `Group (Quotient lftsetoid)`, identification with
  $\mathrm{GL}(2, \mathbb{C})/\mathbb{C}^\times = \mathrm{PGL}(2, \mathbb{C}) \cong
  \mathrm{PSL}(2, \mathbb{C})$).
-/

@[expose] public section

namespace Papers.arxiv_2606_20358

open scoped EComplex MatrixGroups
open Matrix

namespace LinearFracTrans

/-! ### Proportionality and functional equality -/

/-- Two linear fractional transformations are proportional if the coefficients of the second are
obtained from those of the first by multiplying by a common nonzero scalar $k \in \mathbb{C}$. -/
def Proportional (f₁ f₂ : LinearFracTrans) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧
    f₂.a = k * f₁.a ∧
    f₂.b = k * f₁.b ∧
    f₂.c = k * f₁.c ∧
    f₂.d = k * f₁.d

/-- Proportional transformations have scalar-multiple `GL (Fin 2) ℂ` representatives. -/
theorem proportional_iff_toGL_exists_scalar (f₁ f₂ : LinearFracTrans) :
    Proportional f₁ f₂ ↔
      ∃ u : ℂˣ, GeneralLinearGroup.scalar (Fin 2) u * toGL f₁ = toGL f₂ := by
  constructor
  · rintro ⟨k, hk, ha, hb, hc, hd⟩
    refine ⟨Units.mk0 k hk, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, toGL, ha, hb, hc, hd]
  · rintro ⟨u, hu⟩
    have hm : ∀ i j,
        ((GeneralLinearGroup.scalar (Fin 2) u * toGL f₁ : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) i j =
        (toGL f₂ : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      fun i j ↦ congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) i j) hu
    refine ⟨(u : ℂ), u.ne_zero, ?_, ?_, ?_, ?_⟩
    · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, toGL] using (hm 0 0).symm
    · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, toGL] using (hm 0 1).symm
    · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, toGL] using (hm 1 0).symm
    · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, toGL] using (hm 1 1).symm

/-- Two linear fractional transformations agree pointwise on `EComplex` if and only if their
coefficient matrices are proportional. -/
theorem funEq_iff_proportional (f₁ f₂ : LinearFracTrans) :
    FunEq f₁ f₂ ↔ Proportional f₁ f₂ := by
  rw [proportional_iff_toGL_exists_scalar]
  have hact : FunEq f₁ f₂ ↔
      ∀ x : OnePoint ℂ, (toGL f₂⁻¹ * toGL f₁) • x = x := by
    constructor
    · intro h x
      rw [map_inv, mul_smul, inv_smul_eq_iff, toGL_smul, toGL_smul]
      exact h x
    · intro h x
      let z : OnePoint ℂ := x
      have hx : (toGL f₂⁻¹ * toGL f₁) • z = z := h z
      rw [map_inv, mul_smul, inv_smul_eq_iff, toGL_smul, toGL_smul] at hx
      exact hx
  rw [hact]
  constructor
  · intro hfix
    have hcenter := TauCeti.mem_center_of_smul_zero_one_infty_eq_self
      (hfix _) (hfix _) (hfix _)
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hcenter
    obtain ⟨u, hu⟩ := hcenter
    refine ⟨u⁻¹, ?_⟩
    have hu2 : toGL f₂ * GeneralLinearGroup.scalar (Fin 2) u = toGL f₁ := by
      rw [hu, map_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    have hcomm2 : GeneralLinearGroup.scalar (Fin 2) u⁻¹ * toGL f₂ =
        toGL f₂ * GeneralLinearGroup.scalar (Fin 2) u⁻¹ :=
      (Submonoid.mem_center_iff.mp
        (Matrix.GeneralLinearGroup.center_eq_range_scalar.ge ⟨u⁻¹, rfl⟩) (toGL f₂)).symm
    rw [← hu2, ← mul_assoc, hcomm2, mul_assoc, ← map_mul, _root_.inv_mul_cancel, map_one, mul_one]
  · rintro ⟨u, hu⟩ x
    have hcomm : toGL f₁ * (GeneralLinearGroup.scalar (Fin 2) u)⁻¹ =
        (GeneralLinearGroup.scalar (Fin 2) u)⁻¹ * toGL f₁ :=
      Submonoid.mem_center_iff.mp
        (Matrix.GeneralLinearGroup.center_eq_range_scalar.ge ⟨u⁻¹, rfl⟩) (toGL f₁)
    have hinv : (toGL f₂)⁻¹ * toGL f₁ = GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
      rw [← hu, _root_.mul_inv_rev, mul_assoc (toGL f₁)⁻¹, ← hcomm,
        ← mul_assoc, _root_.inv_mul_cancel, one_mul, ← map_inv]
    rw [map_inv, hinv, TauCeti.scalar_smul_onePoint_eq_self]

/-! ### Equivalence relation and quotient group -/

/-- Equivalence of linear fractional transformations by scalar proportionality. -/
def lftEquiv : LinearFracTrans → LinearFracTrans → Prop :=
  Proportional

/-- Proportionality is reflexive. -/
theorem lftproportional_refl (f : LinearFracTrans) : lftEquiv f f :=
  ⟨1, one_ne_zero, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩

/-- Proportionality is symmetric. -/
theorem lftproportional_symm {f₁ f₂ : LinearFracTrans} (h : lftEquiv f₁ f₂) : lftEquiv f₂ f₁ := by
  obtain ⟨k, hk, ha, hb, hc, hd⟩ := h
  refine ⟨k⁻¹, inv_ne_zero hk, ?_, ?_, ?_, ?_⟩
  · rw [ha, inv_mul_cancel_left₀ hk]
  · rw [hb, inv_mul_cancel_left₀ hk]
  · rw [hc, inv_mul_cancel_left₀ hk]
  · rw [hd, inv_mul_cancel_left₀ hk]

/-- Proportionality is transitive. -/
theorem lftproportional_trans {f₁ f₂ f₃ : LinearFracTrans}
    (h₁₂ : lftEquiv f₁ f₂) (h₂₃ : lftEquiv f₂ f₃) : lftEquiv f₁ f₃ := by
  obtain ⟨k₁, hk₁, ha₁, hb₁, hc₁, hd₁⟩ := h₁₂
  obtain ⟨k₂, hk₂, ha₂, hb₂, hc₂, hd₂⟩ := h₂₃
  refine ⟨k₂ * k₁, mul_ne_zero hk₂ hk₁, ?_, ?_, ?_, ?_⟩
  · rw [ha₂, ha₁, mul_assoc]
  · rw [hb₂, hb₁, mul_assoc]
  · rw [hc₂, hc₁, mul_assoc]
  · rw [hd₂, hd₁, mul_assoc]

/-- Setoid on `LinearFracTrans` given by scalar proportionality. -/
def lftsetoid : Setoid LinearFracTrans where
  r := lftEquiv
  iseqv :=
    { refl := lftproportional_refl
      symm := lftproportional_symm
      trans := lftproportional_trans }

/-- Composition respects scalar proportionality. -/
theorem proportional_mul {f₁ f₂ g₁ g₂ : LinearFracTrans}
    (hf : lftEquiv f₁ f₂) (hg : lftEquiv g₁ g₂) :
    lftEquiv (comp f₁ g₁) (comp f₂ g₂) := by
  obtain ⟨k₁, hk₁, ha₁, hb₁, hc₁, hd₁⟩ := hf
  obtain ⟨k₂, hk₂, ha₂, hb₂, hc₂, hd₂⟩ := hg
  refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, ?_, ?_, ?_, ?_⟩
  · simp only [comp, ha₁, hb₁, ha₂, hc₂]; ring
  · simp only [comp, ha₁, hb₁, hb₂, hd₂]; ring
  · simp only [comp, hc₁, hd₁, ha₂, hc₂]; ring
  · simp only [comp, hc₁, hd₁, hb₂, hd₂]; ring

/-- Inversion respects scalar proportionality. -/
theorem proportional_inv {f₁ f₂ : LinearFracTrans} (hf : lftEquiv f₁ f₂) :
    lftEquiv (inv f₁) (inv f₂) := by
  obtain ⟨k, hk, ha, hb, hc, hd⟩ := hf
  have hdet : f₂.det = k ^ 2 * f₁.det := by
    simp only [det, ha, hb, hc, hd]
    ring
  refine ⟨k⁻¹, inv_ne_zero hk, ?_, ?_, ?_, ?_⟩
  · simp only [inv, hd, hdet]
    field_simp [hk, f₁.det_ne_zero]
  · simp only [inv, hb, hdet]
    field_simp [hk, f₁.det_ne_zero]
  · simp only [inv, hc, hdet]
    field_simp [hk, f₁.det_ne_zero]
  · simp only [inv, ha, hdet]
    field_simp [hk, f₁.det_ne_zero]

/-- Multiplication on the quotient `Quotient lftsetoid`. -/
def quotMul : Quotient lftsetoid → Quotient lftsetoid → Quotient lftsetoid :=
  Quotient.map₂ comp (fun _ _ hf _ _ hg ↦ proportional_mul hf hg)

/-- Inversion on the quotient `Quotient lftsetoid`. -/
noncomputable def quotInv : Quotient lftsetoid → Quotient lftsetoid :=
  Quotient.map inv (fun _ _ hf ↦ proportional_inv hf)

/-- Identity element of `Quotient lftsetoid`. -/
def quotOne : Quotient lftsetoid :=
  Quotient.mk lftsetoid LinearFracTrans.id

noncomputable instance : Group (Quotient lftsetoid) where
  mul := quotMul
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | h f =>
    induction b using Quotient.inductionOn with | h g =>
    induction c using Quotient.inductionOn with | h h =>
    exact congrArg (Quotient.mk lftsetoid) (lft_mul_assoc f g h)
  one := quotOne
  one_mul a := by
    induction a using Quotient.inductionOn with | h f =>
    exact congrArg (Quotient.mk lftsetoid) (lft_one_mul f)
  mul_one a := by
    induction a using Quotient.inductionOn with | h f =>
    exact congrArg (Quotient.mk lftsetoid) (lft_mul_one f)
  inv := quotInv
  inv_mul_cancel a := by
    induction a using Quotient.inductionOn with | h f =>
    exact congrArg (Quotient.mk lftsetoid) (lft_mul_left_inv f)

/-- Evaluation of a projective Möbius class on `EComplex`. -/
noncomputable def quotApply : Quotient lftsetoid → EComplex → EComplex :=
  Quotient.lift apply (fun f₁ f₂ h ↦ funext ((funEq_iff_proportional f₁ f₂).mpr h))

noncomputable instance : SMul (Quotient lftsetoid) EComplex where
  smul := quotApply

noncomputable instance : MulAction (Quotient lftsetoid) EComplex where
  one_smul z := id_apply z
  mul_smul q₁ q₂ z := by
    induction q₁ using Quotient.inductionOn with | h f =>
    induction q₂ using Quotient.inductionOn with | h g =>
    exact comp_equivalent z f g

@[simp]
theorem quotMk_smul (f : LinearFracTrans) (z : EComplex) :
    (Quotient.mk lftsetoid f : Quotient lftsetoid) • z = f z := rfl

instance : FaithfulSMul (Quotient lftsetoid) EComplex where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using Quotient.inductionOn with | h f₁ =>
    induction q₂ using Quotient.inductionOn with | h f₂ =>
    exact Quotient.sound ((funEq_iff_proportional f₁ f₂).mp h)

/-! ### Identification with `PGL(2, ℂ)` and `PSL(2, ℂ)` -/

/-- Auxiliary homomorphism from `Quotient lftsetoid` to `PGL(2, ℂ)`. -/
noncomputable def quotientToPGLHom : Quotient lftsetoid →* PGL(2, ℂ) where
  toFun := Quotient.lift (fun f ↦ ProjGenLinGroup.mk (toGL f)) (fun f₁ f₂ h ↦ by
    obtain ⟨u, hu⟩ := (proportional_iff_toGL_exists_scalar f₁ f₂).mp h
    rw [← hu, map_mul, ProjGenLinGroup.mk_eq_one.mpr
      (Matrix.GeneralLinearGroup.center_eq_range_scalar.ge ⟨u, rfl⟩), one_mul])
  map_one' := congrArg ProjGenLinGroup.mk (map_one toGL)
  map_mul' q₁ q₂ := by
    induction q₁ using Quotient.inductionOn with | h f =>
    induction q₂ using Quotient.inductionOn with | h g =>
    exact congrArg ProjGenLinGroup.mk (map_mul toGL f g)

/-- Canonical group isomorphism `Quotient lftsetoid ≃* PGL(2, ℂ)` realizing the quotient of
`LinearFracTrans` modulo scalar proportionality as the projective general linear group. -/
noncomputable def quotientEquivPGL : Quotient lftsetoid ≃* PGL(2, ℂ) :=
  MulEquiv.ofBijective quotientToPGLHom
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | h f₁ =>
      induction q₂ using Quotient.inductionOn with | h f₂ =>
      have h' : ProjGenLinGroup.mk (toGL f₁) = ProjGenLinGroup.mk (toGL f₂) := h
      apply Quotient.sound
      change Proportional f₁ f₂
      rw [proportional_iff_toGL_exists_scalar]
      have h1 : ProjGenLinGroup.mk (toGL f₂ * toGL f₁⁻¹) = 1 := by
        rw [map_inv, map_mul, map_inv, h', mul_inv_cancel]
      rw [ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar,
        MonoidHom.mem_range] at h1
      obtain ⟨u, hu⟩ := h1
      refine ⟨u, ?_⟩
      rw [hu, mul_assoc, ← map_mul, _root_.inv_mul_cancel, map_one, mul_one],
     fun p ↦ by
      obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective p
      refine ⟨Quotient.mk lftsetoid (toGL.symm g), ?_⟩
      change ProjGenLinGroup.mk (toGL (toGL.symm g)) = ProjGenLinGroup.mk g
      rw [MulEquiv.apply_symm_apply]⟩

/-- `quotApply q z` coincides with the scalar action `q • z` on `EComplex`. -/
@[simp]
theorem quotApply_eq_smul (q : Quotient lftsetoid) (z : EComplex) :
    quotApply q z = q • z := rfl

/-- The isomorphism `quotientEquivPGL` intertwines the actions on `OnePoint ℂ`. -/
theorem quotientEquivPGL_smul (q : Quotient lftsetoid) (z : OnePoint ℂ) :
    quotientEquivPGL q • z = quotApply q z := by
  induction q using Quotient.inductionOn with | h f =>
  change ProjGenLinGroup.mk (toGL f) • z = f z
  rw [OnePoint.pglMk_smul, toGL_smul]

/-- Canonical group isomorphism `PSL(2, ℂ) ≃* Quotient lftsetoid`, using the surjectivity of
`PSL(2, ℂ) → PGL(2, ℂ)` over the algebraically closed field `ℂ`. -/
noncomputable def pslEquivQuotient : PSL(2, ℂ) ≃* Quotient lftsetoid :=
  (MulEquiv.ofBijective ProjectiveSpecialLinearGroup.toPGL
    ⟨ProjectiveSpecialLinearGroup.toPGL_injective,
      ProjectiveSpecialLinearGroup.toPGL_surj_of_roots fun r ↦ by
        obtain ⟨k, hk⟩ :=
          IsAlgClosed.exists_pow_nat_eq (r : ℂ) (by decide : 0 < Fintype.card (Fin 2))
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide : Fintype.card (Fin 2) ≠ 0)] at hk
          exact r.ne_zero hk.symm
        exact ⟨Units.mk0 k hk0, Units.ext hk⟩⟩).trans
    quotientEquivPGL.symm

/-- The isomorphism `pslEquivQuotient` intertwines the actions on `OnePoint ℂ`. -/
theorem pslEquivQuotient_smul (g : PSL(2, ℂ)) (z : OnePoint ℂ) :
    quotApply (pslEquivQuotient g) z = g • z := by
  rw [← quotientEquivPGL_smul, pslEquivQuotient, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact ProjectiveSpecialLinearGroup.toPGL_smul g z

/-! ### Realization of `S₄` as a subgroup of the Möbius group -/

/-- Octahedral involution $z \mapsto 1/z$. -/
def octaA : LinearFracTrans where
  a := 0; b := 1; c := 1; d := 0
  determinant_ne_zero := by norm_num

/-- Octahedral involution $z \mapsto -z$. -/
def octaB : LinearFracTrans where
  a := 1; b := 0; c := 0; d := -1
  determinant_ne_zero := by norm_num

/-- Octahedral involution $z \mapsto -1/z$. -/
def octaAB : LinearFracTrans where
  a := 0; b := -1; c := 1; d := 0
  determinant_ne_zero := by norm_num

/-- Octahedral order-3 rotation $z \mapsto (z + i)/(z - i)$. -/
def octaR : LinearFracTrans where
  a := 1; b := Complex.I; c := 1; d := -Complex.I
  determinant_ne_zero := by
    have : (1 : ℂ) * -Complex.I - Complex.I * 1 = -(2 * Complex.I) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- Octahedral order-2 generator $z \mapsto (-z + 1)/(z + 1)$. -/
def octaS0 : LinearFracTrans where
  a := -1; b := 1; c := 1; d := 1
  determinant_ne_zero := by norm_num

/-- Klein four-subgroup representatives in `LinearFracTrans`. -/
def v4Mat : Fin 4 → LinearFracTrans
  | 0 => LinearFracTrans.id
  | 1 => octaB
  | 2 => octaA
  | 3 => octaAB

/-- Symmetric group $S_3$ representatives normalizing `v4Mat` in `LinearFracTrans`. -/
def s3Mat : Fin 6 → LinearFracTrans
  | 0 => LinearFracTrans.id
  | 1 => octaR
  | 2 => comp octaR octaR
  | 3 => octaS0
  | 4 => comp octaS0 octaR
  | 5 => comp octaS0 (comp octaR octaR)

/-- Normal Klein four-subgroup $V_4 \triangleleft S_4$. -/
def v4Perm : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2

/-- Point stabilizer $\mathrm{Stab}_{S_4}(0) \cong S_3$. -/
def s3Perm : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 2 => Equiv.swap 2 3 * Equiv.swap 1 2
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 2 3
  | 5 => Equiv.swap 1 3

/-- Semidirect-product coordinates in `Fin 4 × Fin 6` for a permutation in `Equiv.Perm (Fin 4)`. -/
def permToPair (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 6 :=
  let v : Fin 4 :=
    if σ 0 = 0 then 0 else if σ 0 = 1 then 1 else if σ 0 = 2 then 2 else 3
  let τ : Equiv.Perm (Fin 4) := (v4Perm v)⁻¹ * σ
  let s : Fin 6 :=
    if τ 1 = 1 ∧ τ 2 = 2 then 0
    else if τ 1 = 2 ∧ τ 2 = 3 then 1
    else if τ 1 = 3 ∧ τ 2 = 1 then 2
    else if τ 1 = 2 ∧ τ 2 = 1 then 3
    else if τ 1 = 1 ∧ τ 2 = 3 then 4
    else 5
  (v, s)

private theorem perm_eq_v4Perm_mul_s3Perm (σ : Equiv.Perm (Fin 4)) :
    v4Perm (permToPair σ).1 * s3Perm (permToPair σ).2 = σ := by
  decide +revert

private def v4MulIdx (i j : Fin 4) : Fin 4 :=
  (permToPair (v4Perm i * v4Perm j)).1

private def s3MulIdx (i j : Fin 6) : Fin 6 :=
  (permToPair (s3Perm i * s3Perm j)).2

private def conjIdx (s : Fin 6) (v : Fin 4) : Fin 4 :=
  (permToPair (s3Perm s * v4Perm v * (s3Perm s)⁻¹)).1

private theorem pair_mul_formula (p q : Fin 4 × Fin 6) :
    permToPair ((v4Perm p.1 * s3Perm p.2) * (v4Perm q.1 * s3Perm q.2)) =
      (v4MulIdx p.1 (conjIdx p.2 q.1), s3MulIdx p.2 q.2) := by
  decide +revert

private theorem proportional_of_cross_eq {f₁ f₂ : LinearFracTrans}
    (hab : f₂.a * f₁.b = f₁.a * f₂.b)
    (hac : f₂.a * f₁.c = f₁.a * f₂.c)
    (had : f₂.a * f₁.d = f₁.a * f₂.d)
    (hbc : f₂.b * f₁.c = f₁.b * f₂.c)
    (hbd : f₂.b * f₁.d = f₁.b * f₂.d) :
    Proportional f₁ f₂ := by
  by_cases ha : f₁.a ≠ 0
  · have ha2 : f₂.a ≠ 0 := by
      intro ha2
      have hb2 : f₂.b = 0 := by
        have h : f₁.a * f₂.b = 0 := by simpa [ha2] using hab.symm
        exact (mul_eq_zero.mp h).resolve_left ha
      have hc2 : f₂.c = 0 := by
        have h : f₁.a * f₂.c = 0 := by simpa [ha2] using hac.symm
        exact (mul_eq_zero.mp h).resolve_left ha
      apply f₂.determinant_ne_zero
      simp [ha2, hb2, hc2]
    refine ⟨f₂.a / f₁.a, div_ne_zero ha2 ha, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ ha]
    · rw [div_mul_eq_mul_div, hab, mul_div_cancel_left₀ _ ha]
    · rw [div_mul_eq_mul_div, hac, mul_div_cancel_left₀ _ ha]
    · rw [div_mul_eq_mul_div, had, mul_div_cancel_left₀ _ ha]
  · rw [not_ne_iff] at ha
    have hb : f₁.b ≠ 0 := by
      intro hb
      apply f₁.determinant_ne_zero
      simp [ha, hb]
    have hb2 : f₂.b ≠ 0 := by
      intro hb2
      have ha2 : f₂.a = 0 := by
        have h : f₂.a * f₁.b = 0 := by simpa [hb2] using hab
        exact (mul_eq_zero.mp h).resolve_right hb
      have hd2 : f₂.d = 0 := by
        have h : f₁.b * f₂.d = 0 := by simpa [hb2] using hbd.symm
        exact (mul_eq_zero.mp h).resolve_left hb
      apply f₂.determinant_ne_zero
      simp [ha2, hb2, hd2]
    refine ⟨f₂.b / f₁.b, div_ne_zero hb2 hb, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, mul_comm f₂.b f₁.a, ← hab, mul_div_cancel_right₀ _ hb]
    · rw [div_mul_cancel₀ _ hb]
    · rw [div_mul_eq_mul_div, hbc, mul_div_cancel_left₀ _ hb]
    · rw [div_mul_eq_mul_div, hbd, mul_div_cancel_left₀ _ hb]

private theorem v4Mat_mul (i j : Fin 4) :
    lftEquiv (comp (v4Mat i) (v4Mat j)) (v4Mat (v4MulIdx i j)) := by
  fin_cases i <;> fin_cases j <;>
    (apply proportional_of_cross_eq <;>
      (first | rw [show v4MulIdx _ _ = 0 by decide] | rw [show v4MulIdx _ _ = 1 by decide]
             | rw [show v4MulIdx _ _ = 2 by decide] | rw [show v4MulIdx _ _ = 3 by decide]) <;>
      dsimp only [v4Mat, octaA, octaB, octaAB, comp, LinearFracTrans.id] <;>
      ring)

private theorem s3Mat_mul (i j : Fin 6) :
    lftEquiv (comp (s3Mat i) (s3Mat j)) (s3Mat (s3MulIdx i j)) := by
  fin_cases i <;> fin_cases j <;>
    (apply proportional_of_cross_eq <;>
      ((first | rw [show s3MulIdx _ _ = 0 by decide] | rw [show s3MulIdx _ _ = 1 by decide]
              | rw [show s3MulIdx _ _ = 2 by decide] | rw [show s3MulIdx _ _ = 3 by decide]
              | rw [show s3MulIdx _ _ = 4 by decide] | rw [show s3MulIdx _ _ = 5 by decide]);
       apply Complex.ext <;>
         dsimp only [s3Mat, octaR, octaS0, comp, LinearFracTrans.id] <;>
         norm_num))

private theorem s3Mat_v4Mat_conj (s : Fin 6) (v : Fin 4) :
    lftEquiv (comp (s3Mat s) (v4Mat v)) (comp (v4Mat (conjIdx s v)) (s3Mat s)) := by
  fin_cases s <;> fin_cases v <;>
    (apply proportional_of_cross_eq <;>
      ((first | rw [show conjIdx _ _ = 0 by decide] | rw [show conjIdx _ _ = 1 by decide]
              | rw [show conjIdx _ _ = 2 by decide] | rw [show conjIdx _ _ = 3 by decide]);
       apply Complex.ext <;>
         dsimp only [v4Mat, s3Mat, octaA, octaB, octaAB, octaR, octaS0, comp,
           LinearFracTrans.id] <;>
         norm_num))

private theorem octa_not_id (p : Fin 4 × Fin 6) (hp : p ≠ (0, 0)) :
    ¬ lftEquiv (comp (v4Mat p.1) (s3Mat p.2)) LinearFracTrans.id := by
  rcases p with ⟨v, s⟩
  fin_cases v <;> fin_cases s <;>
    (first
      | exact absurd rfl hp
      | rintro ⟨k, hk, ha, hb, hc, hd⟩
        have hre_a := congrArg Complex.re ha
        have him_a := congrArg Complex.im ha
        have hre_b := congrArg Complex.re hb
        have him_b := congrArg Complex.im hb
        have hre_c := congrArg Complex.re hc
        have him_c := congrArg Complex.im hc
        have hre_d := congrArg Complex.re hd
        have him_d := congrArg Complex.im hd
        simp [v4Mat, s3Mat, octaA, octaB, octaAB, octaR, octaS0, comp, LinearFracTrans.id]
          at hre_a him_a hre_b him_b hre_c him_c hre_d him_d
        (first | done | linarith))

/-- Group homomorphism embedding the symmetric group $S_4$ (`Equiv.Perm (Fin 4)`) into the
projective Möbius group `Quotient lftsetoid` as the octahedral subgroup. -/
noncomputable def s4ToQuotient : Equiv.Perm (Fin 4) →* Quotient lftsetoid where
  toFun σ :=
    let p := permToPair σ
    Quotient.mk lftsetoid (comp (v4Mat p.1) (s3Mat p.2))
  map_one' := by
    dsimp only
    have h0 : permToPair (1 : Equiv.Perm (Fin 4)) = (0, 0) := by decide
    rw [h0]
    dsimp only
    have hid : comp (v4Mat 0) (s3Mat 0) = LinearFracTrans.id := by
      ext <;> simp [v4Mat, s3Mat, comp, LinearFracTrans.id]
    rw [hid]
    rfl
  map_mul' σ τ := by
    dsimp only
    change Quotient.mk lftsetoid
        (comp (v4Mat (permToPair (σ * τ)).1) (s3Mat (permToPair (σ * τ)).2)) =
      Quotient.mk lftsetoid
        (comp (comp (v4Mat (permToPair σ).1) (s3Mat (permToPair σ).2))
          (comp (v4Mat (permToPair τ).1) (s3Mat (permToPair τ).2)))
    apply Quotient.sound
    apply lftproportional_symm
    have hprod : σ * τ =
        (v4Perm (permToPair σ).1 * s3Perm (permToPair σ).2) *
          (v4Perm (permToPair τ).1 * s3Perm (permToPair τ).2) := by
      rw [perm_eq_v4Perm_mul_s3Perm σ, perm_eq_v4Perm_mul_s3Perm τ]
    rw [hprod, pair_mul_formula (permToPair σ) (permToPair τ)]
    set v1 := (permToPair σ).1
    set s1 := (permToPair σ).2
    set v2 := (permToPair τ).1
    set s2 := (permToPair τ).2
    have h1 : lftEquiv
        (comp (comp (v4Mat v1) (s3Mat s1)) (comp (v4Mat v2) (s3Mat s2)))
        (comp (comp (v4Mat v1) (comp (s3Mat s1) (v4Mat v2))) (s3Mat s2)) := by
      simp only [lft_mul_assoc]
      exact lftproportional_refl _
    have h2 : lftEquiv
        (comp (comp (v4Mat v1) (comp (s3Mat s1) (v4Mat v2))) (s3Mat s2))
        (comp (comp (v4Mat v1) (comp (v4Mat (conjIdx s1 v2)) (s3Mat s1))) (s3Mat s2)) :=
      proportional_mul
        (proportional_mul (lftproportional_refl (v4Mat v1)) (s3Mat_v4Mat_conj s1 v2))
        (lftproportional_refl (s3Mat s2))
    have h3 : lftEquiv
        (comp (comp (v4Mat v1) (comp (v4Mat (conjIdx s1 v2)) (s3Mat s1))) (s3Mat s2))
        (comp (comp (v4Mat v1) (v4Mat (conjIdx s1 v2))) (comp (s3Mat s1) (s3Mat s2))) := by
      simp only [lft_mul_assoc]
      exact lftproportional_refl _
    have h4 : lftEquiv
        (comp (comp (v4Mat v1) (v4Mat (conjIdx s1 v2))) (comp (s3Mat s1) (s3Mat s2)))
        (comp (v4Mat (v4MulIdx v1 (conjIdx s1 v2))) (s3Mat (s3MulIdx s1 s2))) :=
      proportional_mul (v4Mat_mul v1 (conjIdx s1 v2)) (s3Mat_mul s1 s2)
    exact lftproportional_trans h1 (lftproportional_trans h2 (lftproportional_trans h3 h4))

/-- The homomorphism `s4ToQuotient : Equiv.Perm (Fin 4) →* Quotient lftsetoid` is injective,
realizing $S_4$ as a subgroup of the group of linear fractional transformations. -/
theorem s4ToQuotient_injective : Function.Injective s4ToQuotient := by
  rw [injective_iff_map_eq_one]
  intro σ h
  by_contra hne
  have hp : permToPair σ ≠ (0, 0) := by
    intro hp
    apply hne
    rw [← perm_eq_v4Perm_mul_s3Perm σ, hp]
    decide
  change Quotient.mk lftsetoid
    (comp (v4Mat (permToPair σ).1) (s3Mat (permToPair σ).2)) =
    Quotient.mk lftsetoid LinearFracTrans.id at h
  exact octa_not_id (permToPair σ) hp (Quotient.exact h)

end LinearFracTrans

end Papers.arxiv_2606_20358
