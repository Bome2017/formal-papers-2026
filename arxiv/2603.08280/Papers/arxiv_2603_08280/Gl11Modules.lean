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

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.DividedPowerGrassmann
public import PaperLib.Algebra.LieSuperalgebra.Hamiltonian
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kac-Type $\mathfrak{gl}(1|1)$-Modules, Duals, and Adjoint Representation

Formalization of Sections 3.1–3.2 of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension $1\vert 1$*
(`arXiv:2603.08280v2`), under standard Lean axioms:

1. **Standard $\mathbb{Z}$-grading of $\mathfrak{vect}(1|1)$ and $\mathfrak{g}_0 =
   \mathfrak{gl}(1|1)$**: Realization of $\mathfrak{gl}(1|1) = \mathrm{Span}(X_-, H_1, H_2, X_+)$
   and the distinguished basis elements $H = H_1 - H_2$ and $E = H_1 + H_2$ inside the
   degree-$0$ homogeneous component of `WittSuperalgebra R 1 1`.
2. **Kac-type $\mathfrak{gl}(1|1)$-modules $M^{\lambda;\mu} =
   I_{\mathfrak{b}}^{\mathfrak{g}_0}(V^{\lambda;\mu})$**: Construction of the 1-dimensional
   $\mathfrak{b}$-modules $V^{\lambda;\mu} = W^{a;b}$ (`\eqref{ab}`, $\lambda = a + b$,
   $\mu = a - b$), the induced $(1|1)$-dimensional Kac modules $M^{\lambda;\mu}$ (and
   parity-shifted grading `piKacGrading`), the Koszul tensor-product action `gl11TensorAction`,
   irreducibility for $\lambda \neq 0$, and indecomposability with 1-dimensional socle
   $\mathrm{Span}(X_- v)$ and irreducible quotient $\mathrm{irr}(M^{0;\mu}) \simeq V^{0;\mu}$
   when $\lambda = 0$.
3. **Contragredient dual $(M^{0;\mu})^*$ and adjoint gluing diagram**: Contragredient action on
   $(M^{0;\mu})^*$ (`kacDualAction`), indecomposability with unique 1-dimensional submodule
   $\mathrm{Span}(v^*)$ (`kacDual_indecomposable_of_eq_zero`), the adjoint gluing diagram of
   $\mathfrak{gl}(1|1)$ (`gl11_adjoint_diagram`), and the 3-dimensional adjoint-invariant ideal
   $\mathfrak{sl}(1|1) = \mathrm{Span}(X_-, E, X_+)$ (`sl11Submodule_invariant_and_finrank`).
-/

namespace Papers.arxiv_2603_08280

open Superalgebra LieSuperalgebra
open scoped TensorProduct

public section

/-! ### Section 3.1: Standard $\mathbb{Z}$-grading of $\mathfrak{vect}(1|1)$ -/

section Vect11Grading

variable (R : Type*) [CommRing R]

/-- Degree-`r` homogeneous piece (`r : ℤ`) of the standard `ℤ`-grading of `vect(1|1)`
(`WittSuperalgebra R 1 1`), where `deg x = deg ξ = 1` and `deg ∂_x = deg ∂_ξ = -1`. -/
@[expose] noncomputable def wittGradedPart (r : ℤ) : Submodule R (WittSuperalgebra R 1 1) where
  carrier := {E | ∀ y α u, (dpGrassmannBasis R 1 1).repr (E y) (α, u) ≠ 0 →
    ((α 0 + u.card : ℕ) : ℤ) = r + 1}
  zero_mem' _ _ _ h := absurd (by simp) h
  add_mem' {E F} hE hF y α u h := by
    rw [Pi.add_apply, map_add, Finsupp.add_apply] at h
    by_cases h1 : (dpGrassmannBasis R 1 1).repr (E y) (α, u) = 0
    · exact hF y α u (by rwa [h1, zero_add] at h)
    · exact hE y α u h1
  smul_mem' c {E} hE y α u h := by
    rw [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact hE y α u (right_ne_zero_of_mul h)

/-- Every graded piece `wittGradedPart R r` with `r < -1` vanishes. -/
theorem wittGradedPart_eq_bot_of_lt_neg_one {r : ℤ} (hr : r < -1) :
    wittGradedPart R r = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hE ↦ funext fun y ↦ (dpGrassmannBasis R 1 1).repr.injective <|
    Finsupp.ext fun ⟨α, u⟩ ↦ by
      rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]; by_contra hne; have := hE y α u hne; omega

/-- Odd lowering generator `X_- := ξ ∂_x` in `vect(1|1)`. -/
@[expose] noncomputable def XMinus : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inl 0) (genVar R (Sum.inr 0))

/-- First even Cartan generator `H_1 := x ∂_x` in `vect(1|1)`. -/
@[expose] noncomputable def H1 : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inl 0) (genVar R (Sum.inl 0))

/-- Second even Cartan generator `H_2 := ξ ∂_ξ` in `vect(1|1)`. -/
@[expose] noncomputable def H2 : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inr 0) (genVar R (Sum.inr 0))

/-- Odd raising generator `X_+ := x ∂_ξ` in `vect(1|1)`. -/
@[expose] noncomputable def XPlus : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inr 0) (genVar R (Sum.inl 0))

/-- Semisimple Cartan element `H := H_1 - H_2`. -/
@[expose] noncomputable def H : WittSuperalgebra R 1 1 := H1 R - H2 R

/-- Central element `E := H_1 + H_2`. -/
@[expose] noncomputable def E : WittSuperalgebra R 1 1 := H1 R + H2 R

/-- The degree-`0` subalgebra `g_0 = gl(1|1) = Span(X_-, H_1, H_2, X_+)` inside `vect(1|1)`. -/
@[expose] noncomputable def gl11Submodule : Submodule R (WittSuperalgebra R 1 1) :=
  Submodule.span R {XMinus R, H1 R, H2 R, XPlus R}

lemma XMinus_def : XMinus R = Pi.single (Sum.inl 0) (genVar R (Sum.inr 0)) := by rfl
lemma H1_def : H1 R = Pi.single (Sum.inl 0) (genVar R (Sum.inl 0)) := by rfl
lemma H2_def : H2 R = Pi.single (Sum.inr 0) (genVar R (Sum.inr 0)) := by rfl
lemma XPlus_def : XPlus R = Pi.single (Sum.inr 0) (genVar R (Sum.inl 0)) := by rfl
lemma H_def : H R = H1 R - H2 R := by rfl
lemma E_def : E R = H1 R + H2 R := by rfl
lemma gl11Submodule_def :
    gl11Submodule R = Submodule.span R {XMinus R, H1 R, H2 R, XPlus R} := by rfl

end Vect11Grading

section Vect11BracketAPI

variable {R : Type*} [CommRing R]

private lemma pi_single_mem_wittGrading (y : Fin 1 ⊕ Fin 1) (d : ZMod 2)
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 (d + varParity y)) :
    (Pi.single y f : WittSuperalgebra R 1 1) ∈ wittGrading R 1 1 d :=
  mem_wittGrading_iff.mpr fun z ↦ by
    by_cases hz : z = y
    · subst hz; simpa using hf
    · simp [Pi.single_eq_of_ne hz]

private lemma pi_single_mem_wittGradedPart (y : Fin 1 ⊕ Fin 1) (r : ℤ) (α : Fin 1 → ℕ)
    (u : Finset (Fin 1)) (hdeg : ((α 0 + u.card : ℕ) : ℤ) = r + 1) :
    (Pi.single y (dpGrassmannMonomial R α u) : WittSuperalgebra R 1 1) ∈ wittGradedPart R r := by
  intro z β v hne
  by_cases hz : z = y
  · subst hz; rw [Pi.single_eq_same, dpGrassmannBasis_repr_monomial, Finsupp.single_apply] at hne
    split_ifs at hne with hp
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hdeg
    · simp at hne
  · simp [Pi.single_eq_of_ne hz] at hne

private lemma genVar_mem_shifted (x y : Fin 1 ⊕ Fin 1) (d : ZMod 2)
    (hd : d + varParity (m := 1) (n := 1) y = varParity (m := 1) (n := 1) x) :
    genVar R x ∈ dpGrassmannGrading R 1 1 (d + varParity (m := 1) (n := 1) y) := by
  rw [hd]; exact genVar_mem_grading (R := R) x

private lemma wittBracket_pi_single_of_mem {i j : ZMod 2} {y₁ y₂ : Fin 1 ⊕ Fin 1}
    {f₁ f₂ : DividedPowerGrassmann R 1 1}
    (hf₁ : f₁ ∈ dpGrassmannGrading R 1 1 (i + varParity y₁))
    (hf₂ : f₂ ∈ dpGrassmannGrading R 1 1 (j + varParity y₂)) (z : Fin 1 ⊕ Fin 1) :
    wittBracket R (Pi.single y₁ f₁) (Pi.single y₂ f₂) z =
      (if z = y₂ then f₁ * specialDeriv R y₁ f₂ else 0) -
        koszulSign i j • (if z = y₁ then f₂ * specialDeriv R y₂ f₁ else 0) := by
  rw [wittBracket_apply_of_mem (pi_single_mem_wittGrading y₁ i hf₁)
      (pi_single_mem_wittGrading y₂ j hf₂) z, wittAction_apply, wittAction_apply]
  rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd (Finset.mem_univ y₁) h),
    Finset.sum_eq_single y₂ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd (Finset.mem_univ y₂) h)]
  simp only [Pi.single_eq_same]
  rcases eq_or_ne z y₂ with rfl | hz₂ <;> rcases eq_or_ne z y₁ with rfl | hz₁ <;> simp [*]

private lemma wittBracket_gen_eq (i j : ZMod 2) {y₁ y₂ x₁ x₂ : Fin 1 ⊕ Fin 1}
    (h₁ : i + varParity (m := 1) (n := 1) y₁ = varParity (m := 1) (n := 1) x₁)
    (h₂ : j + varParity (m := 1) (n := 1) y₂ = varParity (m := 1) (n := 1) x₂)
    {rhs : WittSuperalgebra R 1 1}
    (hrhs : ∀ z : Fin 1 ⊕ Fin 1,
      (if z = y₂ then genVar R x₁ * specialDeriv R y₁ (genVar R x₂) else 0) -
        koszulSign i j • (if z = y₁ then genVar R x₂ * specialDeriv R y₂ (genVar R x₁) else 0) =
        rhs z) :
    wittBracket R (Pi.single y₁ (genVar R x₁)) (Pi.single y₂ (genVar R x₂)) = rhs :=
  funext fun z ↦ (wittBracket_pi_single_of_mem (genVar_mem_shifted x₁ y₁ i h₁)
    (genVar_mem_shifted x₂ y₂ j h₂) z).trans (hrhs z)

/-- Parity of `X_-`: odd (`1 : ZMod 2`). -/
theorem XMinus_mem_wittGrading : XMinus R ∈ wittGrading R 1 1 1 :=
  pi_single_mem_wittGrading (Sum.inl 0) 1 (genVar_mem_shifted _ _ 1 (by decide))

/-- Parity of `H_1`: even (`0 : ZMod 2`). -/
theorem H1_mem_wittGrading : H1 R ∈ wittGrading R 1 1 0 :=
  pi_single_mem_wittGrading (Sum.inl 0) 0 (genVar_mem_shifted _ _ 0 (by decide))

/-- Parity of `H_2`: even (`0 : ZMod 2`). -/
theorem H2_mem_wittGrading : H2 R ∈ wittGrading R 1 1 0 :=
  pi_single_mem_wittGrading (Sum.inr 0) 0 (genVar_mem_shifted _ _ 0 (by decide))

/-- Parity of `X_+`: odd (`1 : ZMod 2`). -/
theorem XPlus_mem_wittGrading : XPlus R ∈ wittGrading R 1 1 1 :=
  pi_single_mem_wittGrading (Sum.inr 0) 1 (genVar_mem_shifted _ _ 1 (by decide))

/-- Parity of `H = H_1 - H_2`: even (`0 : ZMod 2`). -/
theorem H_mem_wittGrading : H R ∈ wittGrading R 1 1 0 :=
  show H1 R - H2 R ∈ wittGrading R 1 1 0 from
    (wittGrading R 1 1 0).sub_mem H1_mem_wittGrading H2_mem_wittGrading

/-- Parity of `E = H_1 + H_2`: even (`0 : ZMod 2`). -/
theorem E_mem_wittGrading : E R ∈ wittGrading R 1 1 0 :=
  show H1 R + H2 R ∈ wittGrading R 1 1 0 from
    (wittGrading R 1 1 0).add_mem H1_mem_wittGrading H2_mem_wittGrading

/-- All four generators `X_-, H_1, H_2, X_+` have standard `ℤ`-degree `0`. -/
theorem gl11_generators_mem_wittGradedPart :
    XMinus R ∈ wittGradedPart R 0 ∧ H1 R ∈ wittGradedPart R 0 ∧
      H2 R ∈ wittGradedPart R 0 ∧ XPlus R ∈ wittGradedPart R 0 :=
  ⟨pi_single_mem_wittGradedPart (Sum.inl 0) 0 0 {0} (by simp),
   pi_single_mem_wittGradedPart (Sum.inl 0) 0 (Pi.single 0 1) ∅ (by simp),
   pi_single_mem_wittGradedPart (Sum.inr 0) 0 0 {0} (by simp),
   pi_single_mem_wittGradedPart (Sum.inr 0) 0 (Pi.single 0 1) ∅ (by simp)⟩

/-- Superbracket `[H_1, H_2] = 0`. -/
@[simp] theorem wittBracket_H1_H2 : wittBracket R (H1 R) (H2 R) = 0 :=
  wittBracket_gen_eq 0 0 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]; rcases z with i | i <;> fin_cases i <;> simp

/-- Superbracket `[H_1, X_-] = -X_-`. -/
@[simp] theorem wittBracket_H1_XMinus : wittBracket R (H1 R) (XMinus R) = -XMinus R :=
  wittBracket_gen_eq 0 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]
    rcases z with i | i <;> fin_cases i <;> simp [XMinus]

/-- Superbracket `[H_2, X_-] = X_-`. -/
@[simp] theorem wittBracket_H2_XMinus : wittBracket R (H2 R) (XMinus R) = XMinus R :=
  wittBracket_gen_eq 0 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]
    rcases z with i | i <;> fin_cases i <;> simp [XMinus]

/-- Superbracket `[H_1, X_+] = X_+`. -/
@[simp] theorem wittBracket_H1_XPlus : wittBracket R (H1 R) (XPlus R) = XPlus R :=
  wittBracket_gen_eq 0 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]
    rcases z with i | i <;> fin_cases i <;> simp [XPlus]

/-- Superbracket `[H_2, X_+] = -X_+`. -/
@[simp] theorem wittBracket_H2_XPlus : wittBracket R (H2 R) (XPlus R) = -XPlus R :=
  wittBracket_gen_eq 0 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]
    rcases z with i | i <;> fin_cases i <;> simp [XPlus]

/-- Superbracket `[X_+, X_-] = H_1 + H_2 = E`. -/
@[simp] theorem wittBracket_XPlus_XMinus : wittBracket R (XPlus R) (XMinus R) = E R :=
  wittBracket_gen_eq 1 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar, specialDeriv_genVar]
    rcases z with i | i <;> fin_cases i <;> simp [E, H1, H2]

/-- Superbracket `[X_-, X_+] = E`. -/
@[simp] theorem wittBracket_XMinus_XPlus : wittBracket R (XMinus R) (XPlus R) = E R := by
  rw [wittBracket_skew XMinus_mem_wittGrading XPlus_mem_wittGrading]; simp

/-- Superbracket `[X_-, X_-] = 0`. -/
@[simp] theorem wittBracket_XMinus_XMinus : wittBracket R (XMinus R) (XMinus R) = 0 :=
  wittBracket_gen_eq 1 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar]; rcases z with i | i <;> fin_cases i <;> simp

/-- Superbracket `[X_+, X_+] = 0`. -/
@[simp] theorem wittBracket_XPlus_XPlus : wittBracket R (XPlus R) (XPlus R) = 0 :=
  wittBracket_gen_eq 1 1 (by decide) (by decide) fun z ↦ by
    rw [specialDeriv_genVar]; rcases z with i | i <;> fin_cases i <;> simp

/-- The element `E = H_1 + H_2` commutes with `X_-` and `X_+`, while `[H, X_±] = ±2 X_±`. -/
@[simp] theorem wittBracket_E_XMinus : wittBracket R (E R) (XMinus R) = 0 := by
  rw [E, map_add, LinearMap.add_apply, wittBracket_H1_XMinus, wittBracket_H2_XMinus]; module

@[simp] theorem wittBracket_E_XPlus : wittBracket R (E R) (XPlus R) = 0 := by
  rw [E, map_add, LinearMap.add_apply, wittBracket_H1_XPlus, wittBracket_H2_XPlus]; module

@[simp] theorem wittBracket_H_XMinus : wittBracket R (H R) (XMinus R) = -((2 : R) • XMinus R) := by
  rw [H, LinearMap.map_sub, LinearMap.sub_apply, wittBracket_H1_XMinus, wittBracket_H2_XMinus]
  module

@[simp] theorem wittBracket_H_XPlus : wittBracket R (H R) (XPlus R) = (2 : R) • XPlus R := by
  rw [H, LinearMap.map_sub, LinearMap.sub_apply, wittBracket_H1_XPlus, wittBracket_H2_XPlus]
  module

theorem gen_mem_gl11 {x : WittSuperalgebra R 1 1}
    (hx : x = XMinus R ∨ x = H1 R ∨ x = H2 R ∨ x = XPlus R) : x ∈ gl11Submodule R :=
  Submodule.subset_span (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx)

theorem linear_comb_mem_gl11 (a b c d : R) :
    a • XMinus R + b • H1 R + c • H2 R + d • XPlus R ∈ gl11Submodule R :=
  (gl11Submodule R).add_mem ((gl11Submodule R).add_mem ((gl11Submodule R).add_mem
    ((gl11Submodule R).smul_mem a (gen_mem_gl11 (by simp)))
    ((gl11Submodule R).smul_mem b (gen_mem_gl11 (by simp))))
    ((gl11Submodule R).smul_mem c (gen_mem_gl11 (by simp))))
    ((gl11Submodule R).smul_mem d (gen_mem_gl11 (by simp)))

/-- `gl11Submodule R` is closed under `wittBracket R`. -/
theorem wittBracket_mem_gl11Submodule {A B : WittSuperalgebra R 1 1}
    (hA : A ∈ gl11Submodule R) (hB : B ∈ gl11Submodule R) :
    wittBracket R A B ∈ gl11Submodule R := by
  have hgen : ∀ x ∈ ({XMinus R, H1 R, H2 R, XPlus R} : Set (WittSuperalgebra R 1 1)),
      ∀ y ∈ ({XMinus R, H1 R, H2 R, XPlus R} : Set (WittSuperalgebra R 1 1)),
        wittBracket R x y ∈ gl11Submodule R := by
    intro x hx y hy
    have hE : E R ∈ gl11Submodule R := show H1 R + H2 R ∈ gl11Submodule R from
      (gl11Submodule R).add_mem (gen_mem_gl11 (by simp)) (gen_mem_gl11 (by simp))
    have hH11 : wittBracket R (H1 R) (H1 R) = 0 := wittBracket_self_of_mem_zero H1_mem_wittGrading
    have hH22 : wittBracket R (H2 R) (H2 R) = 0 := wittBracket_self_of_mem_zero H2_mem_wittGrading
    have hH21 : wittBracket R (H2 R) (H1 R) = 0 := by
      ext z; simp [wittBracket_skew H2_mem_wittGrading H1_mem_wittGrading]
    have hXH1 : wittBracket R (XMinus R) (H1 R) = XMinus R := by
      ext z; simp [wittBracket_skew XMinus_mem_wittGrading H1_mem_wittGrading]
    have hXH2 : wittBracket R (XMinus R) (H2 R) = -XMinus R := by
      ext z; simp [wittBracket_skew XMinus_mem_wittGrading H2_mem_wittGrading]
    have hXPH1 : wittBracket R (XPlus R) (H1 R) = -XPlus R := by
      ext z; simp [wittBracket_skew XPlus_mem_wittGrading H1_mem_wittGrading]
    have hXPH2 : wittBracket R (XPlus R) (H2 R) = XPlus R := by
      ext z; simp [wittBracket_skew XPlus_mem_wittGrading H2_mem_wittGrading]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [wittBracket_XMinus_XMinus, wittBracket_XPlus_XPlus, wittBracket_H1_H2,
        wittBracket_H1_XMinus, wittBracket_H2_XMinus, wittBracket_H1_XPlus, wittBracket_H2_XPlus,
        wittBracket_XPlus_XMinus, wittBracket_XMinus_XPlus, hH11, hH22, hH21, hXH1, hXH2, hXPH1,
        hXPH2] <;>
      first
      | exact Submodule.zero_mem _
      | exact hE
      | exact (gl11Submodule R).neg_mem (gen_mem_gl11 (by simp))
      | exact gen_mem_gl11 (by simp)
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (gl11Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact (gl11Submodule R).smul_mem c ha) hB
  refine Submodule.span_induction (fun x hx ↦ hgen x hx y hy) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      rw [map_add, LinearMap.add_apply]; exact (gl11Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by
      rw [map_smul, LinearMap.smul_apply]; exact (gl11Submodule R).smul_mem c ha) hA

/-- `gl11Submodule R` is a `ZMod 2`-graded submodule of `WittSuperalgebra R 1 1`. -/
theorem isGradedSubmodule_gl11Submodule :
    IsGradedSubmodule (wittGrading R 1 1) (gl11Submodule R) := by
  intro d x hx
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (gl11Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact (gl11Submodule R).smul_mem c ha) hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [proj_of_mem_ne _ XMinus_mem_wittGrading (by decide)]; exact Submodule.zero_mem _
  · rw [proj_of_mem_same _ XMinus_mem_wittGrading]; exact gen_mem_gl11 (by simp)
  · rw [proj_of_mem_same _ H1_mem_wittGrading]; exact gen_mem_gl11 (by simp)
  · rw [proj_of_mem_ne _ H1_mem_wittGrading (by decide)]; exact Submodule.zero_mem _
  · rw [proj_of_mem_same _ H2_mem_wittGrading]; exact gen_mem_gl11 (by simp)
  · rw [proj_of_mem_ne _ H2_mem_wittGrading (by decide)]; exact Submodule.zero_mem _
  · rw [proj_of_mem_ne _ XPlus_mem_wittGrading (by decide)]; exact Submodule.zero_mem _
  · rw [proj_of_mem_same _ XPlus_mem_wittGrading]; exact gen_mem_gl11 (by simp)

end Vect11BracketAPI

/-- Internal `ZMod 2` direct-sum decomposition of `gl11Submodule R`. -/
noncomputable scoped instance instDecompositionGl11 (R : Type*) [CommRing R] :
    DirectSum.Decomposition (subGrading (wittGrading R 1 1) (gl11Submodule R)) :=
  decompositionSubGrading (wittGrading R 1 1) isGradedSubmodule_gl11Submodule

/-- Canonical `LieSuperalgebra` structure on `gl(1|1) = gl11Submodule R`. -/
noncomputable scoped instance instLieSuperalgebraGl11 (R : Type*) [CommRing R] :
    LieSuperalgebra R (subGrading (wittGrading R 1 1) (gl11Submodule R)) :=
  LieSuperalgebra.subalgebra (wittGrading R 1 1) isGradedSubmodule_gl11Submodule
    fun _ hA _ hB ↦ wittBracket_mem_gl11Submodule hA hB

/-- Coordinate linear form extracting the `X_- = ξ ∂_x` coefficient on `WittSuperalgebra R 1 1`. -/
@[expose] noncomputable def coeffXMinus (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (0, {0})).comp (LinearMap.proj (Sum.inl 0))

/-- Coordinate linear form extracting the `H_1 = x ∂_x` coefficient on `WittSuperalgebra R 1 1`. -/
@[expose] noncomputable def coeffH1 (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 1, ∅)).comp (LinearMap.proj (Sum.inl 0))

/-- Coordinate linear form extracting the `H_2 = ξ ∂_ξ` coefficient on `WittSuperalgebra R 1 1`. -/
@[expose] noncomputable def coeffH2 (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (0, {0})).comp (LinearMap.proj (Sum.inr 0))

/-- Coordinate linear form extracting the `X_+ = x ∂_ξ` coefficient on `WittSuperalgebra R 1 1`. -/
@[expose] noncomputable def coeffXPlus (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 1, ∅)).comp (LinearMap.proj (Sum.inr 0))

section Vect11CoordAPI
variable {R : Type*} [CommRing R]

@[simp] theorem coeffXMinus_generators : coeffXMinus R (XMinus R) = 1 ∧ coeffXMinus R (H1 R) = 0 ∧
    coeffXMinus R (H2 R) = 0 ∧ coeffXMinus R (XPlus R) = 0 := by
  simp [coeffXMinus, XMinus, H1, H2, XPlus, Module.Basis.coord_apply]

@[simp] theorem coeffH1_generators : coeffH1 R (XMinus R) = 0 ∧ coeffH1 R (H1 R) = 1 ∧
    coeffH1 R (H2 R) = 0 ∧ coeffH1 R (XPlus R) = 0 := by
  simp [coeffH1, XMinus, H1, H2, XPlus, Module.Basis.coord_apply]

@[simp] theorem coeffH2_generators : coeffH2 R (XMinus R) = 0 ∧ coeffH2 R (H1 R) = 0 ∧
    coeffH2 R (H2 R) = 1 ∧ coeffH2 R (XPlus R) = 0 := by
  simp [coeffH2, XMinus, H1, H2, XPlus, Module.Basis.coord_apply]

@[simp] theorem coeffXPlus_generators : coeffXPlus R (XMinus R) = 0 ∧ coeffXPlus R (H1 R) = 0 ∧
    coeffXPlus R (H2 R) = 0 ∧ coeffXPlus R (XPlus R) = 1 := by
  simp [coeffXPlus, XMinus, H1, H2, XPlus, Module.Basis.coord_apply]

/-- Every element `Y ∈ gl11Submodule R` decomposes into its `(X_-, H_1, H_2, X_+)` coordinates. -/
theorem eq_linear_comb_gl11 {Y : WittSuperalgebra R 1 1} (hY : Y ∈ gl11Submodule R) :
    Y = coeffXMinus R Y • XMinus R + coeffH1 R Y • H1 R +
      coeffH2 R Y • H2 R + coeffXPlus R Y • XPlus R := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp only [map_add, add_smul]; conv_lhs => rw [ha, hb]
                            abel)
    (fun c _ _ ha ↦ by
      simp only [map_smul, smul_eq_mul, mul_smul, ← smul_add]; exact congrArg (c • ·) ha) hY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `gl11Submodule R` equals `wittGradedPart R 0`. -/
theorem gl11Submodule_eq_wittGradedPart_zero : gl11Submodule R = wittGradedPart R 0 := by
  refine le_antisymm ?_ fun Y hY ↦ ?_
  · rw [gl11Submodule, Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact gl11_generators_mem_wittGradedPart.1
    · exact gl11_generators_mem_wittGradedPart.2.1
    · exact gl11_generators_mem_wittGradedPart.2.2.1
    · exact gl11_generators_mem_wittGradedPart.2.2.2
  · have hcoord : ∀ (f : DividedPowerGrassmann R 1 1),
        (∀ α u, (dpGrassmannBasis R 1 1).repr f (α, u) ≠ 0 → α 0 + u.card = 1) →
        f = ((dpGrassmannBasis R 1 1).coord (0, {0}) f) • genVar R (Sum.inr 0) +
            ((dpGrassmannBasis R 1 1).coord (Pi.single 0 1, ∅) f) • genVar R (Sum.inl 0) := by
      intro f hf; apply (dpGrassmannBasis R 1 1).repr.injective; ext ⟨α, u⟩
      have hcard : u.card ≤ 1 := by simpa using Finset.card_le_univ u
      by_cases hne : (dpGrassmannBasis R 1 1).repr f (α, u) = 0
      · rw [hne]; by_cases hp1 : (α, u) = (0, ({0} : Finset (Fin 1)))
        · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
          simp [Module.Basis.coord_apply, genVar_inr, dpGrassmannBasis_repr_monomial, hne]
        · by_cases hp2 : (α, u) = (Pi.single 0 1, (∅ : Finset (Fin 1)))
          · rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            simp [Module.Basis.coord_apply, genVar_inl, dpGrassmannBasis_repr_monomial, hne]
          · simp [Ne.symm hp1, Ne.symm hp2]
      · have h1 := hf α u hne
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc | hc
        · have hu := Finset.card_eq_zero.mp hc; subst hu
          have hα : α = Pi.single 0 1 := funext fun k ↦ by fin_cases k; simp at h1 ⊢; omega
          subst hα; simp [Module.Basis.coord_apply]
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc; fin_cases a; subst ha
          have hα : α = 0 := funext fun k ↦ by fin_cases k; simp at h1 ⊢; omega
          subst hα; simp [Module.Basis.coord_apply]
    have heq : Y = coeffXMinus R Y • XMinus R + coeffH1 R Y • H1 R +
        coeffH2 R Y • H2 R + coeffXPlus R Y • XPlus R := by
      funext z; rcases z with i | j
      · fin_cases i
        have h0 := hcoord (Y (Sum.inl 0)) fun α u hne ↦ by have := hY (Sum.inl 0) α u hne; omega
        simpa [coeffXMinus, coeffH1, XMinus, H1, H2, XPlus, Pi.single_eq_of_ne] using h0
      · fin_cases j
        have h0 := hcoord (Y (Sum.inr 0)) fun α u hne ↦ by have := hY (Sum.inr 0) α u hne; omega
        simpa [coeffH2, coeffXPlus, XMinus, H1, H2, XPlus, Pi.single_eq_of_ne, add_comm] using h0
    rw [heq]; exact linear_comb_mem_gl11 _ _ _ _

end Vect11CoordAPI

/-- Canonical `4`-element `R`-basis `(X_-, H_1, H_2, X_+)` of `gl(1|1)`. -/
noncomputable def gl11Basis (R : Type*) [CommRing R] :
    Module.Basis (Fin 4) R (gl11Submodule R) :=
  Module.Basis.ofEquivFun
    { toFun := fun Y ↦ ![coeffXMinus R Y.1, coeffH1 R Y.1, coeffH2 R Y.1, coeffXPlus R Y.1]
      invFun := fun c ↦ ⟨c 0 • XMinus R + c 1 • H1 R + c 2 • H2 R + c 3 • XPlus R,
        linear_comb_mem_gl11 _ _ _ _⟩
      left_inv := fun Y ↦ Subtype.ext (eq_linear_comb_gl11 Y.2).symm
      right_inv := fun c ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

section Vect11Finrank
variable {R : Type*} [CommRing R]

/-- Over any field `F`, `dim_F gl(1|1) = 4`. -/
theorem finrank_gl11Submodule (F : Type*) [Field F] : Module.finrank F (gl11Submodule F) = 4 := by
  rw [Module.finrank_eq_card_basis (gl11Basis F), Fintype.card_fin]

end Vect11Finrank

/-! ### Section 3.2: $\mathfrak{gl}(1|1)$-supermodules and Kac-type modules $M^{\lambda;\mu}$ -/

section Gl11Representations

/-- A parity-compatible, superbracket-preserving `gl(1|1)`-representation on `(M, ℳ)`. -/
@[expose] def IsGl11Supermodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M)
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) : Prop :=
  (∀ (i : ZMod 2) (X : gl11Submodule R), X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) i →
    TauCeti.LinearMap.IsHomogeneous (act X) ℳ ℳ i) ∧
  (∀ (i j : ZMod 2) (X Y : gl11Submodule R),
    X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) i →
    Y ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) j →
    act (LieSuperalgebra.bracket (R := R) (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R))
      X Y) = supercommutator i j (act X) (act Y))

/-- A submodule `N ≤ M` is `gl(1|1)`-invariant under `act`. -/
@[expose] def IsGl11Invariant {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) (N : Submodule R M) : Prop :=
  ∀ X : gl11Submodule R, ∀ m ∈ N, act X m ∈ N

/-- A `gl(1|1)`-module `(M, act)` is irreducible (simple). -/
@[expose] def IsSimpleGl11Module {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) : Prop :=
  Nontrivial M ∧ ∀ N : Submodule R M, IsGl11Invariant act N → N = ⊥ ∨ N = ⊤

/-- A `gl(1|1)`-module `(M, act)` is indecomposable. -/
@[expose] def IsIndecomposableGl11Module {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (act : gl11Submodule R →ₗ[R] (M →ₗ[R] M)) : Prop :=
  Nontrivial M ∧ ¬ ∃ N₁ N₂ : Submodule R M,
    IsGl11Invariant act N₁ ∧ IsGl11Invariant act N₂ ∧ N₁ ≠ ⊥ ∧ N₂ ≠ ⊥ ∧ IsCompl N₁ N₂

/-- Even homogeneous submodule `(M₁)_0 ⊗ (M₂)_0 ⊕ (M₁)_1 ⊗ (M₂)_1` of `M₁ ⊗[R] M₂`. -/
@[expose] def tensorEvenSubmodule {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (ℳ₁ : ZMod 2 → Submodule R M₁) (ℳ₂ : ZMod 2 → Submodule R M₂) : Submodule R (M₁ ⊗[R] M₂) :=
  LinearMap.range (TensorProduct.map (ℳ₁ 0).subtype (ℳ₂ 0).subtype) ⊔
    LinearMap.range (TensorProduct.map (ℳ₁ 1).subtype (ℳ₂ 1).subtype)

/-- Odd homogeneous submodule `(M₁)_0 ⊗ (M₂)_1 ⊕ (M₁)_1 ⊗ (M₂)_0` of `M₁ ⊗[R] M₂`. -/
@[expose] def tensorOddSubmodule {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (ℳ₁ : ZMod 2 → Submodule R M₁) (ℳ₂ : ZMod 2 → Submodule R M₂) : Submodule R (M₁ ⊗[R] M₂) :=
  LinearMap.range (TensorProduct.map (ℳ₁ 0).subtype (ℳ₂ 1).subtype) ⊔
    LinearMap.range (TensorProduct.map (ℳ₁ 1).subtype (ℳ₂ 0).subtype)

/-- Homogeneous projection of an element of `gl11Submodule R` in degree `d : ZMod 2`. -/
noncomputable def gl11Part {R : Type*} [CommRing R] (d : ZMod 2)
    (X : gl11Submodule R) : gl11Submodule R :=
  ⟨proj (wittGrading R 1 1) d X.1, isGradedSubmodule_gl11Submodule d X.1 X.2⟩

/-- Koszul tensor-product action `Δ(X)(m₁ ⊗ m₂) = (X m₁) ⊗ m₂ + (-1)^{|X||m₁|} m₁ ⊗ (X m₂)`. -/
noncomputable def gl11TensorAction {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (ℳ₁ : ZMod 2 → Submodule R M₁) [DirectSum.Decomposition ℳ₁]
    (act₁ : gl11Submodule R →ₗ[R] (M₁ →ₗ[R] M₁))
    (act₂ : gl11Submodule R →ₗ[R] (M₂ →ₗ[R] M₂)) :
    gl11Submodule R →ₗ[R] ((M₁ ⊗[R] M₂) →ₗ[R] (M₁ ⊗[R] M₂)) where
  toFun X :=
    TensorProduct.map (act₁ X) LinearMap.id +
      TensorProduct.map (proj ℳ₁ 0 + koszulSign 1 1 • proj ℳ₁ 1) (act₂ (gl11Part 1 X)) +
      TensorProduct.map LinearMap.id (act₂ (gl11Part 0 X))
  map_add' X Y := by
    have hp : ∀ d, gl11Part d (X + Y) = gl11Part d X + gl11Part d Y :=
      fun d ↦ Subtype.ext (map_add _ X.1 Y.1)
    rw [hp 0, hp 1]
    simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]; abel
  map_smul' c X := by
    have hp : ∀ d, gl11Part d (c • X) = c • gl11Part d X :=
      fun d ↦ Subtype.ext (map_smul _ c X.1)
    rw [hp 0, hp 1]
    simp only [map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      RingHom.id_apply, smul_add]

theorem gl11TensorAction_tmul_of_mem {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (ℳ₁ : ZMod 2 → Submodule R M₁) [DirectSum.Decomposition ℳ₁]
    (act₁ : gl11Submodule R →ₗ[R] (M₁ →ₗ[R] M₁))
    (act₂ : gl11Submodule R →ₗ[R] (M₂ →ₗ[R] M₂))
    {i a : ZMod 2} {X : gl11Submodule R}
    (hX : X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) i)
    {m₁ : M₁} (hm₁ : m₁ ∈ ℳ₁ a) (m₂ : M₂) :
    gl11TensorAction ℳ₁ act₁ act₂ X (m₁ ⊗ₜ[R] m₂) =
      act₁ X m₁ ⊗ₜ[R] m₂ + koszulSign i a • (m₁ ⊗ₜ[R] act₂ X m₂) := by
  have hX' : X.1 ∈ wittGrading R 1 1 i := hX
  rw [gl11TensorAction]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hp0 : gl11Part 0 X = X := Subtype.ext (proj_of_mem_same _ hX')
    have hp1 : gl11Part 1 X = 0 := Subtype.ext (proj_of_mem_ne _ hX' (by decide))
    rw [hp0, hp1, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero,
      koszulSign_zero_left, one_smul]
  · have hp0 : gl11Part 0 X = 0 := Subtype.ext (proj_of_mem_ne _ hX' (by decide))
    have hp1 : gl11Part 1 X = X := Subtype.ext (proj_of_mem_same _ hX')
    rw [hp0, hp1, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
    rcases eq_zero_or_eq_one a with rfl | rfl
    · rw [proj_of_mem_same _ hm₁, LinearMap.smul_apply, proj_of_mem_ne _ hm₁ (by decide),
        smul_zero, add_zero, koszulSign_zero_right, one_smul]
    · rw [proj_of_mem_ne _ hm₁ (by decide), LinearMap.smul_apply, proj_of_mem_same _ hm₁,
        zero_add, koszulSign_one_one, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
        TensorProduct.neg_tmul]

/-- The 1-dimensional even weight representation `V^{λ;μ} = W^{a;b}` (`λ = a + b`, `μ = a - b`)
on `R`, where `X_±` act by zero and `H_1, H_2` act by `(λ + μ) / 2` and `(λ - μ) / 2`. -/
noncomputable def weight1DAction (R : Type*) [Field R] [NeZero (2 : R)] (lam mu : R) :
    gl11Submodule R →ₗ[R] (R →ₗ[R] R) where
  toFun X :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    ((coeffH1 R X.1 * ((lam + mu) / two) + coeffH2 R X.1 * ((lam - mu) / two))) • LinearMap.id
  map_add' X Y := by
    ext; simp only [Submodule.coe_add, map_add, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.add_apply]; ring
  map_smul' c X := by
    ext; simp only [Submodule.coe_smul, map_smul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.id_apply, RingHom.id_apply]; ring

/-- Internal `ZMod 2`-grading on the `(1|1)`-dimensional Kac module `M^{λ;μ} = R × R`:
even highest-weight vector `v = (1, 0)` and odd lowest-weight vector `X_- v = (0, 1)`. -/
def kacGrading (R : Type*) [CommRing R] (d : ZMod 2) : Submodule R (R × R) :=
  if d = 0 then LinearMap.ker (LinearMap.snd R R R) else LinearMap.ker (LinearMap.fst R R R)

/-- Parity-shifted Kac module grading `Π M^{λ;μ}` (`(Π M)_d = M_{d + 1}`). -/
@[expose] def piKacGrading (R : Type*) [CommRing R] (d : ZMod 2) : Submodule R (R × R) :=
  kacGrading R (d + 1)

@[simp] theorem mem_kacGrading_zero_iff {R : Type*} [CommRing R] {p : R × R} :
    p ∈ kacGrading R 0 ↔ p.2 = 0 := by simp [kacGrading]

@[simp] theorem mem_kacGrading_one_iff {R : Type*} [CommRing R] {p : R × R} :
    p ∈ kacGrading R 1 ↔ p.1 = 0 := by simp [kacGrading]

theorem mem_piKacGrading_zero_iff {R : Type*} [CommRing R] {p : R × R} :
    p ∈ piKacGrading R 0 ↔ p.1 = 0 := by simp [piKacGrading, kacGrading]

theorem mem_piKacGrading_one_iff {R : Type*} [CommRing R] {p : R × R} :
    p ∈ piKacGrading R 1 ↔ p.2 = 0 := by
  simp [piKacGrading, kacGrading, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Direct-sum decomposition builder for complementary `ZMod 2`-gradings on `R × R`. -/
@[instance_reducible] noncomputable def pairGradingDecomp (R : Type*) [CommRing R]
    (𝒢 : ZMod 2 → Submodule R (R × R))
    (f₀ : R →ₗ[R] 𝒢 0) (f₁ : R →ₗ[R] 𝒢 1)
    (p₀ : (R × R) →ₗ[R] R) (p₁ : (R × R) →ₗ[R] R)
    (hl : ∀ q : R × R, (f₀ (p₀ q)).1 + (f₁ (p₁ q)).1 = q)
    (hr0 : ∀ y : 𝒢 0, f₀ (p₀ y.1) = y ∧ f₁ (p₁ y.1) = 0)
    (hr1 : ∀ y : 𝒢 1, f₀ (p₀ y.1) = 0 ∧ f₁ (p₁ y.1) = y) :
    DirectSum.Decomposition 𝒢 :=
  DirectSum.Decomposition.ofLinearMap 𝒢
    (((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(𝒢 d)) 0).comp f₀).comp p₀ +
      ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(𝒢 d)) 1).comp f₁).comp p₁)
    (LinearMap.ext fun q ↦ by simp [hl])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [(hr0 y).1, (hr0 y).2, map_zero, add_zero]
      · rw [(hr1 y).1, (hr1 y).2, map_zero, zero_add])

/-- Direct-sum decomposition of `M^{λ;μ}` into its even and odd Kac-grading subspaces. -/
noncomputable scoped instance instDecompositionKacGrading (R : Type*) [CommRing R] :
    DirectSum.Decomposition (kacGrading R) :=
  pairGradingDecomp R (kacGrading R)
    ((LinearMap.inl R R R).codRestrict (kacGrading R 0) fun _ ↦ mem_kacGrading_zero_iff.mpr rfl)
    ((LinearMap.inr R R R).codRestrict (kacGrading R 1) fun _ ↦ mem_kacGrading_one_iff.mpr rfl)
    (LinearMap.fst R R R) (LinearMap.snd R R R)
    (fun ⟨x, y⟩ ↦ Prod.ext (add_zero x) (zero_add y))
    (fun y ↦ ⟨Subtype.ext (Prod.ext rfl ((mem_kacGrading_zero_iff (p := y.1)).mp y.2).symm),
      Subtype.ext (Prod.ext rfl ((mem_kacGrading_zero_iff (p := y.1)).mp y.2))⟩)
    (fun y ↦ ⟨Subtype.ext (Prod.ext ((mem_kacGrading_one_iff (p := y.1)).mp y.2) rfl),
      Subtype.ext (Prod.ext ((mem_kacGrading_one_iff (p := y.1)).mp y.2).symm rfl)⟩)

/-- Direct-sum decomposition of `Π M^{λ;μ}` into its parity-shifted even and odd subspaces. -/
noncomputable scoped instance instDecompositionPiKacGrading (R : Type*) [CommRing R] :
    DirectSum.Decomposition (piKacGrading R) :=
  pairGradingDecomp R (piKacGrading R)
    ((LinearMap.inr R R R).codRestrict (piKacGrading R 0) fun _ ↦ mem_piKacGrading_zero_iff.mpr rfl)
    ((LinearMap.inl R R R).codRestrict (piKacGrading R 1) fun _ ↦ mem_piKacGrading_one_iff.mpr rfl)
    (LinearMap.snd R R R) (LinearMap.fst R R R)
    (fun ⟨x, y⟩ ↦ Prod.ext (zero_add x) (add_zero y))
    (fun y ↦ ⟨Subtype.ext (Prod.ext ((mem_piKacGrading_zero_iff (p := y.1)).mp y.2).symm rfl),
      Subtype.ext (Prod.ext ((mem_piKacGrading_zero_iff (p := y.1)).mp y.2) rfl)⟩)
    (fun y ↦ ⟨Subtype.ext (Prod.ext rfl ((mem_piKacGrading_one_iff (p := y.1)).mp y.2)),
      Subtype.ext (Prod.ext rfl ((mem_piKacGrading_one_iff (p := y.1)).mp y.2).symm)⟩)

/-- Action of `gl(1|1)` on `M^{λ;μ} = I_b^{g_0}(V^{λ;μ})`, where `(x_0, x_1)` represents
`x_0 v + x_1 X_- v`, `a = (λ + μ) / 2`, and `b = (λ - μ) / 2`. -/
noncomputable def kacAction (R : Type*) [Field R] [NeZero (2 : R)] (lam mu : R) :
    gl11Submodule R →ₗ[R] ((R × R) →ₗ[R] (R × R)) where
  toFun X :=
    let two : R := (Units.mk0 (2 : R) (NeZero.ne 2) : R)
    let a := (lam + mu) / two; let b := (lam - mu) / two
    { toFun := fun p ↦
        ((coeffH1 R X.1 * a + coeffH2 R X.1 * b) * p.1 + coeffXPlus R X.1 * lam * p.2,
         coeffXMinus R X.1 * p.1 + (coeffH1 R X.1 * (a - 1) + coeffH2 R X.1 * (b + 1)) * p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun _ _ ↦ Prod.ext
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

section Gl11Elements

variable {R : Type*} [CommRing R]

/-- The odd lowering generator `X_- = ξ ∂_x` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def XMinusEl : gl11Submodule R := ⟨XMinus R, gen_mem_gl11 (by simp)⟩

/-- The even Cartan generator `H_1 = x ∂_x` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def H1El : gl11Submodule R := ⟨H1 R, gen_mem_gl11 (by simp)⟩

/-- The even Cartan generator `H_2 = ξ ∂_ξ` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def H2El : gl11Submodule R := ⟨H2 R, gen_mem_gl11 (by simp)⟩

/-- The odd raising generator `X_+ = x ∂_ξ` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def XPlusEl : gl11Submodule R := ⟨XPlus R, gen_mem_gl11 (by simp)⟩

/-- The Cartan difference `H = H_1 - H_2` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def HEl : gl11Submodule R :=
  ⟨H R, show H1 R - H2 R ∈ gl11Submodule R from
    (gl11Submodule R).sub_mem (gen_mem_gl11 (by simp)) (gen_mem_gl11 (by simp))⟩

/-- The central Euler element `E = H_1 + H_2` as an element of `gl11Submodule R`. -/
@[expose] noncomputable def EEl : gl11Submodule R :=
  ⟨E R, show H1 R + H2 R ∈ gl11Submodule R from
    (gl11Submodule R).add_mem (gen_mem_gl11 (by simp)) (gen_mem_gl11 (by simp))⟩

@[simp] theorem XMinusEl_coe : (XMinusEl (R := R) : WittSuperalgebra R 1 1) = XMinus R := by rfl
@[simp] theorem H1El_coe : (H1El (R := R) : WittSuperalgebra R 1 1) = H1 R := by rfl
@[simp] theorem H2El_coe : (H2El (R := R) : WittSuperalgebra R 1 1) = H2 R := by rfl
@[simp] theorem XPlusEl_coe : (XPlusEl (R := R) : WittSuperalgebra R 1 1) = XPlus R := by rfl

private lemma HEl_eq : HEl (R := R) = H1El (R := R) - H2El (R := R) := Subtype.ext rfl
private lemma EEl_eq : EEl (R := R) = H1El (R := R) + H2El (R := R) := Subtype.ext rfl
private lemma XMinusEl_mem : XMinusEl ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 1 :=
  XMinus_mem_wittGrading
private lemma H1El_mem : H1El ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 0 :=
  H1_mem_wittGrading
private lemma H2El_mem : H2El ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 0 :=
  H2_mem_wittGrading
private lemma XPlusEl_mem : XPlusEl ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) 1 :=
  XPlus_mem_wittGrading

private lemma gl11_even_coeffs {X : WittSuperalgebra R 1 1} (hX : X ∈ gl11Submodule R)
    (h0 : X ∈ wittGrading R 1 1 0) : coeffXMinus R X = 0 ∧ coeffXPlus R X = 0 := by
  have hproj := congrArg (proj (wittGrading R 1 1) 1) (eq_linear_comb_gl11 hX)
  rw [proj_of_mem_ne (wittGrading R 1 1) h0 (by decide : (0 : ZMod 2) ≠ 1)] at hproj
  simp only [map_add, map_smul, proj_of_mem_same (wittGrading R 1 1) XMinus_mem_wittGrading,
    proj_of_mem_same (wittGrading R 1 1) XPlus_mem_wittGrading,
    proj_of_mem_ne (wittGrading R 1 1) H1_mem_wittGrading (by decide : (0 : ZMod 2) ≠ 1),
    proj_of_mem_ne (wittGrading R 1 1) H2_mem_wittGrading (by decide : (0 : ZMod 2) ≠ 1),
    smul_zero, add_zero] at hproj
  exact ⟨by simpa using congrArg (coeffXMinus R) hproj.symm,
    by simpa using congrArg (coeffXPlus R) hproj.symm⟩

private lemma gl11_odd_coeffs {X : WittSuperalgebra R 1 1} (hX : X ∈ gl11Submodule R)
    (h1 : X ∈ wittGrading R 1 1 1) : coeffH1 R X = 0 ∧ coeffH2 R X = 0 := by
  have hproj := congrArg (proj (wittGrading R 1 1) 0) (eq_linear_comb_gl11 hX)
  rw [proj_of_mem_ne (wittGrading R 1 1) h1 (by decide : (1 : ZMod 2) ≠ 0)] at hproj
  simp only [map_add, map_smul, proj_of_mem_same (wittGrading R 1 1) H1_mem_wittGrading,
    proj_of_mem_same (wittGrading R 1 1) H2_mem_wittGrading,
    proj_of_mem_ne (wittGrading R 1 1) XMinus_mem_wittGrading (by decide : (1 : ZMod 2) ≠ 0),
    proj_of_mem_ne (wittGrading R 1 1) XPlus_mem_wittGrading (by decide : (1 : ZMod 2) ≠ 0)]
    at hproj
  exact ⟨by simpa using congrArg (coeffH1 R) hproj.symm,
    by simpa using congrArg (coeffH2 R) hproj.symm⟩

/-- Equivariance of an `R`-linear map follows from equivariance on `(X_-, H_1, H_2, X_+)`. -/
theorem gl11_equivariant_of_generators {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (act₁ : gl11Submodule R →ₗ[R] (M₁ →ₗ[R] M₁))
    (act₂ : gl11Submodule R →ₗ[R] (M₂ →ₗ[R] M₂)) (f : M₁ →ₗ[R] M₂)
    (hXm : ∀ m, f (act₁ XMinusEl m) = act₂ XMinusEl (f m))
    (hH1 : ∀ m, f (act₁ H1El m) = act₂ H1El (f m))
    (hH2 : ∀ m, f (act₁ H2El m) = act₂ H2El (f m))
    (hXp : ∀ m, f (act₁ XPlusEl m) = act₂ XPlusEl (f m))
    (X : gl11Submodule R) (m : M₁) : f (act₁ X m) = act₂ X (f m) := by
  have hX : X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El +
      coeffH2 R X.1 • H2El + coeffXPlus R X.1 • XPlusEl := Subtype.ext (eq_linear_comb_gl11 X.2)
  rw [hX]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXm, hH1, hH2, hXp]

end Gl11Elements

section KacActionBasic

variable {R : Type*} [Field R] [NeZero (2 : R)]

@[simp] theorem kacAction_XMinus (lam mu : R) (p : R × R) :
    kacAction R lam mu XMinusEl p = (0, p.1) := by ext <;> simp [kacAction, XMinusEl]

@[simp] theorem kacAction_H1 (lam mu : R) (p : R × R) :
    kacAction R lam mu H1El p = (((lam + mu) / 2) * p.1, (((lam + mu) / 2) - 1) * p.2) := by
  ext <;> simp [kacAction, H1El]

@[simp] theorem kacAction_H2 (lam mu : R) (p : R × R) :
    kacAction R lam mu H2El p = (((lam - mu) / 2) * p.1, (((lam - mu) / 2) + 1) * p.2) := by
  ext <;> simp [kacAction, H2El]

@[simp] theorem kacAction_XPlus (lam mu : R) (p : R × R) :
    kacAction R lam mu XPlusEl p = (lam * p.2, 0) := by ext <;> simp [kacAction, XPlusEl]

@[simp] theorem weight1DAction_XMinus (lam mu r : R) :
    weight1DAction R lam mu XMinusEl r = 0 := by
  simp [weight1DAction, XMinusEl]

@[simp] theorem weight1DAction_H1 (lam mu r : R) :
    weight1DAction R lam mu H1El r = ((lam + mu) / 2) * r := by
  simp [weight1DAction, H1El]

@[simp] theorem weight1DAction_H2 (lam mu r : R) :
    weight1DAction R lam mu H2El r = ((lam - mu) / 2) * r := by
  simp [weight1DAction, H2El]

@[simp] theorem weight1DAction_XPlus (lam mu r : R) :
    weight1DAction R lam mu XPlusEl r = 0 := by
  simp [weight1DAction, XPlusEl]

/-- Degree-`-1` highest-weight vector criterion on `M^{λ;μ}`: `X_+(X_- v) = 0` holds iff `λ = 0`. -/
theorem kacAction_XPlus_XMinus_eq_zero_iff (lam mu : R) :
    kacAction R lam mu XPlusEl (kacAction R lam mu XMinusEl (1, 0)) = 0 ↔ lam = 0 := by
  simp

private lemma isHomogeneous_kacAction (lam mu : R) (i : ZMod 2) (X : gl11Submodule R)
    (hX : X ∈ subGrading (wittGrading R 1 1) (gl11Submodule R) i) :
    TauCeti.LinearMap.IsHomogeneous (kacAction R lam mu X) (kacGrading R) (kacGrading R) i := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro j p hp
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hc := gl11_even_coeffs X.2 hX
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_kacGrading_zero_iff] at hp
      rw [show (0 : ZMod 2) + 0 = 0 by decide, mem_kacGrading_zero_iff]; simp [kacAction, hc.1, hp]
    · rw [mem_kacGrading_one_iff] at hp
      rw [show (1 : ZMod 2) + 0 = 1 by decide, mem_kacGrading_one_iff]; simp [kacAction, hc.2, hp]
  · have hc := gl11_odd_coeffs X.2 hX
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_kacGrading_zero_iff] at hp
      rw [show (0 : ZMod 2) + 1 = 1 by decide, mem_kacGrading_one_iff]
      simp [kacAction, hc.1, hc.2, hp]
    · rw [mem_kacGrading_one_iff] at hp
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_kacGrading_zero_iff]
      simp [kacAction, hc.1, hc.2, hp]

private lemma kacAction_even (lam mu : R) {Z : gl11Submodule R}
    (hc : coeffXMinus R Z.1 = 0 ∧ coeffXPlus R Z.1 = 0) (q : R × R) :
    kacAction R lam mu Z q =
      ((coeffH1 R Z.1 * ((lam + mu) / 2) + coeffH2 R Z.1 * ((lam - mu) / 2)) * q.1,
       (coeffH1 R Z.1 * ((lam + mu) / 2 - 1) + coeffH2 R Z.1 * ((lam - mu) / 2 + 1)) * q.2) := by
  ext <;> simp [kacAction, hc.1, hc.2]

private lemma kacAction_odd (lam mu : R) {Z : gl11Submodule R}
    (hc : coeffH1 R Z.1 = 0 ∧ coeffH2 R Z.1 = 0) (q : R × R) :
    kacAction R lam mu Z q = (coeffXPlus R Z.1 * lam * q.2, coeffXMinus R Z.1 * q.1) := by
  ext <;> simp [kacAction, hc.1, hc.2]

end KacActionBasic

section KacActionAPI

variable {R : Type*} [Field R] [NeZero (2 : R)]

@[simp] theorem kacAction_H (lam mu : R) (p : R × R) :
    kacAction R lam mu HEl p = (mu * p.1, (mu - 2) * p.2) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [HEl_eq, map_sub, LinearMap.sub_apply, kacAction_H1, kacAction_H2]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> field_simp <;> ring

@[simp] theorem kacAction_E (lam mu : R) (p : R × R) :
    kacAction R lam mu EEl p = (lam * p.1, lam * p.2) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [EEl_eq, map_add, LinearMap.add_apply, kacAction_H1, kacAction_H2]
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> field_simp <;> ring

/-- Linear change of weight coordinates between `(a, b)` and `(λ, μ)` (`λ = a + b`, `μ = a - b`). -/
theorem ab_iff_lam_mu (lam mu a b : R) :
    (lam = a + b ∧ mu = a - b) ↔ (a = (lam + mu) / 2 ∧ b = (lam - mu) / 2) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  constructor <;> (rintro ⟨rfl, rfl⟩; constructor <;> field_simp <;> ring)

/-- `kacAction R lam mu` defines a `gl(1|1)`-supermodule structure on `(R × R, kacGrading R)`. -/
theorem isGl11Supermodule_kac (lam mu : R) :
    IsGl11Supermodule (kacGrading R) (kacAction R lam mu) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  refine ⟨isHomogeneous_kacAction lam mu, fun i j X Y hX hY ↦ LinearMap.ext fun p ↦ ?_⟩
  have hbr : (LieSuperalgebra.bracket (R := R)
      (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R)) X Y).1 = wittBracket R X.1 Y.1 := rfl
  rw [supercommutator_linearMap_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · have hXm := gl11_even_coeffs X.2 hX; have hYm := gl11_even_coeffs Y.2 hY
    have hbr0 : wittBracket R X.1 Y.1 = 0 := by
      rw [eq_linear_comb_gl11 X.2, eq_linear_comb_gl11 Y.2, hXm.1, hXm.2, hYm.1, hYm.2]
      simp [map_add, map_smul, wittBracket_self_of_mem_zero H1_mem_wittGrading,
        wittBracket_self_of_mem_zero H2_mem_wittGrading,
        wittBracket_skew H2_mem_wittGrading H1_mem_wittGrading]
    have hbeq : LieSuperalgebra.bracket (R := R)
        (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R)) X Y = 0 :=
      Subtype.ext (hbr.trans hbr0)
    simp only [hbeq, map_zero, LinearMap.zero_apply, koszulSign_zero_left, one_smul,
      kacAction_even lam mu hXm, kacAction_even lam mu hYm]
    ext <;> simp <;> ring
  · have hXm := gl11_even_coeffs X.2 hX; have hYm := gl11_odd_coeffs Y.2 hY
    have hbr1 : wittBracket R X.1 Y.1 =
        ((coeffH2 R X.1 - coeffH1 R X.1) * coeffXMinus R Y.1) • XMinus R +
          ((coeffH1 R X.1 - coeffH2 R X.1) * coeffXPlus R Y.1) • XPlus R := by
      conv_lhs => rw [eq_linear_comb_gl11 X.2, eq_linear_comb_gl11 Y.2]
      rw [hXm.1, hXm.2, hYm.1, hYm.2]
      simp only [zero_smul, zero_add, add_zero, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, wittBracket_H1_XMinus, wittBracket_H2_XMinus, wittBracket_H1_XPlus,
        wittBracket_H2_XPlus, smul_neg]; module
    simp only [koszulSign_zero_left, one_smul, kacAction_even lam mu hXm, kacAction_odd lam mu hYm]
    ext <;> simp only [kacAction, hbr, hbr1, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk,
      coeffH1_generators, coeffH2_generators, coeffXMinus_generators, coeffXPlus_generators,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] <;>
      field_simp <;> ring
  · have hXm := gl11_odd_coeffs X.2 hX; have hYm := gl11_even_coeffs Y.2 hY
    have hbr1 : wittBracket R X.1 Y.1 =
        ((coeffH1 R Y.1 - coeffH2 R Y.1) * coeffXMinus R X.1) • XMinus R +
          ((coeffH2 R Y.1 - coeffH1 R Y.1) * coeffXPlus R X.1) • XPlus R := by
      have hX' : X.1 ∈ wittGrading R 1 1 1 := hX; have hY' : Y.1 ∈ wittGrading R 1 1 0 := hY
      rw [wittBracket_skew hX' hY', koszulSign_zero_right, one_smul]
      conv_lhs => rw [eq_linear_comb_gl11 X.2, eq_linear_comb_gl11 Y.2]
      rw [hXm.1, hXm.2, hYm.1, hYm.2]
      simp only [zero_smul, zero_add, add_zero, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, wittBracket_H1_XMinus, wittBracket_H2_XMinus, wittBracket_H1_XPlus,
        wittBracket_H2_XPlus, smul_neg, neg_add_rev]; module
    simp only [koszulSign_zero_right, one_smul, kacAction_odd lam mu hXm, kacAction_even lam mu hYm]
    ext <;> simp only [kacAction, hbr, hbr1, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk,
      coeffH1_generators, coeffH2_generators, coeffXMinus_generators, coeffXPlus_generators,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] <;>
      field_simp <;> ring
  · have hXm := gl11_odd_coeffs X.2 hX; have hYm := gl11_odd_coeffs Y.2 hY
    have hbr0 : wittBracket R X.1 Y.1 =
        (coeffXMinus R X.1 * coeffXPlus R Y.1 + coeffXPlus R X.1 * coeffXMinus R Y.1) • E R := by
      conv_lhs => rw [eq_linear_comb_gl11 X.2, eq_linear_comb_gl11 Y.2]
      rw [hXm.1, hXm.2, hYm.1, hYm.2]
      simp only [zero_smul, zero_add, add_zero, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, wittBracket_XMinus_XMinus, wittBracket_XPlus_XPlus,
        wittBracket_XMinus_XPlus, wittBracket_XPlus_XMinus, smul_zero]; module
    have hbeq : LieSuperalgebra.bracket (R := R)
        (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R)) X Y =
        (coeffXMinus R X.1 * coeffXPlus R Y.1 + coeffXPlus R X.1 * coeffXMinus R Y.1) • EEl :=
      Subtype.ext (hbr.trans hbr0)
    simp only [hbeq, map_smul, LinearMap.smul_apply, kacAction_E, koszulSign_one_one,
      Units.neg_smul, one_smul, sub_neg_eq_add, kacAction_odd lam mu hXm,
      kacAction_odd lam mu hYm]
    ext <;> simp <;> ring

private lemma kacAction_H_sub_smul (lam mu : R) (p : R × R) :
    kacAction R lam mu HEl p - (mu - 2) • p = ((2 : R) * p.1, (0 : R)) := by
  rw [kacAction_H]; ext <;> simp; ring

omit [NeZero (2 : R)] in
private lemma inv_smul_fst_zero {c : R} (hc : c ≠ 0) :
    c⁻¹ • (c, (0 : R)) = (1, 0) :=
  Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; field_simp) (by simp)

omit [NeZero (2 : R)] in
private lemma span_one_zero_eq_top {N : Submodule R (R × R)}
    (h10 : (1, (0 : R)) ∈ N) (h01 : ((0 : R), 1) ∈ N) : N = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, y⟩ _
  have hcomb : x • (1, (0 : R)) + y • (0, (1 : R)) = (x, y) := Prod.ext (by simp) (by simp)
  rw [← hcomb]; exact N.add_mem (N.smul_mem x h10) (N.smul_mem y h01)

/-- For `λ ≠ 0`, the Kac module `M^{λ;μ}` is irreducible (`IsSimpleGl11Module`). -/
theorem kac_irreducible_of_ne_zero (lam mu : R) (hlam : lam ≠ 0) :
    IsSimpleGl11Module (kacAction R lam mu) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  refine ⟨⟨(0, 0), (1, 0), by simp⟩, fun N hN ↦ ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨p, hpN, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hsub : ((2 : R) * p.1, (0 : R)) ∈ N := by
      rw [← kacAction_H_sub_smul lam mu p]
      exact N.sub_mem (hN HEl p hpN) (N.smul_mem (mu - 2) hpN)
    have hfst_mem : (p.1, 0) ∈ N := by
      have hsm := N.smul_mem (2⁻¹ : R) hsub
      have heq : (2⁻¹ : R) • ((2 : R) * p.1, (0 : R)) = (p.1, 0) :=
        Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; field_simp) (by simp)
      rwa [heq] at hsm
    have hsnd_mem : (0, p.2) ∈ N := by
      have hd := N.sub_mem hpN hfst_mem
      have heq : p - (p.1, (0 : R)) = (0, p.2) := Prod.ext (by simp) (by simp)
      rwa [heq] at hd
    have h10 : (1, 0) ∈ N := by
      by_cases hp1 : p.1 = 0
      · have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp1 h)
        have hXp := hN XPlusEl (0, p.2) hsnd_mem; rw [kacAction_XPlus] at hXp
        have hsm := N.smul_mem ((lam * p.2)⁻¹) hXp
        rwa [inv_smul_fst_zero (mul_ne_zero hlam hp2)] at hsm
      · have hsm := N.smul_mem p.1⁻¹ hfst_mem; rwa [inv_smul_fst_zero hp1] at hsm
    have h01 : (0, 1) ∈ N := by
      have hXm := hN XMinusEl (1, 0) h10; rwa [kacAction_XMinus] at hXm
    exact span_one_zero_eq_top h10 h01

end KacActionAPI

/-- For `λ = 0`, `Span(X_- v) = {(0, y) | y ∈ R}` is the `1`-dimensional `gl(1|1)`-invariant
socle of `M^{0;μ}`. -/
def kacZeroSocle (R : Type*) [CommRing R] : Submodule R (R × R) :=
  LinearMap.ker (LinearMap.fst R R R)

section KacZeroAPI
variable {R : Type*} [Field R] [NeZero (2 : R)]

theorem kacZeroSocle_invariant (mu : R) :
    IsGl11Invariant (kacAction R 0 mu) (kacZeroSocle R) := by
  intro X p hp; rw [kacZeroSocle, LinearMap.mem_ker, LinearMap.fst_apply] at hp ⊢
  simp [kacAction, hp]

omit [NeZero (2 : R)] in
theorem finrank_kacZeroSocle : Module.finrank R (kacZeroSocle R) = 1 := by
  have e : kacZeroSocle R ≃ₗ[R] R :=
    { toFun := fun p ↦ p.1.2, invFun := fun y ↦ ⟨(0, y), rfl⟩,
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl), right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

theorem kacZero_unique_proper_submodule (mu : R) {N : Submodule R (R × R)}
    (hN : IsGl11Invariant (kacAction R 0 mu) N) (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    N = kacZeroSocle R := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hle : N ≤ kacZeroSocle R := by
    intro p hpN; rw [kacZeroSocle, LinearMap.mem_ker, LinearMap.fst_apply]; by_contra hp1
    have hsub : ((2 : R) * p.1, (0 : R)) ∈ N := by
      rw [← kacAction_H_sub_smul 0 mu p]; exact N.sub_mem (hN HEl p hpN) (N.smul_mem (mu - 2) hpN)
    have h10 : (1, 0) ∈ N := by
      have hsm := N.smul_mem ((2 * p.1)⁻¹) hsub
      rwa [inv_smul_fst_zero (mul_ne_zero h2 hp1)] at hsm
    have h01 : (0, 1) ∈ N := by
      have hXm := hN XMinusEl (1, 0) h10; rwa [kacAction_XMinus] at hXm
    exact htop (span_one_zero_eq_top h10 h01)
  obtain ⟨p, hpN, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hp1 : p.1 = 0 := hle hpN
  have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp1 h)
  have h01 : (0, 1) ∈ N := by
    have hsm := N.smul_mem p.2⁻¹ hpN
    have heq : p.2⁻¹ • p = (0, 1) :=
      Prod.ext (by simp [hp1]) (by simp only [Prod.smul_snd, smul_eq_mul]; field_simp)
    rwa [heq] at hsm
  refine le_antisymm hle fun q hq ↦ ?_
  have hq1 : q.1 = 0 := hq
  have hcomb : q.2 • (0, (1 : R)) = q := Prod.ext (by simp [hq1]) (by simp)
  rw [← hcomb]; exact N.smul_mem q.2 h01

/-- When `λ = 0`, `M^{0;μ}` is indecomposable (`IsIndecomposableGl11Module`). -/
theorem kac_indecomposable_of_eq_zero (mu : R) :
    IsIndecomposableGl11Module (kacAction R 0 mu) := by
  refine ⟨⟨(0, 0), (1, 0), by simp⟩, ?_⟩
  rintro ⟨N₁, N₂, hN₁, hN₂, hne1, hne2, hcompl⟩
  have htop1 : N₁ ≠ ⊤ := fun ht ↦ hne2 (by have := hcompl.inf_eq_bot; rwa [ht, top_inf_eq] at this)
  have htop2 : N₂ ≠ ⊤ := fun ht ↦ hne1 (by have := hcompl.inf_eq_bot; rwa [ht, inf_top_eq] at this)
  have hbot : kacZeroSocle R = ⊥ := by
    have := hcompl.inf_eq_bot
    rwa [kacZero_unique_proper_submodule mu hN₁ hne1 htop1,
      kacZero_unique_proper_submodule mu hN₂ hne2 htop2, inf_idem] at this
  have h1 := finrank_kacZeroSocle (R := R); rw [hbot, finrank_bot] at h1; omega

/-- The quotient `irr(M^{0;μ}) = M^{0;μ} / Span(X_- v)` is `1`-dimensional and `gl(1|1)`-equivariant
to `V^{0;μ}` (`weight1DAction R 0 mu`). -/
theorem kac_zero_quotient_equiv_weight1D (mu : R) :
    ∃ e : ((R × R) ⧸ kacZeroSocle R) ≃ₗ[R] R,
      Module.finrank R ((R × R) ⧸ kacZeroSocle R) = 1 ∧
      ∀ (X : gl11Submodule R) (p : R × R),
        e (Submodule.Quotient.mk (kacAction R 0 mu X p)) =
          weight1DAction R 0 mu X (e (Submodule.Quotient.mk p)) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  let f : (R × R) →ₗ[R] R := LinearMap.fst R R R
  let e : ((R × R) ⧸ kacZeroSocle R) ≃ₗ[R] R :=
    (Submodule.quotEquivOfEq (kacZeroSocle R) (LinearMap.ker f) rfl).trans
      (f.quotKerEquivOfSurjective fun x ↦ ⟨(x, 0), rfl⟩)
  have he_mk : ∀ q : R × R, e (Submodule.Quotient.mk q) = q.1 := fun _ ↦ rfl
  refine ⟨e, by rw [e.finrank_eq, Module.finrank_self], fun X p ↦ ?_⟩
  rw [he_mk, he_mk]
  simp only [kacAction, weight1DAction, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; field_simp; ring

end KacZeroAPI

section DualAndAdjointGl11

/-- Contragredient `gl(1|1)`-action on the dual space `Module.Dual R (R × R)` of `M^{λ;μ}`:
for `X = X_0 + X_1`, `(X • φ)(p) = -φ(X_0 p) + φ(X_1 (p.1, -p.2))`, incorporating the Koszul sign
`-(-1)^{|X||φ|}` on homogeneous components `v^* = fst` (even) and `(X_- v)^* = snd` (odd). -/
noncomputable def kacDualAction (R : Type*) [Field R] [NeZero (2 : R)] (lam mu : R) :
    gl11Submodule R →ₗ[R] (Module.Dual R (R × R) →ₗ[R] Module.Dual R (R × R)) :=
  let sgn : (R × R) →ₗ[R] (R × R) :=
    (LinearMap.fst R R R).prod (-LinearMap.snd R R R)
  LinearMap.mk₂ R
    (fun X φ ↦
      -φ.comp (kacAction R lam mu (gl11Part 0 X)) +
        φ.comp ((kacAction R lam mu (gl11Part 1 X)).comp sgn))
    (fun X Y φ ↦ LinearMap.ext fun p ↦ by
      have hp0 : gl11Part 0 (X + Y) = gl11Part 0 X + gl11Part 0 Y :=
        Subtype.ext (map_add _ X.1 Y.1)
      have hp1 : gl11Part 1 (X + Y) = gl11Part 1 X + gl11Part 1 Y :=
        Subtype.ext (map_add _ X.1 Y.1)
      rw [hp0, hp1]
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; ring)
    (fun c X φ ↦ LinearMap.ext fun p ↦ by
      have hp0 : gl11Part 0 (c • X) = c • gl11Part 0 X := Subtype.ext (map_smul _ c X.1)
      have hp1 : gl11Part 1 (c • X) = c • gl11Part 1 X := Subtype.ext (map_smul _ c X.1)
      rw [hp0, hp1]
      simp only [map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_comp, LinearMap.add_apply, LinearMap.neg_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_comp, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul]; ring)

/-- The 1-dimensional submodule `Span(v^*) ≤ (M^{0;μ})^*` spanned by the highest-weight dual
vector `v^* = LinearMap.fst R R R` (equivalently, functionals vanishing on `X_- v = (0, 1)`). -/
def kacDualZeroSocle (R : Type*) [Field R] : Submodule R (Module.Dual R (R × R)) :=
  Submodule.span R {LinearMap.fst R R R}

/-- Adjoint action `[X, ·]` of `gl(1|1)` on itself. -/
noncomputable def gl11AdjointAction (R : Type*) [CommRing R] :
    gl11Submodule R →ₗ[R] (gl11Submodule R →ₗ[R] gl11Submodule R) :=
  LieSuperalgebra.bracket (R := R) (ℒ := subGrading (wittGrading R 1 1) (gl11Submodule R))

/-- Maximal `3`-dimensional ideal `sl(1|1) = Span(X_-, E, X_+)` inside `gl(1|1)`. -/
@[expose]
noncomputable def sl11Submodule (R : Type*) [CommRing R] : Submodule R (gl11Submodule R) :=
  Submodule.span R {XMinusEl (R := R), EEl (R := R), XPlusEl (R := R)}

section DualBasic

variable {R : Type*} [Field R] [NeZero (2 : R)]

omit [NeZero (2 : R)] in
private lemma dual_decompose (φ : Module.Dual R (R × R)) :
    φ = φ (1, 0) • LinearMap.fst R R R + φ (0, 1) • LinearMap.snd R R R :=
  LinearMap.ext fun ⟨x, y⟩ ↦ by
    have hxy : (x, y) = x • ((1 : R), (0 : R)) + y • ((0 : R), (1 : R)) := by ext <;> simp
    have happ : φ (x, y) = x * φ (1, 0) + y * φ (0, 1) := by
      conv_lhs => rw [hxy]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [happ]; simp [mul_comm]

private lemma kacDualAction_apply (lam mu : R) (X : gl11Submodule R) (φ : Module.Dual R (R × R))
    (x y : R) :
    kacDualAction R lam mu X φ (x, y) =
      -φ (kacAction R lam mu (gl11Part 0 X) (x, y)) +
        φ (kacAction R lam mu (gl11Part 1 X) (x, -y)) := rfl

private lemma kacDualAction_XMinus_fst (lam mu : R) :
    kacDualAction R lam mu XMinusEl (LinearMap.fst R R R) = 0 := by
  have hp0 : gl11Part 0 (XMinusEl (R := R)) = 0 :=
    Subtype.ext (proj_of_mem_ne _ XMinus_mem_wittGrading (by decide))
  have hp1 : gl11Part 1 (XMinusEl (R := R)) = XMinusEl :=
    Subtype.ext (proj_of_mem_same _ XMinus_mem_wittGrading)
  exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [kacDualAction_apply, hp0, hp1]

private lemma kacDualAction_XMinus_snd (lam mu : R) :
    kacDualAction R lam mu XMinusEl (LinearMap.snd R R R) = LinearMap.fst R R R := by
  have hp0 : gl11Part 0 (XMinusEl (R := R)) = 0 :=
    Subtype.ext (proj_of_mem_ne _ XMinus_mem_wittGrading (by decide))
  have hp1 : gl11Part 1 (XMinusEl (R := R)) = XMinusEl :=
    Subtype.ext (proj_of_mem_same _ XMinus_mem_wittGrading)
  exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [kacDualAction_apply, hp0, hp1]

/-- For `λ = 0`, `Span(v^*)` is `gl(1|1)`-invariant inside `(M^{0;μ})^*`. -/
theorem kacDualZeroSocle_invariant (mu : R) :
    IsGl11Invariant (kacDualAction R 0 mu) (kacDualZeroSocle R) := by
  have h10 : gl11Part 0 (H1El (R := R)) = H1El :=
    Subtype.ext (proj_of_mem_same _ H1_mem_wittGrading)
  have h11 : gl11Part 1 (H1El (R := R)) = 0 :=
    Subtype.ext (proj_of_mem_ne _ H1_mem_wittGrading (by decide))
  have h20 : gl11Part 0 (H2El (R := R)) = H2El :=
    Subtype.ext (proj_of_mem_same _ H2_mem_wittGrading)
  have h21 : gl11Part 1 (H2El (R := R)) = 0 :=
    Subtype.ext (proj_of_mem_ne _ H2_mem_wittGrading (by decide))
  have hp0 : gl11Part 0 (XPlusEl (R := R)) = 0 :=
    Subtype.ext (proj_of_mem_ne _ XPlus_mem_wittGrading (by decide))
  have hp1 : gl11Part 1 (XPlusEl (R := R)) = XPlusEl :=
    Subtype.ext (proj_of_mem_same _ XPlus_mem_wittGrading)
  have hfH1 : kacDualAction R 0 mu H1El (LinearMap.fst R R R) =
      (-(mu / 2)) • LinearMap.fst R R R :=
    LinearMap.ext fun ⟨x, y⟩ ↦ by simp [kacDualAction_apply, h10, h11]
  have hfH2 : kacDualAction R 0 mu H2El (LinearMap.fst R R R) =
      (mu / 2) • LinearMap.fst R R R :=
    LinearMap.ext fun ⟨x, y⟩ ↦ by simp [kacDualAction_apply, h20, h21]; ring
  have hfXp : kacDualAction R 0 mu XPlusEl (LinearMap.fst R R R) = 0 :=
    LinearMap.ext fun ⟨x, y⟩ ↦ by simp [kacDualAction_apply, hp0, hp1]
  intro X φ hφ
  rw [kacDualZeroSocle, Submodule.mem_span_singleton] at hφ ⊢
  obtain ⟨c, rfl⟩ := hφ
  rw [map_smul]
  have hX : X = coeffXMinus R X.1 • XMinusEl + coeffH1 R X.1 • H1El +
      coeffH2 R X.1 • H2El + coeffXPlus R X.1 • XPlusEl := Subtype.ext (eq_linear_comb_gl11 X.2)
  rw [hX]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    kacDualAction_XMinus_fst, hfH1, hfH2, hfXp, smul_zero, zero_add, add_zero, smul_smul,
    ← add_smul]
  exact ⟨_, rfl⟩

end DualBasic

section DualAndAdjointProofs

variable {R : Type*} [Field R] [NeZero (2 : R)]

private lemma kacDualAction_H_apply (lam mu : R) (φ : Module.Dual R (R × R)) :
    kacDualAction R lam mu HEl φ =
      (-(mu * φ (1, 0))) • LinearMap.fst R R R +
        ((2 - mu) * φ (0, 1)) • LinearMap.snd R R R := by
  have hH0 : H R ∈ wittGrading R 1 1 0 :=
    (wittGrading R 1 1 0).sub_mem H1_mem_wittGrading H2_mem_wittGrading
  have hp0 : gl11Part 0 (HEl (R := R)) = HEl := Subtype.ext (proj_of_mem_same _ hH0)
  have hp1 : gl11Part 1 (HEl (R := R)) = 0 := Subtype.ext (proj_of_mem_ne _ hH0 (by decide))
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have hd := LinearMap.congr_fun (dual_decompose φ) (kacAction R lam mu HEl (x, y))
  rw [kacDualAction_apply, hp0, hp1, map_zero, LinearMap.zero_apply, map_zero, add_zero, hd]
  simp only [kacAction_H, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]; ring

/-- `Span(v^*)` has dimension `1` and is the unique nontrivial proper `gl(1|1)`-submodule of
`(M^{0;μ})^*`. -/
theorem kacDualZero_unique_proper_submodule (mu : R) {N : Submodule R (Module.Dual R (R × R))}
    (hN : IsGl11Invariant (kacDualAction R 0 mu) N) (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    N = kacDualZeroSocle R := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hle : N ≤ kacDualZeroSocle R := by
    intro φ hφN
    rw [kacDualZeroSocle, Submodule.mem_span_singleton]
    by_cases h01 : φ (0, 1) = 0
    · have hφ_eq : φ (1, 0) • LinearMap.fst R R R = φ := by
        conv_rhs => rw [dual_decompose φ]; rw [h01, zero_smul, add_zero]
      exact ⟨φ (1, 0), hφ_eq⟩
    · exfalso; apply htop; rw [eq_top_iff]; intro ψ _
      have hcomb : kacDualAction R 0 mu HEl φ + mu • φ =
          (2 * φ (0, 1)) • LinearMap.snd R R R :=
        LinearMap.ext fun ⟨x, y⟩ ↦ by
          have hd := LinearMap.congr_fun (dual_decompose φ) (x, y)
          rw [LinearMap.add_apply, kacDualAction_H_apply, LinearMap.smul_apply, hd]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, smul_eq_mul]; ring
      have hsnd_mem : LinearMap.snd R R R ∈ N := by
        have hmem := N.add_mem (hN HEl φ hφN) (N.smul_mem mu hφN)
        rw [hcomb] at hmem
        have hsm := N.smul_mem ((2 * φ (0, 1))⁻¹) hmem
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h2 h01), one_smul] at hsm
      have hfst_mem : LinearMap.fst R R R ∈ N := by
        rw [← kacDualAction_XMinus_snd (R := R) 0 mu]
        exact hN XMinusEl _ hsnd_mem
      rw [dual_decompose ψ]
      exact N.add_mem (N.smul_mem _ hfst_mem) (N.smul_mem _ hsnd_mem)
  obtain ⟨φ, hφN, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hφN)
  have hc0 : c ≠ 0 := fun h ↦ hφ0 (by rw [← hc, h, zero_smul])
  have hfst : LinearMap.fst R R R ∈ N := by
    have hsm := N.smul_mem c⁻¹ hφN
    rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
  exact le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfst))

/-- The dual `(M^{0;μ})^*` of the indecomposable module `M^{0;μ}` is an indecomposable
`gl(1|1)`-module whose unique nontrivial proper submodule is `Span(v^*)`. -/
theorem kacDual_indecomposable_of_eq_zero (mu : R) :
    IsIndecomposableGl11Module (kacDualAction R 0 mu) := by
  have hfst_ne : LinearMap.fst R R R ≠ 0 := fun h ↦
    one_ne_zero (α := R) (by simpa using LinearMap.congr_fun h (1, 0))
  refine ⟨⟨0, LinearMap.fst R R R, hfst_ne.symm⟩, ?_⟩
  rintro ⟨N₁, N₂, hN₁, hN₂, hne1, hne2, hcompl⟩
  have htop1 : N₁ ≠ ⊤ := fun ht ↦ hne2 (by have := hcompl.inf_eq_bot; rwa [ht, top_inf_eq] at this)
  have htop2 : N₂ ≠ ⊤ := fun ht ↦ hne1 (by have := hcompl.inf_eq_bot; rwa [ht, inf_top_eq] at this)
  have hbot : kacDualZeroSocle R = ⊥ := by
    have := hcompl.inf_eq_bot
    rwa [kacDualZero_unique_proper_submodule mu hN₁ hne1 htop1,
      kacDualZero_unique_proper_submodule mu hN₂ hne2 htop2, inf_idem] at this
  exact hfst_ne ((Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _)))

end DualAndAdjointProofs

section AdjointProofs

variable {R : Type*} [Field R]

/-- Adjoint gluing diagram of `gl(1|1)` under `X_-` and `X_+`:
`[X_-, H] = 2 X_-`, `[X_+, H] = -2 X_+`, `[X_+, X_-] = E`, `[X_-, X_+] = E`,
and `[X_-, E] = [X_+, E] = 0`. -/
theorem gl11_adjoint_diagram :
    gl11AdjointAction R XMinusEl HEl = (2 : R) • XMinusEl ∧
    gl11AdjointAction R XPlusEl HEl = -((2 : R) • XPlusEl) ∧
    gl11AdjointAction R XPlusEl XMinusEl = EEl ∧
    gl11AdjointAction R XMinusEl XPlusEl = EEl ∧
    gl11AdjointAction R XMinusEl EEl = 0 ∧
    gl11AdjointAction R XPlusEl EEl = 0 := by
  have hH0 : H R ∈ wittGrading R 1 1 0 :=
    (wittGrading R 1 1 0).sub_mem H1_mem_wittGrading H2_mem_wittGrading
  have hE0 : E R ∈ wittGrading R 1 1 0 :=
    (wittGrading R 1 1 0).add_mem H1_mem_wittGrading H2_mem_wittGrading
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext wittBracket_XPlus_XMinus,
    Subtype.ext wittBracket_XMinus_XPlus, Subtype.ext ?_, Subtype.ext ?_⟩
  · change wittBracket R (XMinus R) (H R) = (2 : R) • XMinus R
    rw [wittBracket_skew XMinus_mem_wittGrading hH0, koszulSign_zero_right, one_smul,
      wittBracket_H_XMinus, neg_neg]
  · change wittBracket R (XPlus R) (H R) = -((2 : R) • XPlus R)
    rw [wittBracket_skew XPlus_mem_wittGrading hH0, koszulSign_zero_right, one_smul,
      wittBracket_H_XPlus]
  · change wittBracket R (XMinus R) (E R) = 0
    rw [wittBracket_skew XMinus_mem_wittGrading hE0, koszulSign_zero_right, one_smul,
      wittBracket_E_XMinus, neg_zero]
  · change wittBracket R (XPlus R) (E R) = 0
    rw [wittBracket_skew XPlus_mem_wittGrading hE0, koszulSign_zero_right, one_smul,
      wittBracket_E_XPlus, neg_zero]

private lemma mem_sl11Submodule_iff (Y : gl11Submodule R) :
    Y ∈ sl11Submodule R ↔ coeffH1 R Y.1 = coeffH2 R Y.1 := by
  constructor
  · refine Submodule.span_induction (fun Z hZ ↦ ?_) (by simp)
      (fun A B _ _ hA hB ↦ by simp [hA, hB])
      (fun c A _ hA ↦ by simp [hA])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl <;> simp [EEl, E]
  · intro hEq
    have hY : Y = coeffXMinus R Y.1 • XMinusEl + coeffH1 R Y.1 • EEl +
        coeffXPlus R Y.1 • XPlusEl := Subtype.ext <| by
      conv_lhs => rw [eq_linear_comb_gl11 Y.2]
      rw [hEq]; simp only [Submodule.coe_add, Submodule.coe_smul, XMinusEl_coe, XPlusEl_coe,
        EEl, E, smul_add]; abel
    rw [hY]
    exact (sl11Submodule R).add_mem
      ((sl11Submodule R).add_mem
        ((sl11Submodule R).smul_mem _ (Submodule.subset_span (by simp)))
        ((sl11Submodule R).smul_mem _ (Submodule.subset_span (by simp))))
      ((sl11Submodule R).smul_mem _ (Submodule.subset_span (by simp)))

private lemma supertrace_wittBracket_eq (X Y : gl11Submodule R) :
    coeffH1 R (wittBracket R X.1 Y.1) = coeffH2 R (wittBracket R X.1 Y.1) := by
  have hH11 : wittBracket R (H1 R) (H1 R) = 0 := wittBracket_self_of_mem_zero H1_mem_wittGrading
  have hH22 : wittBracket R (H2 R) (H2 R) = 0 := wittBracket_self_of_mem_zero H2_mem_wittGrading
  have hH21 : wittBracket R (H2 R) (H1 R) = 0 := by
    ext z; simp [wittBracket_skew H2_mem_wittGrading H1_mem_wittGrading]
  have hXH1 : wittBracket R (XMinus R) (H1 R) = XMinus R := by
    ext z; simp [wittBracket_skew XMinus_mem_wittGrading H1_mem_wittGrading]
  have hXH2 : wittBracket R (XMinus R) (H2 R) = -XMinus R := by
    ext z; simp [wittBracket_skew XMinus_mem_wittGrading H2_mem_wittGrading]
  have hXPH1 : wittBracket R (XPlus R) (H1 R) = -XPlus R := by
    ext z; simp [wittBracket_skew XPlus_mem_wittGrading H1_mem_wittGrading]
  have hXPH2 : wittBracket R (XPlus R) (H2 R) = XPlus R := by
    ext z; simp [wittBracket_skew XPlus_mem_wittGrading H2_mem_wittGrading]
  rw [eq_linear_comb_gl11 X.2, eq_linear_comb_gl11 Y.2]
  simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    wittBracket_XMinus_XMinus, wittBracket_XPlus_XPlus, wittBracket_H1_H2,
    wittBracket_H1_XMinus, wittBracket_H2_XMinus, wittBracket_H1_XPlus, wittBracket_H2_XPlus,
    wittBracket_XPlus_XMinus, wittBracket_XMinus_XPlus, hH11, hH22, hH21, hXH1, hXH2, hXPH1,
    hXPH2, E, map_neg, smul_eq_mul, coeffH1_generators, coeffH2_generators]
  ring

/-- `sl(1|1) = Span(X_-, E, X_+)` is an adjoint-invariant ideal of dimension `3` in `gl(1|1)`. -/
theorem sl11Submodule_invariant_and_finrank :
    IsGl11Invariant (gl11AdjointAction R) (sl11Submodule R) ∧
      Module.finrank R (sl11Submodule R) = 3 := by
  refine ⟨fun X Y _ ↦ (mem_sl11Submodule_iff _).mpr (supertrace_wittBracket_eq X Y), ?_⟩
  let b : Module.Basis (Fin 3) R (sl11Submodule R) :=
    Module.Basis.ofEquivFun
      { toFun := fun Y ↦ ![coeffXMinus R Y.1.1, coeffH1 R Y.1.1, coeffXPlus R Y.1.1]
        invFun := fun c ↦
          ⟨c 0 • XMinusEl + c 1 • EEl + c 2 • XPlusEl,
            (mem_sl11Submodule_iff _).mpr (by simp [EEl, E])⟩
        left_inv := fun Y ↦ Subtype.ext <| Subtype.ext <| by
          have hEq := (mem_sl11Submodule_iff Y.1).mp Y.2
          conv_rhs => rw [eq_linear_comb_gl11 Y.1.2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hEq,
            Submodule.coe_add, Submodule.coe_smul, XMinusEl_coe, XPlusEl_coe, EEl, E, smul_add]
          abel
        right_inv := fun c ↦ by
          ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, EEl, E]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end AdjointProofs

end DualAndAdjointGl11

end Gl11Representations

end
end Papers.arxiv_2603_08280
