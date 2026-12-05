module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import Papers.arxiv_2602_12516.Algebras3D
public import Papers.arxiv_2602_12516.Defs

/-!
# Classification of 3-Dimensional Jacobi Novikov-Poisson Algebras

This module formalizes all 23 families `(J1)`–`(J23)` of Proposition 2.11 of `arXiv:2602.12516`,
the counterexample showing incompleteness of `(J8)`–`(J23)` on `Alg3C4`, and the complete
Jordan-normal-form classification of 3-dimensional complex Jacobi Novikov-Poisson algebras.

## Main declarations
- `circ3DJ1`–`circ3DJ23`, `circ3DJ3_equiv_circ3DJ4`: all 23 families of Proposition 2.11.
- `circ3DCounterexample`, `not_equiv_paper_3dim_list`, `prop_3dim_counterexample`: counterexample
  to the completeness of `(J8)`–`(J23)` on `Alg3C4`.
- `circ3DC4Diag`, `circ3DC4Jordan`, `classification_3dim_on_C1`, `classification_3dim_on_C2`,
  `classification_3dim_on_C3`, `classification_3dim_on_C4`, `classification_3dim_repaired`.

## Source correspondence
- Proposition 2.11 (`\label{3-dim-classi}`, lines 861–946 of `arXiv:2602.12516`): `circ3DJ1`–
  `circ3DJ23` and `classification_3dim_on_C1`–`classification_3dim_on_C3`.

## Formalization Notes
- Proposition 2.11 on `(C4)` omits families where the induced endomorphism on `span {e₂, e₃}` has
  eigenvalues other than `0, 1`, e.g. `circ3DCounterexample` (`prop_3dim_counterexample`); the full
  classification is given by `classification_3dim_on_C4` and `classification_3dim_repaired`.
- Family `(J3)` on `(C1)` is isomorphic to `(J4)` (`circ3DJ3_equiv_circ3DJ4`).
-/

public section

namespace Papers.arxiv_2602_12516

/-! ### 1. The Twenty-Three Families `(J1)`–`(J23)` of Proposition 2.11 -/

private def mkBilin3 {A : Type*} [CommRing A] [Algebra ℂ A] (f : A → A → A)
    (h1 : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b := by intros; ext <;> simp <;> ring)
    (h2 : ∀ (c : ℂ) a b, f (c • a) b = c • f a b := by intros; ext <;> simp <;> ring)
    (h3 : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂ := by intros; ext <;> simp <;> ring)
    (h4 : ∀ (c : ℂ) a b, f a (c • b) = c • f a b := by intros; ext <;> simp <;> ring) :
    A →ₗ[ℂ] A →ₗ[ℂ] A := LinearMap.mk₂ ℂ f h1 h2 h3 h4

private def mkDeriv3 {A : Type} [CommRing A] [Algebra ℂ A] (f : A → A)
    (h1 : ∀ a b, f (a + b) = f a + f b := by intros; ext <;> simp <;> ring)
    (h2 : ∀ (c : ℂ) a, f (c • a) = c • f a := by intros; ext <;> simp <;> ring)
    (h3 : ∀ a b, f (a * b) = a • f b + b • f a := by intros; ext <;> simp <;> ring) :
    Derivation ℂ A A := Derivation.mk' { toFun := f, map_add' := h1, map_smul' := h2 } h3

/-- Unified constructor for JNPA products on `Alg3C1`. -/
def mkCirc3DC1 (k₁ k₂ k₃ u₂ u₃ : ℂ) : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1 :=
  mkBilin3 (fun a b ↦ ⟨k₁ * a.x * b.x, a.x * (u₂ * b.x + k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (u₂ * b.x + k₂ * b.y) +
        k₁ * a.z * b.x⟩)

@[simp] theorem mkCirc3DC1_apply (k₁ k₂ k₃ u₂ u₃ : ℂ) (a b : Alg3C1) :
    mkCirc3DC1 k₁ k₂ k₃ u₂ u₃ a b = ⟨k₁ * a.x * b.x, a.x * (u₂ * b.x + k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (u₂ * b.x + k₂ * b.y) +
        k₁ * a.z * b.x⟩ := by rfl

/-- Every `mkCirc3DC1` product defines a Jacobi Novikov-Poisson algebra on `Alg3C1`. -/
theorem isJacobiNovikovPoisson_mkCirc3DC1 (k₁ k₂ k₃ u₂ u₃ : ℂ) :
    IsJacobiNovikovPoisson (mkCirc3DC1 k₁ k₂ k₃ u₂ u₃) := by
  let P := mkDeriv3 fun b : Alg3C1 ↦ ⟨0, (k₂ - k₁) * b.y, (k₃ - u₂) * b.y + 2 * (k₂ - k₁) * b.z⟩
  rw [show mkCirc3DC1 k₁ k₂ k₃ u₂ u₃ = shiftMul ⟨k₁, u₂, u₃⟩ (derivationJNPA P) by
    ext a b <;> simp [P, mkDeriv3] <;> ring]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA P ⟨k₁, u₂, u₃⟩

/-- Family `(J1)` of Proposition 2.11 on `Alg3C1`. -/
def circ3DJ1 (k₁ k₂ k₃ : ℂ) : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1 := mkCirc3DC1 k₁ k₂ k₃ 0 0
/-- Family `(J2)` of Proposition 2.11 on `Alg3C1`. -/
def circ3DJ2 (k₁ k₂ k₃ : ℂ) : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1 := mkCirc3DC1 k₁ k₂ k₃ 0 1
/-- Family `(J3)` of Proposition 2.11 on `Alg3C1`. -/
def circ3DJ3 (k₁ k₂ k₃ : ℂ) : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1 := mkCirc3DC1 k₁ k₂ k₃ 1 1
/-- Family `(J4)` of Proposition 2.11 on `Alg3C1`. -/
def circ3DJ4 (k₁ k₂ k₃ : ℂ) : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1 := mkCirc3DC1 k₁ k₂ k₃ 1 0

@[simp] theorem circ3DJ1_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C1) :
    circ3DJ1 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x, a.x * (k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (k₂ * b.y) + k₁ * a.z * b.x⟩ := by
  simp [circ3DJ1]

@[simp] theorem circ3DJ2_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C1) :
    circ3DJ2 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x, a.x * (k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (b.x + k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (k₂ * b.y) + k₁ * a.z * b.x⟩ := by
  simp [circ3DJ2]

@[simp] theorem circ3DJ3_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C1) :
    circ3DJ3 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x, a.x * (b.x + k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (b.x + k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (b.x + k₂ * b.y) +
        k₁ * a.z * b.x⟩ := by simp [circ3DJ3]

@[simp] theorem circ3DJ4_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C1) :
    circ3DJ4 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x, a.x * (b.x + k₂ * b.y) + k₁ * a.y * b.x,
      a.x * (k₃ * b.y + (2 * k₂ - k₁) * b.z) + a.y * (b.x + k₂ * b.y) + k₁ * a.z * b.x⟩ := by
  simp [circ3DJ4]

theorem isJacobiNovikovPoisson_circ3DJ1 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ1 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC1 ..
theorem isJacobiNovikovPoisson_circ3DJ2 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ2 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC1 ..
theorem isJacobiNovikovPoisson_circ3DJ3 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ3 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC1 ..
theorem isJacobiNovikovPoisson_circ3DJ4 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ4 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC1 ..

/-- Every `(J3)` algebra is isomorphic to a `(J4)` algebra via `e₂ ↦ e₂ - e₃`. -/
noncomputable def circ3DJ3_equiv_circ3DJ4 (k₁ k₂ k₃ : ℂ) :
    JacobiNovikovPoissonEquiv ℂ (circ3DJ3 k₁ k₂ k₃) (circ3DJ4 k₁ k₂ (k₃ + k₂ - k₁)) where
  toAlgEquiv := Alg3C1.autEquiv 1 (-1) one_ne_zero
  map_circ' a b := by ext <;> simp; ring

/-- Unified constructor for JNPA products on `Alg3C2`. -/
def mkCirc3DC2 (k₁ k₂ k₃ u₃ : ℂ) : Alg3C2 →ₗ[ℂ] Alg3C2 →ₗ[ℂ] Alg3C2 :=
  mkBilin3 (fun a b ↦ ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (u₃ * b.x + k₃ * b.z) + k₁ * a.z * b.x⟩)

@[simp] theorem mkCirc3DC2_apply (k₁ k₂ k₃ u₃ : ℂ) (a b : Alg3C2) :
    mkCirc3DC2 k₁ k₂ k₃ u₃ a b = ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (u₃ * b.x + k₃ * b.z) + k₁ * a.z * b.x⟩ := by rfl

/-- Every `mkCirc3DC2` product defines a Jacobi Novikov-Poisson algebra on `Alg3C2`. -/
theorem isJacobiNovikovPoisson_mkCirc3DC2 (k₁ k₂ k₃ u₃ : ℂ) :
    IsJacobiNovikovPoisson (mkCirc3DC2 k₁ k₂ k₃ u₃) := by
  let P := mkDeriv3 fun b : Alg3C2 ↦ ⟨0, 0, (k₃ - k₁) * b.z⟩
  rw [show mkCirc3DC2 k₁ k₂ k₃ u₃ = shiftMul ⟨k₁, k₂, u₃⟩ (derivationJNPA P) by
    ext a b <;> simp [P, mkDeriv3] <;> ring]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA P ⟨k₁, k₂, u₃⟩

/-- Family `(J5)` of Proposition 2.11 on `Alg3C2`. -/
def circ3DJ5 (k₁ k₂ k₃ : ℂ) : Alg3C2 →ₗ[ℂ] Alg3C2 →ₗ[ℂ] Alg3C2 := mkCirc3DC2 k₁ k₂ k₃ 1
/-- Family `(J6)` of Proposition 2.11 on `Alg3C2`. -/
def circ3DJ6 (k₁ k₂ k₃ : ℂ) : Alg3C2 →ₗ[ℂ] Alg3C2 →ₗ[ℂ] Alg3C2 := mkCirc3DC2 k₁ k₂ k₃ 0

@[simp] theorem circ3DJ5_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C2) :
    circ3DJ5 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (b.x + k₃ * b.z) + k₁ * a.z * b.x⟩ := by simp [circ3DJ5]

@[simp] theorem circ3DJ6_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C2) :
    circ3DJ6 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (k₃ * b.z) + k₁ * a.z * b.x⟩ := by simp [circ3DJ6]

theorem isJacobiNovikovPoisson_circ3DJ5 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ5 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC2 ..
theorem isJacobiNovikovPoisson_circ3DJ6 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ6 k₁ k₂ k₃) := isJacobiNovikovPoisson_mkCirc3DC2 ..

/-- Family `(J7)` of Proposition 2.11 on `Alg3C3`. -/
def circ3DJ7 (k₁ k₂ k₃ : ℂ) : Alg3C3 →ₗ[ℂ] Alg3C3 →ₗ[ℂ] Alg3C3 :=
  mkBilin3 (fun a b ↦ ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (k₃ * b.x + (k₁ + k₃) * b.z) + a.z * ((k₁ + k₃) * b.x + (k₁ + k₃) * b.z)⟩)

@[simp] theorem circ3DJ7_apply (k₁ k₂ k₃ : ℂ) (a b : Alg3C3) :
    circ3DJ7 k₁ k₂ k₃ a b = ⟨k₁ * a.x * b.x,
      a.x * (k₂ * b.x + (k₁ + k₂) * b.y) + a.y * ((k₁ + k₂) * b.x + (k₁ + k₂) * b.y),
      a.x * (k₃ * b.x + (k₁ + k₃) * b.z) + a.z * ((k₁ + k₃) * b.x + (k₁ + k₃) * b.z)⟩ := by rfl

theorem isJacobiNovikovPoisson_circ3DJ7 (k₁ k₂ k₃ : ℂ) :
    IsJacobiNovikovPoisson (circ3DJ7 k₁ k₂ k₃) := by
  rw [show circ3DJ7 k₁ k₂ k₃ = shiftMul (⟨k₁, k₂, k₃⟩ : Alg3C3) (derivationJNPA 0) by
    ext a b <;> simp <;> ring]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA 0 (⟨k₁, k₂, k₃⟩ : Alg3C3)

/-- General constructor for JNPA products on `Alg3C4` with `1 ∘ 1 = k₁ e₁ + u₂ e₂ + u₃ e₃`,
`1 ∘ e₂ = m₂₂ e₂ + m₃₂ e₃`, `1 ∘ e₃ = m₂₃ e₂ + m₃₃ e₃`. -/
def mkCirc3DC4 (k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 :=
  mkBilin3 (fun a b ↦ ⟨k₁ * a.x * b.x,
      a.x * (u₂ * b.x + m₂₂ * b.y + m₂₃ * b.z) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + m₃₂ * b.y + m₃₃ * b.z) + k₁ * a.z * b.x⟩)

@[simp] theorem mkCirc3DC4_apply (k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ : ℂ) (a b : Alg3C4) :
    mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ a b = ⟨k₁ * a.x * b.x,
      a.x * (u₂ * b.x + m₂₂ * b.y + m₂₃ * b.z) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + m₃₂ * b.y + m₃₃ * b.z) + k₁ * a.z * b.x⟩ := by rfl

/-- Every `mkCirc3DC4` product defines a Jacobi Novikov-Poisson algebra on `Alg3C4`. -/
theorem isJacobiNovikovPoisson_mkCirc3DC4 (k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ : ℂ) :
    IsJacobiNovikovPoisson (mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃) := by
  let P := mkDeriv3 fun b : Alg3C4 ↦
    ⟨0, (m₂₂ - k₁) * b.y + m₂₃ * b.z, m₃₂ * b.y + (m₃₃ - k₁) * b.z⟩
  rw [show mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ = shiftMul ⟨k₁, u₂, u₃⟩ (derivationJNPA P) by
    ext a b <;> simp [P, mkDeriv3] <;> ring]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA P ⟨k₁, u₂, u₃⟩

/-! #### Families `(J8)`–`(J23)` of Proposition 2.11 on `Alg3C4` -/

/-- Family `(J8)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ8 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 0 0 1 k₂ k₃
/-- Family `(J9)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ9 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 0 1 1 k₂ k₃
/-- Family `(J10)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ10 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 1 k₂ k₃ 1 0
/-- Family `(J11)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ11 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 1 k₂ k₃ 1 1
/-- Family `(J12)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ12 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 0 1 0 k₂ k₃
/-- Family `(J13)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ13 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 0 0 0 k₂ k₃
/-- Family `(J14)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ14 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 1 k₂ k₃ 0 1
/-- Family `(J15)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ15 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 1 k₂ k₃ 0 0
/-- Family `(J16)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ16 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 1 1 1 k₂ k₃
/-- Family `(J17)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ17 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 1 0 1 k₂ k₃
/-- Family `(J18)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ18 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 1 1 0 k₂ k₃
/-- Family `(J19)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ19 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 1 1 0 0 k₂ k₃
/-- Family `(J20)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ20 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 0 k₂ k₃ 0 1
/-- Family `(J21)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ21 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 0 k₂ k₃ 1 0
/-- Family `(J22)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ22 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 0 k₂ k₃ 0 0
/-- Family `(J23)` of Proposition 2.11 on `Alg3C4`. -/
def circ3DJ23 (k₁ k₂ k₃ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 k₁ 0 0 k₂ k₃ 1 1

section C4Families
variable (k₁ k₂ k₃ : ℂ)
private abbrev mkC4 := @isJacobiNovikovPoisson_mkCirc3DC4
@[simp] theorem circ3DJ8_apply : circ3DJ8 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 0 0 1 k₂ k₃ := by rfl
@[simp] theorem circ3DJ9_apply : circ3DJ9 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 0 1 1 k₂ k₃ := by rfl
@[simp] theorem circ3DJ10_apply : circ3DJ10 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 1 k₂ k₃ 1 0 := by rfl
@[simp] theorem circ3DJ11_apply : circ3DJ11 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 1 k₂ k₃ 1 1 := by rfl
@[simp] theorem circ3DJ12_apply : circ3DJ12 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 0 1 0 k₂ k₃ := by rfl
@[simp] theorem circ3DJ13_apply : circ3DJ13 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 0 0 0 k₂ k₃ := by rfl
@[simp] theorem circ3DJ14_apply : circ3DJ14 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 1 k₂ k₃ 0 1 := by rfl
@[simp] theorem circ3DJ15_apply : circ3DJ15 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 1 k₂ k₃ 0 0 := by rfl
@[simp] theorem circ3DJ16_apply : circ3DJ16 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 1 1 1 k₂ k₃ := by rfl
@[simp] theorem circ3DJ17_apply : circ3DJ17 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 1 0 1 k₂ k₃ := by rfl
@[simp] theorem circ3DJ18_apply : circ3DJ18 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 1 1 0 k₂ k₃ := by rfl
@[simp] theorem circ3DJ19_apply : circ3DJ19 k₁ k₂ k₃ = mkCirc3DC4 k₁ 1 1 0 0 k₂ k₃ := by rfl
@[simp] theorem circ3DJ20_apply : circ3DJ20 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 0 k₂ k₃ 0 1 := by rfl
@[simp] theorem circ3DJ21_apply : circ3DJ21 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 0 k₂ k₃ 1 0 := by rfl
@[simp] theorem circ3DJ22_apply : circ3DJ22 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 0 k₂ k₃ 0 0 := by rfl
@[simp] theorem circ3DJ23_apply : circ3DJ23 k₁ k₂ k₃ = mkCirc3DC4 k₁ 0 0 k₂ k₃ 1 1 := by rfl
theorem isJacobiNovikovPoisson_circ3DJ8 : IsJacobiNovikovPoisson (circ3DJ8 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ9 : IsJacobiNovikovPoisson (circ3DJ9 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ10 : IsJacobiNovikovPoisson (circ3DJ10 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ11 : IsJacobiNovikovPoisson (circ3DJ11 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ12 : IsJacobiNovikovPoisson (circ3DJ12 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ13 : IsJacobiNovikovPoisson (circ3DJ13 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ14 : IsJacobiNovikovPoisson (circ3DJ14 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ15 : IsJacobiNovikovPoisson (circ3DJ15 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ16 : IsJacobiNovikovPoisson (circ3DJ16 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ17 : IsJacobiNovikovPoisson (circ3DJ17 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ18 : IsJacobiNovikovPoisson (circ3DJ18 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ19 : IsJacobiNovikovPoisson (circ3DJ19 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ20 : IsJacobiNovikovPoisson (circ3DJ20 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ21 : IsJacobiNovikovPoisson (circ3DJ21 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ22 : IsJacobiNovikovPoisson (circ3DJ22 k₁ k₂ k₃) := mkC4 ..
theorem isJacobiNovikovPoisson_circ3DJ23 : IsJacobiNovikovPoisson (circ3DJ23 k₁ k₂ k₃) := mkC4 ..
end C4Families

/-! ### 2. Counterexample to Proposition 2.11 (`(J8)`–`(J23)` on `Alg3C4`) -/

/-- Counterexample JNPA product on `Alg3C4` (`1 ∘ 1 = 0`, `1 ∘ e₂ = 2 e₂`, `1 ∘ e₃ = 2 e₃`). -/
def circ3DCounterexample : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 := mkCirc3DC4 0 0 0 2 0 0 2

@[simp] theorem circ3DCounterexample_apply (a b : Alg3C4) :
    circ3DCounterexample a b = ⟨0, 2 * a.x * b.y, 2 * a.x * b.z⟩ := by
  ext <;> simp [circ3DCounterexample] <;> ring

/-- `circ3DCounterexample` defines a genuine 3-dimensional complex JNPA on `Alg3C4`. -/
theorem isJacobiNovikovPoisson_circ3DCounterexample :
    IsJacobiNovikovPoisson circ3DCounterexample := isJacobiNovikovPoisson_mkCirc3DC4 ..

private theorem alg3C4_not_algEquiv_C1 (φ : Alg3C4 ≃ₐ[ℂ] Alg3C1) : False := by
  let u := φ.symm Alg3C1.e₂
  have h1 := congrArg φ (by ext <;> simp : (u - u.x • (1 : Alg3C4)) * (u - u.x • (1 : Alg3C4)) = 0)
  rw [map_mul, map_zero, map_sub, map_smul, map_one, AlgEquiv.apply_symm_apply] at h1
  have hz := congrArg Alg3C1.z h1; simp at hz

private theorem alg3C4_not_algEquiv_of_idem {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : Alg3C4 ≃ₐ[ℂ] B) {e : B} (hee : e * e = e) (he0 : e ≠ 0) (he1 : e ≠ 1) : False := by
  let u := φ.symm e
  have h1 := congrArg φ (by ext <;> simp : (u - u.x • (1 : Alg3C4)) * (u - u.x • (1 : Alg3C4)) = 0)
  rw [map_mul, map_zero, map_sub, map_smul, map_one, AlgEquiv.apply_symm_apply,
    Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at h1
  have hquad : (1 - 2 * u.x) • e + (u.x ^ 2) • (1 : B) = 0 := by
    rw [← h1]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul, hee, smul_sub, smul_smul]; module
  have heq0 : ((1 - u.x) ^ 2) • e = 0 := by
    have h := congrArg (e * ·) hquad
    simp only [mul_add, Algebra.mul_smul_comm, hee, mul_one, mul_zero, ← add_smul] at h
    convert h using 2; ring
  have hux : u.x = 1 :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp ((smul_eq_zero.mp heq0).resolve_right he0))).symm
  rw [hux] at hquad; norm_num at hquad
  exact he1 (sub_eq_zero.mp (by linear_combination -hquad))

private theorem alg3C4_algEquiv_x (φ : Alg3C4 ≃ₐ[ℂ] Alg3C4) (u : Alg3C4) : (φ u).x = u.x := by
  have h1 := congrArg φ (by ext <;> simp : (u - u.x • (1 : Alg3C4)) * (u - u.x • (1 : Alg3C4)) = 0)
  rw [map_mul, map_zero, map_sub, map_smul, map_one] at h1
  have hx := congrArg Alg3C4.x h1
  simp only [Alg3C4.mul_x, Alg3C4.sub_x, Alg3C4.smul_x, Alg3C4.one_x, Alg3C4.zero_x, mul_one,
    mul_self_eq_zero] at hx
  exact sub_eq_zero.mp hx

private theorem alg3C4_not_equiv_mkCirc3DC4 {k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ : ℂ}
    (e : JacobiNovikovPoissonEquiv ℂ circ3DCounterexample
      (mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃)) :
    m₂₂ = 2 ∧ m₃₂ = 0 ∧ m₂₃ = 0 ∧ m₃₃ = 2 := by
  let φ := e.toAlgEquiv
  have h2 : φ (circ3DCounterexample 1 Alg3C4.e₂) =
      mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ (φ 1) (φ Alg3C4.e₂) := e.map_circ 1 Alg3C4.e₂
  have h3 : φ (circ3DCounterexample 1 Alg3C4.e₃) =
      mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ (φ 1) (φ Alg3C4.e₃) := e.map_circ 1 Alg3C4.e₃
  rw [show circ3DCounterexample 1 Alg3C4.e₂ = (2 : ℂ) • Alg3C4.e₂ by ext <;> simp,
    map_smul, map_one] at h2
  rw [show circ3DCounterexample 1 Alg3C4.e₃ = (2 : ℂ) • Alg3C4.e₃ by ext <;> simp,
    map_smul, map_one] at h3
  have hx2 : (φ Alg3C4.e₂).x = 0 := by simpa using alg3C4_algEquiv_x φ Alg3C4.e₂
  have hx3 : (φ Alg3C4.e₃).x = 0 := by simpa using alg3C4_algEquiv_x φ Alg3C4.e₃
  have hy2 := congrArg Alg3C4.y h2; have hz2 := congrArg Alg3C4.z h2
  have hy3 := congrArg Alg3C4.y h3; have hz3 := congrArg Alg3C4.z h3
  simp only [Alg3C4.smul_y, Alg3C4.smul_z, mkCirc3DC4_apply, Alg3C4.one_x, Alg3C4.one_y,
    Alg3C4.one_z, hx2, hx3, mul_one, mul_zero, add_zero, zero_add] at hy2 hz2 hy3 hz3
  have hdet : (φ Alg3C4.e₂).y * (φ Alg3C4.e₃).z - (φ Alg3C4.e₂).z * (φ Alg3C4.e₃).y ≠ 0 := by
    intro h0
    have hlin : ∀ c₂ c₃ : ℂ, c₂ * (φ Alg3C4.e₂).y + c₃ * (φ Alg3C4.e₃).y = 0 →
        c₂ * (φ Alg3C4.e₂).z + c₃ * (φ Alg3C4.e₃).z = 0 → c₂ = 0 ∧ c₃ = 0 := fun c₂ c₃ hy hz ↦ by
      have hinj := φ.injective ((by rw [map_add, map_smul, map_smul]; ext <;>
        [simp only [Alg3C4.add_x, Alg3C4.smul_x, Alg3C4.zero_x, hx2, hx3, mul_zero, add_zero];
         simp only [Alg3C4.add_y, Alg3C4.smul_y, Alg3C4.zero_y, hy];
         simp only [Alg3C4.add_z, Alg3C4.smul_z, Alg3C4.zero_z, hz]] :
        φ (c₂ • Alg3C4.e₂ + c₃ • Alg3C4.e₃) = 0).trans (map_zero φ).symm)
      exact ⟨by simpa using congrArg Alg3C4.y hinj, by simpa using congrArg Alg3C4.z hinj⟩
    have hz := hlin (φ Alg3C4.e₃).z (-(φ Alg3C4.e₂).z) (by linear_combination h0) (by ring)
    have hy := hlin (φ Alg3C4.e₃).y (-(φ Alg3C4.e₂).y) (by ring) (by linear_combination -h0)
    have := congrArg Alg3C4.y (φ.injective ((by
      ext <;> simp [hx2, neg_eq_zero.mp hy.2, neg_eq_zero.mp hz.2] :
      φ Alg3C4.e₂ = 0).trans (map_zero φ).symm)); simp at this
  exact ⟨mul_right_cancel₀ hdet
      (by linear_combination -(φ Alg3C4.e₃).z * hy2 + (φ Alg3C4.e₂).z * hy3),
    mul_right_cancel₀ hdet (by linear_combination -(φ Alg3C4.e₃).z * hz2 + (φ Alg3C4.e₂).z * hz3),
    mul_right_cancel₀ hdet (by linear_combination (φ Alg3C4.e₃).y * hy2 - (φ Alg3C4.e₂).y * hy3),
    mul_right_cancel₀ hdet (by linear_combination (φ Alg3C4.e₃).y * hz2 - (φ Alg3C4.e₂).y * hz3)⟩

private theorem not_equiv_C4_of_ne {k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ : ℂ}
    (hne : m₂₂ ≠ 2 ∨ m₃₂ ≠ 0 ∨ m₂₃ ≠ 0 ∨ m₃₃ ≠ 2) :
    IsEmpty (JacobiNovikovPoissonEquiv ℂ circ3DCounterexample
      (mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃)) :=
  ⟨fun e ↦ by obtain ⟨h1, h2, h3, h4⟩ := alg3C4_not_equiv_mkCirc3DC4 e; tauto⟩

/-- Predicate stating that `(Alg3C4, circ)` is not isomorphic to any of `(J1)`–`(J23)` at
`(k₁, k₂, k₃)`. -/
abbrev NotInPaper3DimList (circ : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4) (k₁ k₂ k₃ : ℂ) : Prop :=
  let neq {B : Type} [CommRing B] [Algebra ℂ B] (c : B →ₗ[ℂ] B →ₗ[ℂ] B) :=
    IsEmpty (JacobiNovikovPoissonEquiv ℂ circ c)
  neq (circ3DJ1 k₁ k₂ k₃) ∧ neq (circ3DJ2 k₁ k₂ k₃) ∧ neq (circ3DJ3 k₁ k₂ k₃) ∧
  neq (circ3DJ4 k₁ k₂ k₃) ∧ neq (circ3DJ5 k₁ k₂ k₃) ∧ neq (circ3DJ6 k₁ k₂ k₃) ∧
  neq (circ3DJ7 k₁ k₂ k₃) ∧ neq (circ3DJ8 k₁ k₂ k₃) ∧ neq (circ3DJ9 k₁ k₂ k₃) ∧
  neq (circ3DJ10 k₁ k₂ k₃) ∧ neq (circ3DJ11 k₁ k₂ k₃) ∧ neq (circ3DJ12 k₁ k₂ k₃) ∧
  neq (circ3DJ13 k₁ k₂ k₃) ∧ neq (circ3DJ14 k₁ k₂ k₃) ∧ neq (circ3DJ15 k₁ k₂ k₃) ∧
  neq (circ3DJ16 k₁ k₂ k₃) ∧ neq (circ3DJ17 k₁ k₂ k₃) ∧ neq (circ3DJ18 k₁ k₂ k₃) ∧
  neq (circ3DJ19 k₁ k₂ k₃) ∧ neq (circ3DJ20 k₁ k₂ k₃) ∧ neq (circ3DJ21 k₁ k₂ k₃) ∧
  neq (circ3DJ22 k₁ k₂ k₃) ∧ neq (circ3DJ23 k₁ k₂ k₃)

/-- `(Alg3C4, circ3DCounterexample)` is not isomorphic to any of `(J1)`–`(J23)` in Prop. 2.11. -/
theorem not_equiv_paper_3dim_list (k₁ k₂ k₃ : ℂ) :
    NotInPaper3DimList circ3DCounterexample k₁ k₂ k₃ :=
  have h1 : ∀ u₂ u₃, IsEmpty (JacobiNovikovPoissonEquiv ℂ circ3DCounterexample
      (mkCirc3DC1 k₁ k₂ k₃ u₂ u₃)) := fun _ _ ↦ ⟨fun e ↦ alg3C4_not_algEquiv_C1 e.toAlgEquiv⟩
  have h2 : ∀ u₃, IsEmpty (JacobiNovikovPoissonEquiv ℂ circ3DCounterexample
      (mkCirc3DC2 k₁ k₂ k₃ u₃)) := fun _ ↦ ⟨fun e ↦ alg3C4_not_algEquiv_of_idem
    e.toAlgEquiv Alg3C2.e₂_mul_e₂ (fun h ↦ by have := congrArg Alg3C2.y h; simp at this)
    (fun h ↦ by have := congrArg Alg3C2.y h; simp at this)⟩
  have h3 : IsEmpty (JacobiNovikovPoissonEquiv ℂ circ3DCounterexample (circ3DJ7 k₁ k₂ k₃)) :=
    ⟨fun e ↦ alg3C4_not_algEquiv_of_idem e.toAlgEquiv Alg3C3.e₂_mul_e₂
      (fun h ↦ by have := congrArg Alg3C3.y h; simp at this)
      (fun h ↦ by have := congrArg Alg3C3.y h; simp at this)⟩
  have h4 : ∀ {u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃}, m₂₂ ≠ 2 ∨ m₃₂ ≠ 0 ∨ m₂₃ ≠ 0 ∨ m₃₃ ≠ 2 →
      IsEmpty (JacobiNovikovPoissonEquiv ℂ circ3DCounterexample
        (mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃)) := fun hne ↦ not_equiv_C4_of_ne hne
  ⟨h1 _ _, h1 _ _, h1 _ _, h1 _ _, h2 _, h2 _, h3,
   h4 (by norm_num), h4 (by norm_num), h4 (by norm_num), h4 (by norm_num),
   h4 (by norm_num), h4 (by norm_num), h4 (by norm_num), h4 (by norm_num),
   h4 (by norm_num), h4 (by norm_num), h4 (by norm_num), h4 (by norm_num),
   h4 (by norm_num), h4 (by norm_num), h4 (by norm_num), h4 (by norm_num)⟩

/-- Combined statement of the counterexample to Proposition 2.11: `(Alg3C4, circ3DCounterexample)`
is a 3-dimensional complex JNPA not isomorphic to any of `(J1)`–`(J23)`. -/
theorem prop_3dim_counterexample :
    IsJacobiNovikovPoisson circ3DCounterexample ∧
      ∀ k₁ k₂ k₃ : ℂ, NotInPaper3DimList circ3DCounterexample k₁ k₂ k₃ :=
  ⟨isJacobiNovikovPoisson_circ3DCounterexample, not_equiv_paper_3dim_list⟩

/-! ### 3. Repaired Jordan-Normal-Form Classification of 3-Dimensional Complex JNPAs -/

/-- Canonical diagonal family on `Alg3C4`: `1 ∘ 1 = k₁ e₁ + u₂ e₂ + u₃ e₃`, `1 ∘ e₂ = l₁ e₂`,
`1 ∘ e₃ = l₂ e₃`. -/
def circ3DC4Diag (k₁ u₂ u₃ l₁ l₂ : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 :=
  mkCirc3DC4 k₁ u₂ u₃ l₁ 0 0 l₂

@[simp] theorem circ3DC4Diag_apply (k₁ u₂ u₃ l₁ l₂ : ℂ) (a b : Alg3C4) :
    circ3DC4Diag k₁ u₂ u₃ l₁ l₂ a b = ⟨k₁ * a.x * b.x, a.x * (u₂ * b.x + l₁ * b.y) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + l₂ * b.z) + k₁ * a.z * b.x⟩ := by ext <;> simp [circ3DC4Diag]

theorem isJacobiNovikovPoisson_circ3DC4Diag (k₁ u₂ u₃ l₁ l₂ : ℂ) :
    IsJacobiNovikovPoisson (circ3DC4Diag k₁ u₂ u₃ l₁ l₂) := isJacobiNovikovPoisson_mkCirc3DC4 ..

/-- Canonical Jordan-block family on `Alg3C4`: `1 ∘ 1 = k₁ e₁ + u₂ e₂ + u₃ e₃`, `1 ∘ e₂ = l e₂`,
`1 ∘ e₃ = e₂ + l e₃`. -/
def circ3DC4Jordan (k₁ u₂ u₃ l : ℂ) : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4 :=
  mkCirc3DC4 k₁ u₂ u₃ l 0 1 l

@[simp] theorem circ3DC4Jordan_apply (k₁ u₂ u₃ l : ℂ) (a b : Alg3C4) :
    circ3DC4Jordan k₁ u₂ u₃ l a b = ⟨k₁ * a.x * b.x,
      a.x * (u₂ * b.x + l * b.y + b.z) + k₁ * a.y * b.x,
      a.x * (u₃ * b.x + l * b.z) + k₁ * a.z * b.x⟩ := by ext <;> simp [circ3DC4Jordan]

theorem isJacobiNovikovPoisson_circ3DC4Jordan (k₁ u₂ u₃ l : ℂ) :
    IsJacobiNovikovPoisson (circ3DC4Jordan k₁ u₂ u₃ l) := isJacobiNovikovPoisson_mkCirc3DC4 ..

private theorem deriv_eq_zero_of_idem {A : Type*} [CommRing A] [Algebra ℂ A]
    (P : Derivation ℂ A A) {e : A} (hee : e * e = e) : P e = 0 := by
  have h1 : P e = (2 : ℂ) • (e * P e) := by simpa [hee, two_smul] using P.leibniz e e
  have h2 : e * P e = (2 : ℂ) • (e * P e) := by
    calc e * P e = e * ((2 : ℂ) • (e * P e)) := by nth_rw 1 [h1]
      _ = (2 : ℂ) • (e * P e) := by rw [Algebra.mul_smul_comm, ← mul_assoc, hee]
  have h0 : e * P e = 0 := by
    have := sub_eq_zero.mpr h2.symm; rwa [two_smul, add_sub_cancel_right] at this
  rw [h1, h0, smul_zero]

private theorem jnpa_one_mul_eq {A : Type*} [CommRing A] [Algebra ℂ A]
    {circ : A →ₗ[ℂ] A →ₗ[ℂ] A} (h : IsJacobiNovikovPoisson circ) (b : A) :
    circ 1 b = derivationOfJNPA h b + circ 1 1 * b := sub_eq_iff_eq_add.mp (by simp)

/-- Complete classification of Jacobi Novikov-Poisson structures on `Alg3C1`. -/
theorem classification_3dim_on_C1 {circ : Alg3C1 →ₗ[ℂ] Alg3C1 →ₗ[ℂ] Alg3C1}
    (h : IsJacobiNovikovPoisson circ) :
    ∃ k₁ k₂ k₃ : ℂ,
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ1 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ2 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ4 k₁ k₂ k₃)) := by
  let P := derivationOfJNPA h
  have hPe3 : P Alg3C1.e₃ = (2 : ℂ) • (Alg3C1.e₂ * P Alg3C1.e₂) := by
    simpa [two_smul] using P.leibniz Alg3C1.e₂ Alg3C1.e₂
  have hP0 : P (Alg3C1.e₂ * Alg3C1.e₃) = 0 := by rw [Alg3C1.e₂_mul_e₃, map_zero]
  rw [P.leibniz, hPe3] at hP0
  have hp1 : (P Alg3C1.e₂).x = 0 := by
    have hz := congrArg Alg3C1.z hP0; simp at hz; linear_combination (3 : ℂ)⁻¹ * hz
  let k₁ := (circ 1 1).x; let u₂ := (circ 1 1).y; let u₃ := (circ 1 1).z
  let k₂ := k₁ + (P Alg3C1.e₂).y; let k₃ := (P Alg3C1.e₂).z + u₂
  have hPb : ∀ b : Alg3C1, P b = b.y • P Alg3C1.e₂ + b.z • ((2 : ℂ) • (Alg3C1.e₂ * P Alg3C1.e₂)) :=
    fun b ↦ by
      rw [Alg3C1.eq_smul_e₁_add_smul_e₂_add_smul_e₃ b, P.map_add, P.map_add, P.map_smul,
        P.map_smul, P.map_smul, Alg3C1.e₁_eq_one, P.map_one_eq_zero, hPe3]; simp
  rw [show circ = mkCirc3DC1 k₁ k₂ k₃ u₂ u₃ by
    ext a b <;> (
      rw [h.eq_mul_one_circ, jnpa_one_mul_eq h, hPb]
      simp [k₁, u₂, u₃, k₂, k₃, hp1]; ring)]
  by_cases hu2 : u₂ = 0
  · rw [hu2]; by_cases hu3 : u₃ = 0
    · rw [hu3]; exact ⟨k₁, k₂, k₃, Or.inl ⟨JacobiNovikovPoissonEquiv.refl ℂ _⟩⟩
    · rcases IsAlgClosed.exists_pow_nat_eq u₃⁻¹ zero_lt_two with ⟨c, hc⟩
      have hc2 : c ^ 2 = u₃⁻¹ := by simpa [sq] using hc
      have hc0 : c ≠ 0 := fun h0 ↦ inv_ne_zero hu3 (by rw [← hc2, h0]; norm_num)
      refine ⟨k₁, k₂, c * k₃, Or.inr (Or.inl ⟨⟨Alg3C1.autEquiv c 0 hc0,
        fun a b ↦ by ext <;> [simp; (simp; ring);
          (simp; linear_combination a.x * b.x * (u₃ * hc2 + mul_inv_cancel₀ hu3))]⟩⟩)⟩
  · let c := u₂⁻¹; let d := -u₃ * u₂⁻¹ ^ 3; have hu2_inv : u₂ * u₂⁻¹ = 1 := mul_inv_cancel₀ hu2
    refine ⟨k₁, k₂, c * k₃ + u₂ * d * (k₁ - k₂), Or.inr (Or.inr
      ⟨⟨Alg3C1.autEquiv c d (inv_ne_zero hu2), fun a b ↦ by ext <;> [simp;
        (simp [c, d]; linear_combination a.x * b.x * hu2_inv);
        (simp [c, d]; linear_combination (-u₃ * u₂⁻¹ ^ 2 * a.x * b.x + u₂⁻¹ * a.y * b.x +
          u₃ * u₂⁻¹ ^ 3 * (k₁ - k₂) * a.x * b.y) * hu2_inv)]⟩⟩)⟩

/-- Complete classification of Jacobi Novikov-Poisson structures on `Alg3C2`. -/
theorem classification_3dim_on_C2 {circ : Alg3C2 →ₗ[ℂ] Alg3C2 →ₗ[ℂ] Alg3C2}
    (h : IsJacobiNovikovPoisson circ) :
    ∃ k₁ k₂ k₃ : ℂ,
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ5 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ6 k₁ k₂ k₃)) := by
  let P := derivationOfJNPA h
  have hPe2 : P Alg3C2.e₂ = 0 := deriv_eq_zero_of_idem P Alg3C2.e₂_mul_e₂
  have hP0 : P (Alg3C2.e₂ * Alg3C2.e₃) = 0 := by simp
  rw [P.leibniz, hPe2, smul_zero, add_zero] at hP0
  have hp3x : (P Alg3C2.e₃).x = 0 := by
    have h2 := P.leibniz Alg3C2.e₃ Alg3C2.e₃; rw [Alg3C2.e₃_mul_e₃, map_zero] at h2
    have hz := congrArg Alg3C2.z h2; simp at hz; linear_combination -(2 : ℂ)⁻¹ * hz
  have hp3y : (P Alg3C2.e₃).y = 0 := by simpa [hp3x] using congrArg Alg3C2.y hP0
  let k₁ := (circ 1 1).x; let k₂ := (circ 1 1).y; let u₃ := (circ 1 1).z
  let k₃ := k₁ + (P Alg3C2.e₃).z
  have hPb : ∀ b : Alg3C2, P b = b.z • P Alg3C2.e₃ := fun b ↦ by
    rw [Alg3C2.eq_smul_e₁_add_smul_e₂_add_smul_e₃ b, P.map_add, P.map_add, P.map_smul,
      P.map_smul, P.map_smul, Alg3C2.e₁_eq_one, P.map_one_eq_zero, hPe2]; simp
  rw [show circ = mkCirc3DC2 k₁ k₂ k₃ u₃ by ext a b <;>
    (rw [h.eq_mul_one_circ, jnpa_one_mul_eq h, hPb]; simp [k₁, k₂, u₃, k₃, hp3x, hp3y]; ring)]
  by_cases hu3 : u₃ = 0
  · rw [hu3]; exact ⟨k₁, k₂, k₃, Or.inr ⟨JacobiNovikovPoissonEquiv.refl ℂ _⟩⟩
  · have hinv_u3 : u₃⁻¹ * u₃ = 1 := inv_mul_cancel₀ hu3
    refine ⟨k₁, k₂, k₃, Or.inl ⟨⟨Alg3C2.scaleE3Equiv u₃⁻¹ (inv_ne_zero hu3),
      fun a b ↦ by ext <;> [simp; simp;
        (simp; linear_combination a.x * b.x * hinv_u3)]⟩⟩⟩

/-- Complete classification of Jacobi Novikov-Poisson structures on `Alg3C3`. -/
theorem classification_3dim_on_C3 {circ : Alg3C3 →ₗ[ℂ] Alg3C3 →ₗ[ℂ] Alg3C3}
    (h : IsJacobiNovikovPoisson circ) :
    ∃ k₁ k₂ k₃ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ7 k₁ k₂ k₃)) := by
  let P := derivationOfJNPA h
  have hPe2 : P Alg3C3.e₂ = 0 := deriv_eq_zero_of_idem P Alg3C3.e₂_mul_e₂
  have hPe3 : P Alg3C3.e₃ = 0 := deriv_eq_zero_of_idem P Alg3C3.e₃_mul_e₃
  have hPb : ∀ b : Alg3C3, P b = 0 := fun b ↦ by
    rw [Alg3C3.eq_smul_e₁_add_smul_e₂_add_smul_e₃ b, P.map_add, P.map_add, P.map_smul,
      P.map_smul, P.map_smul, Alg3C3.e₁_eq_one, P.map_one_eq_zero, hPe2, hPe3]; simp
  refine ⟨(circ 1 1).x, (circ 1 1).y, (circ 1 1).z, ⟨⟨AlgEquiv.refl,
    fun a b ↦ by ext <;> (rw [h.eq_mul_one_circ, jnpa_one_mul_eq h, hPb]; simp; ring)⟩⟩⟩

private noncomputable def mkCirc3DC4_conj_glEquiv {k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃ u₂' u₃'
    m₂₂' m₃₂' m₂₃' m₃₃' p q r s : ℂ} (hdet : p * s - q * r ≠ 0)
    (hu₂ : p * u₂' + q * u₃' = u₂ := by ring) (hu₃ : r * u₂' + s * u₃' = u₃ := by ring)
    (h22 : p * m₂₂' + q * m₃₂' = m₂₂ * p + m₂₃ * r := by ring)
    (h32 : r * m₂₂' + s * m₃₂' = m₃₂ * p + m₃₃ * r := by ring)
    (h23 : p * m₂₃' + q * m₃₃' = m₂₂ * q + m₂₃ * s := by ring)
    (h33 : r * m₂₃' + s * m₃₃' = m₃₂ * q + m₃₃ * s := by ring) :
    JacobiNovikovPoissonEquiv ℂ (mkCirc3DC4 k₁ u₂ u₃ m₂₂ m₃₂ m₂₃ m₃₃)
      (mkCirc3DC4 k₁ u₂' u₃' m₂₂' m₃₂' m₂₃' m₃₃') :=
  JacobiNovikovPoissonEquiv.symm ⟨Alg3C4.glEquiv p q r s hdet, fun a b ↦ by ext <;> [simp;
    (simp only [Alg3C4.glEquiv_apply, mkCirc3DC4_apply];
     linear_combination a.x * b.x * hu₂ + a.x * b.y * h22 + a.x * b.z * h23);
    (simp only [Alg3C4.glEquiv_apply, mkCirc3DC4_apply];
     linear_combination a.x * b.x * hu₃ + a.x * b.y * h32 + a.x * b.z * h33)]⟩

private theorem mkCirc3DC4_triangular (k₁ u₂ u₃ a b c d : ℂ) :
    ∃ (w₂ w₃ l₁ l₂ α : ℂ), Nonempty (JacobiNovikovPoissonEquiv ℂ
      (mkCirc3DC4 k₁ u₂ u₃ a c b d) (mkCirc3DC4 k₁ w₂ w₃ l₁ 0 α l₂)) := by
  rcases IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) zero_lt_two with ⟨δ, hδ⟩
  have hδ2 : δ ^ 2 = (a - d) ^ 2 + 4 * b * c := by simpa [sq] using hδ
  let l₁ := (a + d + δ) / 2
  have hchar : (a - l₁) * (d - l₁) = b * c := by
    calc (a - l₁) * (d - l₁) = (δ ^ 2 - (a - d) ^ 2) / 4 := by dsimp [l₁]; ring
      _ = b * c := by rw [hδ2]; ring
  have heig : ∃ p r : ℂ, (p ≠ 0 ∨ r ≠ 0) ∧ a * p + b * r = l₁ * p ∧ c * p + d * r = l₁ * r := by
    by_cases hb : b ≠ 0
    · exact ⟨b, l₁ - a, Or.inl hb, by ring, by linear_combination -hchar⟩
    · by_cases hc : c ≠ 0
      · exact ⟨l₁ - d, c, Or.inr hc, by linear_combination -hchar, by ring⟩
      · have hb0 : b = 0 := not_ne_iff.mp hb; have hc0 : c = 0 := not_ne_iff.mp hc
        rcases mul_eq_zero.mp
            (by rw [hchar, hb0, zero_mul] : (a - l₁) * (d - l₁) = 0) with ha | hd
        · exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination ha, by simp [hc0]⟩
        · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb0], by linear_combination hd⟩
  rcases heig with ⟨p, r, hpr, hrow1, hrow2⟩
  obtain ⟨q₀, s₀, hdet⟩ : ∃ q₀ s₀ : ℂ, p * s₀ - q₀ * r ≠ 0 :=
    hpr.elim (fun hp ↦ ⟨0, 1, by simpa using hp⟩)
      (fun hr ↦ ⟨1, 0, by simpa [neg_ne_zero] using hr⟩)
  let det := p * s₀ - q₀ * r; have hdet_inv : det⁻¹ * det = 1 := inv_mul_cancel₀ hdet
  let α := det⁻¹ * (s₀ * (a * q₀ + b * s₀) - q₀ * (c * q₀ + d * s₀))
  let l₂ := det⁻¹ * (-r * (a * q₀ + b * s₀) + p * (c * q₀ + d * s₀))
  let w₂ := det⁻¹ * (s₀ * u₂ - q₀ * u₃); let w₃ := det⁻¹ * (-r * u₂ + p * u₃)
  refine ⟨w₂, w₃, l₁, l₂, α, ⟨mkCirc3DC4_conj_glEquiv hdet
    (by dsimp [w₂, w₃]; linear_combination u₂ * hdet_inv)
    (by dsimp [w₂, w₃]; linear_combination u₃ * hdet_inv)
    (by linear_combination hrow1.symm) (by linear_combination hrow2.symm)
    (by dsimp [α, l₂]; linear_combination (a * q₀ + b * s₀) * hdet_inv)
    (by dsimp [α, l₂]; linear_combination (c * q₀ + d * s₀) * hdet_inv)⟩⟩

private theorem mkCirc3DC4_diag_normalize (k₁ w₂ w₃ l₁ l₂ : ℂ) :
    ∃ u₂ u₃ : ℂ, ((u₂, u₃) = (0, 0) ∨ (u₂, u₃) = (1, 0) ∨ (u₂, u₃) = (0, 1) ∨
      (u₂, u₃) = (1, 1)) ∧ Nonempty (JacobiNovikovPoissonEquiv ℂ
        (circ3DC4Diag k₁ w₂ w₃ l₁ l₂) (circ3DC4Diag k₁ u₂ u₃ l₁ l₂)) := by
  let c₂ : ℂ := if w₂ = 0 then 1 else w₂⁻¹; let c₃ : ℂ := if w₃ = 0 then 1 else w₃⁻¹
  have hc₂ : c₂ ≠ 0 := by by_cases h : w₂ = 0 <;> simp [c₂, h]
  have hc₃ : c₃ ≠ 0 := by by_cases h : w₃ = 0 <;> simp [c₃, h]
  refine ⟨c₂ * w₂, c₃ * w₃,
    by by_cases h2 : w₂ = 0 <;> by_cases h3 : w₃ = 0 <;> simp [c₂, c₃, h2, h3],
    ⟨⟨Alg3C4.glEquiv c₂ 0 0 c₃ (by simpa using mul_ne_zero hc₂ hc₃),
      fun a b ↦ by ext <;> simp <;> ring⟩⟩⟩

/-- Complete classification of Jacobi Novikov-Poisson structures on `Alg3C4`. -/
theorem classification_3dim_on_C4 {circ : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4}
    (h : IsJacobiNovikovPoisson circ) :
    (∃ k₁ u₂ u₃ l₁ l₂ : ℂ,
      ((u₂, u₃) = (0, 0) ∨ (u₂, u₃) = (1, 0) ∨ (u₂, u₃) = (0, 1) ∨ (u₂, u₃) = (1, 1)) ∧
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DC4Diag k₁ u₂ u₃ l₁ l₂))) ∨
    (∃ k₁ u₂ u₃ l : ℂ,
      ((u₂, u₃) = (0, 0) ∨ (u₂, u₃) = (1, 0) ∨ (u₂, u₃) = (0, 1)) ∧
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DC4Jordan k₁ u₂ u₃ l))) := by
  let P := derivationOfJNPA h
  have hp2x : (P Alg3C4.e₂).x = 0 := by
    have h2 := P.leibniz Alg3C4.e₂ Alg3C4.e₂; rw [Alg3C4.e₂_mul_e₂, map_zero] at h2
    have hy := congrArg Alg3C4.y h2; simp at hy; linear_combination -(2 : ℂ)⁻¹ * hy
  have hp3x : (P Alg3C4.e₃).x = 0 := by
    have h2 := P.leibniz Alg3C4.e₃ Alg3C4.e₃; rw [Alg3C4.e₃_mul_e₃, map_zero] at h2
    have hz := congrArg Alg3C4.z h2; simp at hz; linear_combination -(2 : ℂ)⁻¹ * hz
  let k₁ := (circ 1 1).x; let u₂ := (circ 1 1).y; let u₃ := (circ 1 1).z
  have hPb : ∀ b : Alg3C4, P b = b.y • P Alg3C4.e₂ + b.z • P Alg3C4.e₃ := fun b ↦ by
    rw [Alg3C4.eq_smul_e₁_add_smul_e₂_add_smul_e₃ b, P.map_add, P.map_add, P.map_smul,
      P.map_smul, P.map_smul, Alg3C4.e₁_eq_one, P.map_one_eq_zero]; simp
  rw [show circ = mkCirc3DC4 k₁ u₂ u₃
      (k₁ + (P Alg3C4.e₂).y) (P Alg3C4.e₂).z (P Alg3C4.e₃).y (k₁ + (P Alg3C4.e₃).z) by
    ext a b <;> (
      rw [h.eq_mul_one_circ, jnpa_one_mul_eq h, hPb]
      simp [k₁, u₂, u₃, hp2x, hp3x]; ring)]
  rcases mkCirc3DC4_triangular k₁ u₂ u₃ (k₁ + (P Alg3C4.e₂).y) (P Alg3C4.e₃).y
    (P Alg3C4.e₂).z (k₁ + (P Alg3C4.e₃).z) with ⟨w₂, w₃, l₁, l₂, α, ⟨e₁⟩⟩
  by_cases hl : l₁ = l₂
  · subst hl; by_cases hα : α = 0
    · subst hα; rcases mkCirc3DC4_diag_normalize k₁ w₂ w₃ l₁ l₁ with ⟨u₂', u₃', hu, ⟨e₂⟩⟩
      exact Or.inl ⟨k₁, u₂', u₃', l₁, l₁, hu, ⟨e₁.trans e₂⟩⟩
    · let v₂ := α⁻¹ * w₂
      let e₂ : JacobiNovikovPoissonEquiv ℂ (mkCirc3DC4 k₁ w₂ w₃ l₁ 0 α l₁)
          (circ3DC4Jordan k₁ v₂ w₃ l₁) :=
        mkCirc3DC4_conj_glEquiv (p := α) (q := 0) (r := 0) (s := 1) (by simpa using hα)
          (hu₂ := by dsimp [v₂]; linear_combination w₂ * mul_inv_cancel₀ hα)
      by_cases hw3 : w₃ = 0
      · subst hw3; by_cases hv2 : v₂ = 0
        · rw [hv2] at e₂; exact Or.inr ⟨k₁, 0, 0, l₁, Or.inl rfl, ⟨e₁.trans e₂⟩⟩
        · exact Or.inr ⟨k₁, 1, 0, l₁, Or.inr (Or.inl rfl), ⟨(e₁.trans e₂).trans
            (mkCirc3DC4_conj_glEquiv (p := v₂) (q := 0) (r := 0) (s := v₂)
              (by simpa using mul_ne_zero hv2 hv2))⟩⟩
      · exact Or.inr ⟨k₁, 0, 1, l₁, Or.inr (Or.inr rfl), ⟨(e₁.trans e₂).trans
          (mkCirc3DC4_conj_glEquiv (p := w₃) (q := v₂) (r := 0) (s := w₃)
            (by simpa using mul_ne_zero hw3 hw3))⟩⟩
  · have hne : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
    let e₂ : JacobiNovikovPoissonEquiv ℂ (mkCirc3DC4 k₁ w₂ w₃ l₁ 0 α l₂)
        (circ3DC4Diag k₁ (w₂ - α / (l₂ - l₁) * w₃) w₃ l₁ l₂) :=
      mkCirc3DC4_conj_glEquiv (p := 1) (q := α / (l₂ - l₁)) (r := 0) (s := 1) (by norm_num)
        (h23 := by linear_combination div_mul_cancel₀ α hne)
    rcases mkCirc3DC4_diag_normalize k₁ (w₂ - α / (l₂ - l₁) * w₃) w₃ l₁ l₂ with
      ⟨u₂', u₃', hu, ⟨e₃⟩⟩
    exact Or.inl ⟨k₁, u₂', u₃', l₁, l₂, hu, ⟨(e₁.trans e₂).trans e₃⟩⟩

private def jnpaEquivOfAlgEquiv {A B : Type*} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (circ : A →ₗ[ℂ] A →ₗ[ℂ] A) (φ : A ≃ₐ[ℂ] B) :
    JacobiNovikovPoissonEquiv ℂ circ
      (mkBilin3 (fun x y ↦ φ (circ (φ.symm x) (φ.symm y))) (fun _ _ _ ↦ by simp [map_add])
        (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add])
        (fun _ _ _ ↦ by simp [map_smul])) := ⟨φ, fun a b ↦ by simp [mkBilin3]⟩

/-- Complete repaired classification of all 3-dimensional complex Jacobi Novikov-Poisson
algebras. -/
theorem classification_3dim_repaired {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) {circ : A →ₗ[ℂ] A →ₗ[ℂ] A}
    (h : IsJacobiNovikovPoisson circ) :
    (∃ k₁ k₂ k₃ : ℂ,
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ1 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ2 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ4 k₁ k₂ k₃))) ∨
    (∃ k₁ k₂ k₃ : ℂ,
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ5 k₁ k₂ k₃)) ∨
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ6 k₁ k₂ k₃))) ∨
    (∃ k₁ k₂ k₃ : ℂ, Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DJ7 k₁ k₂ k₃))) ∨
    (∃ k₁ u₂ u₃ l₁ l₂ : ℂ,
      ((u₂, u₃) = (0, 0) ∨ (u₂, u₃) = (1, 0) ∨ (u₂, u₃) = (0, 1) ∨ (u₂, u₃) = (1, 1)) ∧
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DC4Diag k₁ u₂ u₃ l₁ l₂))) ∨
    (∃ k₁ u₂ u₃ l : ℂ,
      ((u₂, u₃) = (0, 0) ∨ (u₂, u₃) = (1, 0) ∨ (u₂, u₃) = (0, 1)) ∧
      Nonempty (JacobiNovikovPoissonEquiv ℂ circ (circ3DC4Jordan k₁ u₂ u₃ l))) := by
  rcases exists_algEquiv_alg3 hdim with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · let e₀ := jnpaEquivOfAlgEquiv circ φ; rcases classification_3dim_on_C1 (h.of_equiv e₀) with
      ⟨k₁, k₂, k₃, hC1⟩
    exact Or.inl ⟨k₁, k₂, k₃, hC1.imp (fun ⟨e⟩ ↦ ⟨e₀.trans e⟩)
      (fun h' ↦ h'.imp (fun ⟨e⟩ ↦ ⟨e₀.trans e⟩) (fun ⟨e⟩ ↦ ⟨e₀.trans e⟩))⟩
  · let e₀ := jnpaEquivOfAlgEquiv circ φ; rcases classification_3dim_on_C2 (h.of_equiv e₀) with
      ⟨k₁, k₂, k₃, hC2⟩
    exact Or.inr (Or.inl ⟨k₁, k₂, k₃, hC2.imp (fun ⟨e⟩ ↦ ⟨e₀.trans e⟩) (fun ⟨e⟩ ↦ ⟨e₀.trans e⟩)⟩)
  · let e₀ := jnpaEquivOfAlgEquiv circ φ; rcases classification_3dim_on_C3 (h.of_equiv e₀) with
      ⟨k₁, k₂, k₃, ⟨e⟩⟩
    exact Or.inr (Or.inr (Or.inl ⟨k₁, k₂, k₃, ⟨e₀.trans e⟩⟩))
  · let e₀ := jnpaEquivOfAlgEquiv circ φ
    exact Or.inr (Or.inr (Or.inr ((classification_3dim_on_C4 (h.of_equiv e₀)).imp
      (fun ⟨k₁, u₂, u₃, l₁, l₂, hu, ⟨e⟩⟩ ↦ ⟨k₁, u₂, u₃, l₁, l₂, hu, ⟨e₀.trans e⟩⟩)
      (fun ⟨k₁, u₂, u₃, l, hu, ⟨e⟩⟩ ↦ ⟨k₁, u₂, u₃, l, hu, ⟨e₀.trans e⟩⟩))))

end Papers.arxiv_2602_12516
