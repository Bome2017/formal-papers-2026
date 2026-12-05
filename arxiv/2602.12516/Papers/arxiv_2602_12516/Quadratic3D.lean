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

public import Papers.arxiv_2602_12516.Classifications3D

/-!
# Classification of 3-Dimensional Quadratic Jacobi Novikov-Poisson Algebras

This module formalizes Proposition 3.12 of `arXiv:2602.12516`: the complete classification of
3-dimensional complex quadratic Jacobi Novikov-Poisson algebras up to isomorphism, including the
nonexistence of nondegenerate associative bilinear forms on `Alg3C4`.

## Main declarations
- `not_exists_nondegenerate_assoc_alg3C4`, `not_isQuadraticJNPA_alg3C4`: `Alg3C4` admits no
  nondegenerate associative bilinear form and hence no quadratic JNPA structure.
- `bilin3DC1`, `bilin3DC2`, `bilin3DC3` and their symmetry, associativity, nondegeneracy, and
  classification lemmas.
- `isQuadraticJNPA_3DJ1_zero`, `isQuadraticJNPA_3DJ1_ne_zero`, `isQuadraticJNPA_3DJ2`,
  `isQuadraticJNPA_3DJ3_zero`, `isQuadraticJNPA_3DJ3_ne_zero`, `isQuadraticJNPA_3DJ4_zero`,
  `isQuadraticJNPA_3DJ4_ne_zero`, `isQuadraticJNPA_3DJ5`, `isQuadraticJNPA_3DJ6_zero`,
  `isQuadraticJNPA_3DJ6_ne_zero`, `isQuadraticJNPA_3DJ7`: verification of all 11 rows in the table
  of Proposition 3.12.
- `classification_3dim_quadratic`: every 3-dimensional complex quadratic Jacobi Novikov-Poisson
  algebra is isomorphic to one of the 11 canonical families of Proposition 3.12.

## Source correspondence
- Proposition 3.12 (lines 1539–1570 of `arXiv:2602.12516`): all 11 bilinear-form families and
  `classification_3dim_quadratic`. Note that because `Alg3C4` admits no nondegenerate associative
  bilinear form, the omission on `Alg3C4` in Proposition 2.11 does not affect Proposition 3.12.
-/

public section

namespace Papers.arxiv_2602_12516

/-! ### 1. Nonexistence of Quadratic JNPA Structures on `Alg3C4` -/

/-- `Alg3C4` (`ℂ[s, t]/(s², st, t²)`) admits no nondegenerate associative bilinear form. -/
theorem not_exists_nondegenerate_assoc_alg3C4 (B : LinearMap.BilinForm ℂ Alg3C4)
    (hnd : B.Nondegenerate) (hassoc : ∀ a b c : Alg3C4, B (a * b) c = B a (b * c)) : False := by
  let v₂ : ℂ := B Alg3C4.e₂ 1
  let v₃ : ℂ := B Alg3C4.e₃ 1
  let w : Alg3C4 := if v₂ = 0 ∧ v₃ = 0 then Alg3C4.e₂ else ⟨0, v₃, -v₂⟩
  have hwx : w.x = 0 := by by_cases h : v₂ = 0 ∧ v₃ = 0 <;> simp [w, h]
  have hw_ne : w ≠ 0 := by
    by_cases h : v₂ = 0 ∧ v₃ = 0
    · intro h0; have hy := congrArg Alg3C4.y h0; simp [w, h] at hy
    · intro h0
      have hy := congrArg Alg3C4.y h0; have hz := congrArg Alg3C4.z h0
      simp only [w, h, ↓reduceIte, Alg3C4.zero_y, Alg3C4.zero_z, neg_eq_zero] at hy hz
      exact h ⟨hz, hy⟩
  have hBw1 : B w 1 = 0 := by
    by_cases h : v₂ = 0 ∧ v₃ = 0
    · simp [w, h, v₂]
    · have hw_eq : w = v₃ • Alg3C4.e₂ + (-v₂) • Alg3C4.e₃ := by
        ext <;> simp [w, h]
      rw [hw_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      change v₃ * v₂ + (-v₂) * v₃ = 0
      ring
  have hBwb : ∀ b : Alg3C4, B w b = 0 := fun b ↦ by
    have hmul : w * b = b.x • w := by ext <;> simp [hwx] <;> ring
    calc B w b = B w (b * 1) := by rw [mul_one]
      _ = B (w * b) 1 := (hassoc w b 1).symm
      _ = B (b.x • w) 1 := by rw [hmul]
      _ = b.x * B w 1 := by simp [smul_eq_mul]
      _ = 0 := by rw [hBw1, mul_zero]
  exact hw_ne (hnd.1 w hBwb)

/-- `Alg3C4` admits no quadratic Jacobi Novikov-Poisson algebra structure. -/
theorem not_isQuadraticJNPA_alg3C4 (circ : Alg3C4 →ₗ[ℂ] Alg3C4 →ₗ[ℂ] Alg3C4)
    (B : LinearMap.BilinForm ℂ Alg3C4) (h : IsQuadraticJNPA circ B) : False := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff] at h
  exact not_exists_nondegenerate_assoc_alg3C4 B h.2.2.1 h.2.2.2.1

/-! ### 2. Canonical Associative Bilinear Forms on `Alg3C1`, `Alg3C2`, `Alg3C3` -/

/-- Canonical associative symmetric bilinear form on `Alg3C1` with metric matrix
`[[g₁₁, g₁₂, g₁₃], [g₁₂, g₁₃, 0], [g₁₃, 0, 0]]`. -/
def bilin3DC1 (g₁₁ g₁₂ g₁₃ : ℂ) : LinearMap.BilinForm ℂ Alg3C1 :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x) +
      g₁₃ * (a.x * b.z + a.y * b.y + a.z * b.x))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem bilin3DC1_apply (g₁₁ g₁₂ g₁₃ : ℂ) (a b : Alg3C1) :
    bilin3DC1 g₁₁ g₁₂ g₁₃ a b = g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x) +
      g₁₃ * (a.x * b.z + a.y * b.y + a.z * b.x) := by rfl

theorem bilin3DC1_isSymm (g₁₁ g₁₂ g₁₃ : ℂ) : (bilin3DC1 g₁₁ g₁₂ g₁₃).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro a b; simp; ring

theorem bilin3DC1_assoc (g₁₁ g₁₂ g₁₃ : ℂ) (a b c : Alg3C1) :
    bilin3DC1 g₁₁ g₁₂ g₁₃ (a * b) c = bilin3DC1 g₁₁ g₁₂ g₁₃ a (b * c) := by
  simp; ring

/-- `bilin3DC1 g₁₁ g₁₂ g₁₃` is nondegenerate if and only if `g₁₃ ≠ 0`. -/
theorem bilin3DC1_nondegenerate_iff (g₁₁ g₁₂ g₁₃ : ℂ) :
    (bilin3DC1 g₁₁ g₁₂ g₁₃).Nondegenerate ↔ g₁₃ ≠ 0 := by
  refine ⟨fun h hg13 ↦ ?_, fun hg13 ↦ ?_⟩
  · have he3 : Alg3C1.e₃ = 0 := h.1 Alg3C1.e₃ fun y ↦ by simp [hg13]
    have hz := congrArg Alg3C1.z he3; simp at hz
  · have hleft : ∀ a : Alg3C1, (∀ b : Alg3C1, bilin3DC1 g₁₁ g₁₂ g₁₃ a b = 0) → a = 0 := by
      intro a ha
      have h3 := ha Alg3C1.e₃; simp only [bilin3DC1_apply, Alg3C1.e₃_x, Alg3C1.e₃_y, Alg3C1.e₃_z,
        mul_zero, mul_one, add_zero, zero_add] at h3
      have hax : a.x = 0 := (mul_eq_zero.mp h3).resolve_left hg13
      have h2 := ha Alg3C1.e₂; simp only [bilin3DC1_apply, hax, Alg3C1.e₂_x, Alg3C1.e₂_y,
        Alg3C1.e₂_z, mul_zero, mul_one, add_zero, zero_add] at h2
      have hay : a.y = 0 := (mul_eq_zero.mp h2).resolve_left hg13
      have h1 := ha Alg3C1.e₁; simp only [bilin3DC1_apply, hax, hay, Alg3C1.e₁_x, Alg3C1.e₁_y,
        Alg3C1.e₁_z, mul_zero, mul_one, add_zero, zero_add] at h1
      have haz : a.z = 0 := (mul_eq_zero.mp h1).resolve_left hg13
      ext <;> simp [hax, hay, haz]
    exact ⟨hleft, fun b hb ↦ hleft b fun a ↦ by rw [(bilin3DC1_isSymm ..).eq]; exact hb a⟩

/-- Every symmetric associative bilinear form on `Alg3C1` has the form `bilin3DC1`. -/
theorem eq_bilin3DC1_of_symm_assoc {B : LinearMap.BilinForm ℂ Alg3C1}
    (hsymm : B.IsSymm) (hassoc : ∀ a b c : Alg3C1, B (a * b) c = B a (b * c)) :
    B = bilin3DC1 (B Alg3C1.e₁ Alg3C1.e₁) (B Alg3C1.e₁ Alg3C1.e₂) (B Alg3C1.e₁ Alg3C1.e₃) := by
  have h21 := hsymm.eq Alg3C1.e₂ Alg3C1.e₁
  have h31 := hsymm.eq Alg3C1.e₃ Alg3C1.e₁
  have h22 : B Alg3C1.e₂ Alg3C1.e₂ = B Alg3C1.e₁ Alg3C1.e₃ := by
    have h := hassoc Alg3C1.e₁ Alg3C1.e₂ Alg3C1.e₂
    rw [Alg3C1.e₁_eq_one, one_mul, Alg3C1.e₂_mul_e₂, ← Alg3C1.e₁_eq_one] at h; exact h
  have h23 : B Alg3C1.e₂ Alg3C1.e₃ = 0 := by
    have h := hassoc Alg3C1.e₁ Alg3C1.e₂ Alg3C1.e₃
    rw [Alg3C1.e₁_eq_one, one_mul, Alg3C1.e₂_mul_e₃, map_zero] at h; exact h
  have h32 : B Alg3C1.e₃ Alg3C1.e₂ = 0 := by rw [hsymm.eq, h23]
  have h33 : B Alg3C1.e₃ Alg3C1.e₃ = 0 := by
    have h := hassoc Alg3C1.e₁ Alg3C1.e₃ Alg3C1.e₃
    rw [Alg3C1.e₁_eq_one, one_mul, Alg3C1.e₃_mul_e₃, map_zero] at h; exact h
  ext a b
  conv_lhs => rw [a.eq_smul_e₁_add_smul_e₂_add_smul_e₃, b.eq_smul_e₁_add_smul_e₂_add_smul_e₃]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h21, h31, h22, h23, h32, h33, bilin3DC1_apply]
  ring

/-- Canonical associative symmetric bilinear form on `Alg3C2` with metric matrix
`[[g₁₁, g₁₂, g₁₃], [g₁₂, g₁₂, 0], [g₁₃, 0, 0]]`. -/
def bilin3DC2 (g₁₁ g₁₂ g₁₃ : ℂ) : LinearMap.BilinForm ℂ Alg3C2 :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x + a.y * b.y) +
      g₁₃ * (a.x * b.z + a.z * b.x))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem bilin3DC2_apply (g₁₁ g₁₂ g₁₃ : ℂ) (a b : Alg3C2) :
    bilin3DC2 g₁₁ g₁₂ g₁₃ a b = g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x + a.y * b.y) +
      g₁₃ * (a.x * b.z + a.z * b.x) := by rfl

theorem bilin3DC2_isSymm (g₁₁ g₁₂ g₁₃ : ℂ) : (bilin3DC2 g₁₁ g₁₂ g₁₃).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro a b; simp; ring

theorem bilin3DC2_assoc (g₁₁ g₁₂ g₁₃ : ℂ) (a b c : Alg3C2) :
    bilin3DC2 g₁₁ g₁₂ g₁₃ (a * b) c = bilin3DC2 g₁₁ g₁₂ g₁₃ a (b * c) := by
  simp; ring

/-- `bilin3DC2 g₁₁ g₁₂ g₁₃` is nondegenerate if and only if `g₁₂ ≠ 0` and `g₁₃ ≠ 0`. -/
theorem bilin3DC2_nondegenerate_iff (g₁₁ g₁₂ g₁₃ : ℂ) :
    (bilin3DC2 g₁₁ g₁₂ g₁₃).Nondegenerate ↔ g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 := by
  refine ⟨fun h ↦ ⟨fun hg12 ↦ ?_, fun hg13 ↦ ?_⟩, fun ⟨hg12, hg13⟩ ↦ ?_⟩
  · have he2 : Alg3C2.e₂ = 0 := h.1 Alg3C2.e₂ fun y ↦ by simp [hg12]
    have hy := congrArg Alg3C2.y he2; simp at hy
  · have he3 : Alg3C2.e₃ = 0 := h.1 Alg3C2.e₃ fun y ↦ by simp [hg13]
    have hz := congrArg Alg3C2.z he3; simp at hz
  · have hleft : ∀ a : Alg3C2, (∀ b : Alg3C2, bilin3DC2 g₁₁ g₁₂ g₁₃ a b = 0) → a = 0 := by
      intro a ha
      have h3 := ha Alg3C2.e₃; simp only [bilin3DC2_apply, Alg3C2.e₃_x, Alg3C2.e₃_y, Alg3C2.e₃_z,
        mul_zero, mul_one, add_zero, zero_add] at h3
      have hax : a.x = 0 := (mul_eq_zero.mp h3).resolve_left hg13
      have h2 := ha Alg3C2.e₂; simp only [bilin3DC2_apply, hax, Alg3C2.e₂_x, Alg3C2.e₂_y,
        Alg3C2.e₂_z, mul_zero, mul_one, add_zero, zero_add] at h2
      have hay : a.y = 0 := (mul_eq_zero.mp h2).resolve_left hg12
      have h1 := ha Alg3C2.e₁; simp only [bilin3DC2_apply, hax, hay, Alg3C2.e₁_x, Alg3C2.e₁_y,
        Alg3C2.e₁_z, mul_zero, mul_one, add_zero, zero_add] at h1
      have haz : a.z = 0 := (mul_eq_zero.mp h1).resolve_left hg13
      ext <;> simp [hax, hay, haz]
    exact ⟨hleft, fun b hb ↦ hleft b fun a ↦ by rw [(bilin3DC2_isSymm ..).eq]; exact hb a⟩

/-- Every symmetric associative bilinear form on `Alg3C2` has the form `bilin3DC2`. -/
theorem eq_bilin3DC2_of_symm_assoc {B : LinearMap.BilinForm ℂ Alg3C2}
    (hsymm : B.IsSymm) (hassoc : ∀ a b c : Alg3C2, B (a * b) c = B a (b * c)) :
    B = bilin3DC2 (B Alg3C2.e₁ Alg3C2.e₁) (B Alg3C2.e₁ Alg3C2.e₂) (B Alg3C2.e₁ Alg3C2.e₃) := by
  have h21 := hsymm.eq Alg3C2.e₂ Alg3C2.e₁
  have h31 := hsymm.eq Alg3C2.e₃ Alg3C2.e₁
  have h22 : B Alg3C2.e₂ Alg3C2.e₂ = B Alg3C2.e₁ Alg3C2.e₂ := by
    have h := hassoc Alg3C2.e₁ Alg3C2.e₂ Alg3C2.e₂
    rw [Alg3C2.e₁_eq_one, one_mul, Alg3C2.e₂_mul_e₂, ← Alg3C2.e₁_eq_one] at h; exact h
  have h23 : B Alg3C2.e₂ Alg3C2.e₃ = 0 := by
    have h := hassoc Alg3C2.e₁ Alg3C2.e₂ Alg3C2.e₃
    rw [Alg3C2.e₁_eq_one, one_mul, Alg3C2.e₂_mul_e₃, map_zero] at h; exact h
  have h32 : B Alg3C2.e₃ Alg3C2.e₂ = 0 := by rw [hsymm.eq, h23]
  have h33 : B Alg3C2.e₃ Alg3C2.e₃ = 0 := by
    have h := hassoc Alg3C2.e₁ Alg3C2.e₃ Alg3C2.e₃
    rw [Alg3C2.e₁_eq_one, one_mul, Alg3C2.e₃_mul_e₃, map_zero] at h; exact h
  ext a b
  conv_lhs => rw [a.eq_smul_e₁_add_smul_e₂_add_smul_e₃, b.eq_smul_e₁_add_smul_e₂_add_smul_e₃]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h21, h31, h22, h23, h32, h33, bilin3DC2_apply]
  ring

/-- Canonical associative symmetric bilinear form on `Alg3C3` with metric matrix
`[[g₁₁, g₁₂, g₁₃], [g₁₂, g₁₂, 0], [g₁₃, 0, g₁₃]]`. -/
def bilin3DC3 (g₁₁ g₁₂ g₁₃ : ℂ) : LinearMap.BilinForm ℂ Alg3C3 :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x + a.y * b.y) +
      g₁₃ * (a.x * b.z + a.z * b.x + a.z * b.z))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem bilin3DC3_apply (g₁₁ g₁₂ g₁₃ : ℂ) (a b : Alg3C3) :
    bilin3DC3 g₁₁ g₁₂ g₁₃ a b = g₁₁ * a.x * b.x + g₁₂ * (a.x * b.y + a.y * b.x + a.y * b.y) +
      g₁₃ * (a.x * b.z + a.z * b.x + a.z * b.z) := by rfl

theorem bilin3DC3_isSymm (g₁₁ g₁₂ g₁₃ : ℂ) : (bilin3DC3 g₁₁ g₁₂ g₁₃).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro a b; simp; ring

theorem bilin3DC3_assoc (g₁₁ g₁₂ g₁₃ : ℂ) (a b c : Alg3C3) :
    bilin3DC3 g₁₁ g₁₂ g₁₃ (a * b) c = bilin3DC3 g₁₁ g₁₂ g₁₃ a (b * c) := by
  simp; ring

/-- `bilin3DC3 g₁₁ g₁₂ g₁₃` is nondegenerate iff `g₁₂ ≠ 0`, `g₁₃ ≠ 0`, and `g₁₁ ≠ g₁₂ + g₁₃`. -/
theorem bilin3DC3_nondegenerate_iff (g₁₁ g₁₂ g₁₃ : ℂ) :
    (bilin3DC3 g₁₁ g₁₂ g₁₃).Nondegenerate ↔ g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 ∧ g₁₁ ≠ g₁₂ + g₁₃ := by
  refine ⟨fun h ↦ ⟨fun hg12 ↦ ?_, fun hg13 ↦ ?_, fun hsum ↦ ?_⟩, fun ⟨hg12, hg13, hne⟩ ↦ ?_⟩
  · have he2 : Alg3C3.e₂ = 0 := h.1 Alg3C3.e₂ fun y ↦ by simp [hg12]
    have hy := congrArg Alg3C3.y he2; simp at hy
  · have he3 : Alg3C3.e₃ = 0 := h.1 Alg3C3.e₃ fun y ↦ by simp [hg13]
    have hz := congrArg Alg3C3.z he3; simp at hz
  · have hv : (⟨1, -1, -1⟩ : Alg3C3) = 0 := h.1 ⟨1, -1, -1⟩ fun y ↦ by simp [hsum]; ring
    have hx := congrArg Alg3C3.x hv; simp at hx
  · have hleft : ∀ a : Alg3C3, (∀ b : Alg3C3, bilin3DC3 g₁₁ g₁₂ g₁₃ a b = 0) → a = 0 := by
      intro a ha
      have h1 := ha Alg3C3.e₁; have h2 := ha Alg3C3.e₂; have h3 := ha Alg3C3.e₃
      simp only [bilin3DC3_apply, Alg3C3.e₁_x, Alg3C3.e₁_y, Alg3C3.e₁_z, Alg3C3.e₂_x, Alg3C3.e₂_y,
        Alg3C3.e₂_z, Alg3C3.e₃_x, Alg3C3.e₃_y, Alg3C3.e₃_z, mul_zero, mul_one, add_zero,
        zero_add] at h1 h2 h3
      have hdiff : (g₁₁ - (g₁₂ + g₁₃)) * a.x = 0 := by linear_combination h1 - h2 - h3
      have hax : a.x = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
      rw [hax, zero_add] at h2 h3
      have hay : a.y = 0 := (mul_eq_zero.mp h2).resolve_left hg12
      have haz : a.z = 0 := (mul_eq_zero.mp h3).resolve_left hg13
      ext <;> simp [hax, hay, haz]
    exact ⟨hleft, fun b hb ↦ hleft b fun a ↦ by rw [(bilin3DC3_isSymm ..).eq]; exact hb a⟩

/-- Every symmetric associative bilinear form on `Alg3C3` has the form `bilin3DC3`. -/
theorem eq_bilin3DC3_of_symm_assoc {B : LinearMap.BilinForm ℂ Alg3C3}
    (hsymm : B.IsSymm) (hassoc : ∀ a b c : Alg3C3, B (a * b) c = B a (b * c)) :
    B = bilin3DC3 (B Alg3C3.e₁ Alg3C3.e₁) (B Alg3C3.e₁ Alg3C3.e₂) (B Alg3C3.e₁ Alg3C3.e₃) := by
  have h21 := hsymm.eq Alg3C3.e₂ Alg3C3.e₁
  have h31 := hsymm.eq Alg3C3.e₃ Alg3C3.e₁
  have h22 : B Alg3C3.e₂ Alg3C3.e₂ = B Alg3C3.e₁ Alg3C3.e₂ := by
    have h := hassoc Alg3C3.e₁ Alg3C3.e₂ Alg3C3.e₂
    rw [Alg3C3.e₁_eq_one, one_mul, Alg3C3.e₂_mul_e₂, ← Alg3C3.e₁_eq_one] at h; exact h
  have h23 : B Alg3C3.e₂ Alg3C3.e₃ = 0 := by
    have h := hassoc Alg3C3.e₁ Alg3C3.e₂ Alg3C3.e₃
    rw [Alg3C3.e₁_eq_one, one_mul, Alg3C3.e₂_mul_e₃, map_zero] at h; exact h
  have h32 : B Alg3C3.e₃ Alg3C3.e₂ = 0 := by rw [hsymm.eq, h23]
  have h33 : B Alg3C3.e₃ Alg3C3.e₃ = B Alg3C3.e₁ Alg3C3.e₃ := by
    have h := hassoc Alg3C3.e₁ Alg3C3.e₃ Alg3C3.e₃
    rw [Alg3C3.e₁_eq_one, one_mul, Alg3C3.e₃_mul_e₃, ← Alg3C3.e₁_eq_one] at h; exact h
  ext a b
  conv_lhs => rw [a.eq_smul_e₁_add_smul_e₂_add_smul_e₃, b.eq_smul_e₁_add_smul_e₂_add_smul_e₃]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h21, h31, h22, h23, h32, h33, bilin3DC3_apply]
  ring

/-! ### 3. Verification of All Eleven Families of Proposition 3.12 -/

/-- Row 1 of Proposition 3.12: `(J1)` with `k₁ = k₂ = k₃ = 0` and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ1_zero (g₁₁ g₁₂ : ℂ) {g₁₃ : ℂ} (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ1 0 0 0) (bilin3DC1 g₁₁ g₁₂ g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ1 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp⟩⟩

/-- Row 2 of Proposition 3.12: `(J1)` with `k₁ ≠ 0`, `k₂ = -k₁ / 2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ1_ne_zero {k₁ g₁₃ : ℂ} (k₃ : ℂ) (hk₁ : k₁ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ1 k₁ (-k₁ / 2) k₃)
      (bilin3DC1 0 (-(2 * k₃) / (3 * k₁) * g₁₃) g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ1 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; field_simp [hk₁]; ring⟩⟩

/-- Row 3 of Proposition 3.12: `(J2)` with `k₁ ≠ 0`, `k₂ = -k₁ / 2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ2 {k₁ g₁₃ : ℂ} (k₃ : ℂ) (hk₁ : k₁ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ2 k₁ (-k₁ / 2) k₃)
      (bilin3DC1 (-(1 / k₁) * g₁₃) (-(2 * k₃) / (3 * k₁) * g₁₃) g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ2 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; field_simp [hk₁]; ring⟩⟩

/-- Row 4 of Proposition 3.12: `(J3)` with `k₁ = k₂ = 0`, `k₃ = -2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ3_zero (g₁₁ : ℂ) {g₁₃ : ℂ} (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ3 0 0 (-2)) (bilin3DC1 g₁₁ (-g₁₃) g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ3 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; ring⟩⟩

/-- Row 5 of Proposition 3.12: `(J3)` with `k₁ ≠ 0`, `k₂ = -k₁ / 2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ3_ne_zero {k₁ g₁₃ : ℂ} (k₃ : ℂ) (hk₁ : k₁ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ3 k₁ (-k₁ / 2) k₃)
      (bilin3DC1 ((-3 * k₁ + 2 * k₃ + 4) / (3 * k₁ ^ 2) * g₁₃)
        (-(2 * k₃ + 4) / (3 * k₁) * g₁₃) g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ3 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; field_simp [hk₁]; ring⟩⟩

/-- Row 6 of Proposition 3.12: `(J4)` with `k₁ = k₂ = 0`, `k₃ = -2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ4_zero (g₁₁ : ℂ) {g₁₃ : ℂ} (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ4 0 0 (-2)) (bilin3DC1 g₁₁ 0 g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ4 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; ring⟩⟩

/-- Row 7 of Proposition 3.12: `(J4)` with `k₁ ≠ 0`, `k₂ = -k₁ / 2`, and `g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ4_ne_zero {k₁ g₁₃ : ℂ} (k₃ : ℂ) (hk₁ : k₁ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ4 k₁ (-k₁ / 2) k₃)
      (bilin3DC1 ((2 * k₃ + 4) / (3 * k₁ ^ 2) * g₁₃) (-(2 * k₃ + 4) / (3 * k₁) * g₁₃) g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ4 .., bilin3DC1_isSymm ..,
    (bilin3DC1_nondegenerate_iff ..).mpr hg₁₃,
    ⟨bilin3DC1_assoc _ _ _, fun _ _ _ ↦ by simp; field_simp [hk₁]; ring⟩⟩

/-- Row 8 of Proposition 3.12: `(J5)` with `k₁ ≠ 0`, `k₂ = -k₁`, `k₃ = -2 k₁`, and
`g₁₂, g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ5 {k₁ g₁₂ g₁₃ : ℂ} (hk₁ : k₁ ≠ 0) (hg₁₂ : g₁₂ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ5 k₁ (-k₁) (-2 * k₁))
      (bilin3DC2 (g₁₂ - (1 / k₁) * g₁₃) g₁₂ g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ5 .., bilin3DC2_isSymm ..,
    (bilin3DC2_nondegenerate_iff ..).mpr ⟨hg₁₂, hg₁₃⟩,
    ⟨bilin3DC2_assoc _ _ _, fun _ _ _ ↦ by simp; field_simp [hk₁]; ring⟩⟩

/-- Row 9 of Proposition 3.12: `(J6)` with `k₁ = k₂ = k₃ = 0` and `g₁₂, g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ6_zero (g₁₁ : ℂ) {g₁₂ g₁₃ : ℂ} (hg₁₂ : g₁₂ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ6 0 0 0) (bilin3DC2 g₁₁ g₁₂ g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ6 .., bilin3DC2_isSymm ..,
    (bilin3DC2_nondegenerate_iff ..).mpr ⟨hg₁₂, hg₁₃⟩,
    ⟨bilin3DC2_assoc _ _ _, fun _ _ _ ↦ by simp⟩⟩

/-- Row 10 of Proposition 3.12: `(J6)` with `k₁ ≠ 0`, `k₂ = -k₁`, `k₃ = -2 k₁`, and
`g₁₂, g₁₃ ≠ 0`. -/
theorem isQuadraticJNPA_3DJ6_ne_zero {k₁ g₁₂ g₁₃ : ℂ} (hg₁₂ : g₁₂ ≠ 0) (hg₁₃ : g₁₃ ≠ 0) :
    IsQuadraticJNPA (circ3DJ6 k₁ (-k₁) (-2 * k₁)) (bilin3DC2 g₁₂ g₁₂ g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ6 .., bilin3DC2_isSymm ..,
    (bilin3DC2_nondegenerate_iff ..).mpr ⟨hg₁₂, hg₁₃⟩,
    ⟨bilin3DC2_assoc _ _ _, fun _ _ _ ↦ by simp; ring⟩⟩

/-- Row 11 of Proposition 3.12: `(J7)` with `k₁ = k₂ = k₃ = 0`, `g₁₂, g₁₃ ≠ 0`, and
`g₁₁ ≠ g₁₂ + g₁₃`. -/
theorem isQuadraticJNPA_3DJ7 {g₁₁ g₁₂ g₁₃ : ℂ} (hg₁₂ : g₁₂ ≠ 0) (hg₁₃ : g₁₃ ≠ 0)
    (hne : g₁₁ ≠ g₁₂ + g₁₃) :
    IsQuadraticJNPA (circ3DJ7 0 0 0) (bilin3DC3 g₁₁ g₁₂ g₁₃) := by
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff]
  exact ⟨isJacobiNovikovPoisson_circ3DJ7 .., bilin3DC3_isSymm ..,
    (bilin3DC3_nondegenerate_iff ..).mpr ⟨hg₁₂, hg₁₃, hne⟩,
    ⟨bilin3DC3_assoc _ _ _, fun _ _ _ ↦ by simp⟩⟩

/-! ### 4. Proposition 3.12: Complete Classification Theorem -/

private def liftQuadraticEquiv3 {A₁ A₂ : Type*} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {circ₁ : A₁ →ₗ[ℂ] A₁ →ₗ[ℂ] A₁}
    {circ₂ : A₂ →ₗ[ℂ] A₂ →ₗ[ℂ] A₂} (e : JacobiNovikovPoissonEquiv ℂ circ₁ circ₂)
    (B : LinearMap.BilinForm ℂ A₁) :
    QuadraticJacobiNovikovPoissonEquiv ℂ circ₁ B circ₂
      (LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B) where
  toJacobiNovikovPoissonEquiv := e
  map_bilin' a b := by
    change B (e.toAlgEquiv.symm (e.toAlgEquiv a)) (e.toAlgEquiv.symm (e.toAlgEquiv b)) = B a b
    simp

/-- Proposition 3.12 (lines 1539–1570): Every 3-dimensional complex quadratic Jacobi Novikov-Poisson
algebra is isomorphic to one of the 11 canonical families in Proposition 3.12. -/
theorem classification_3dim_quadratic {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) {circ : A →ₗ[ℂ] A →ₗ[ℂ] A}
    {B : LinearMap.BilinForm ℂ A} (h : IsQuadraticJNPA circ B) :
    (∃ g₁₁ g₁₂ g₁₃ : ℂ, g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ1 0 0 0) (bilin3DC1 g₁₁ g₁₂ g₁₃))) ∨
    (∃ k₁ k₃ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ1 k₁ (-k₁ / 2) k₃)
        (bilin3DC1 0 (-(2 * k₃) / (3 * k₁) * g₁₃) g₁₃))) ∨
    (∃ k₁ k₃ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ2 k₁ (-k₁ / 2) k₃)
        (bilin3DC1 (-(1 / k₁) * g₁₃) (-(2 * k₃) / (3 * k₁) * g₁₃) g₁₃))) ∨
    (∃ g₁₁ g₁₃ : ℂ, g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ3 0 0 (-2)) (bilin3DC1 g₁₁ (-g₁₃) g₁₃))) ∨
    (∃ k₁ k₃ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ3 k₁ (-k₁ / 2) k₃)
        (bilin3DC1 ((-3 * k₁ + 2 * k₃ + 4) / (3 * k₁ ^ 2) * g₁₃)
          (-(2 * k₃ + 4) / (3 * k₁) * g₁₃) g₁₃))) ∨
    (∃ g₁₁ g₁₃ : ℂ, g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ4 0 0 (-2)) (bilin3DC1 g₁₁ 0 g₁₃))) ∨
    (∃ k₁ k₃ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ4 k₁ (-k₁ / 2) k₃)
        (bilin3DC1 ((2 * k₃ + 4) / (3 * k₁ ^ 2) * g₁₃)
          (-(2 * k₃ + 4) / (3 * k₁) * g₁₃) g₁₃))) ∨
    (∃ k₁ g₁₂ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ5 k₁ (-k₁) (-2 * k₁))
        (bilin3DC2 (g₁₂ - (1 / k₁) * g₁₃) g₁₂ g₁₃))) ∨
    (∃ g₁₁ g₁₂ g₁₃ : ℂ, g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ6 0 0 0) (bilin3DC2 g₁₁ g₁₂ g₁₃))) ∨
    (∃ k₁ g₁₂ g₁₃ : ℂ, k₁ ≠ 0 ∧ g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ6 k₁ (-k₁) (-2 * k₁)) (bilin3DC2 g₁₂ g₁₂ g₁₃))) ∨
    (∃ g₁₁ g₁₂ g₁₃ : ℂ, g₁₂ ≠ 0 ∧ g₁₃ ≠ 0 ∧ g₁₁ ≠ g₁₂ + g₁₃ ∧
      Nonempty (QuadraticJacobiNovikovPoissonEquiv ℂ circ B
        (circ3DJ7 0 0 0) (bilin3DC3 g₁₁ g₁₂ g₁₃))) := by
  have hjnpa : IsJacobiNovikovPoisson circ := ((isQuadraticJNPA_iff circ B).mp h).1
  rcases classification_3dim_repaired hdim hjnpa with
    ⟨k₁, k₂, k₃, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ | ⟨k₁, k₂, k₃, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ | ⟨k₁, k₂, k₃, ⟨e⟩⟩ |
    ⟨_, _, _, _, _, _, ⟨e⟩⟩ | ⟨_, _, _, _, _, ⟨e⟩⟩
  · -- Case (J1)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C1.e₁ Alg3C1.e₁; set g₁₂ := B' Alg3C1.e₁ Alg3C1.e₂
    set g₁₃ := B' Alg3C1.e₁ Alg3C1.e₃
    have hB' : B' = bilin3DC1 g₁₁ g₁₂ g₁₃ := eq_bilin3DC1_of_symm_assoc hq.2.1 hinv.1
    have hg₁₃ : g₁₃ ≠ 0 := (bilin3DC1_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1)
    have h1 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₁
    have h2 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₂
    have h3 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ1_apply, bilin3DC1_apply, Alg3C1.e₁_x, Alg3C1.e₁_y,
      Alg3C1.e₁_z, Alg3C1.e₂_x, Alg3C1.e₂_y, Alg3C1.e₂_z, Alg3C1.e₃_x, Alg3C1.e₃_y, Alg3C1.e₃_z,
      Alg3C1.add_x, Alg3C1.add_y, Alg3C1.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ / 2 := by
      have hm : (k₁ + 2 * k₂) * g₁₃ = 0 := by linear_combination h3
      linear_combination (1 / 2 : ℂ) * ((mul_eq_zero.mp hm).resolve_right hg₁₃)
    by_cases hk1 : k₁ = 0
    · subst hk1; have hk20 : k₂ = 0 := by simpa using hk2
      subst hk20
      have hk3 : k₃ = 0 := (mul_eq_zero.mp (by linear_combination h2 : k₃ * g₁₃ = 0)).resolve_right
        hg₁₃
      subst hk3
      exact Or.inl ⟨g₁₁, g₁₂, g₁₃, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩
    · have hg11 : g₁₁ = 0 := (mul_eq_zero.mp
        (by linear_combination (1 / 3 : ℂ) * h1 : k₁ * g₁₁ = 0)).resolve_left hk1
      have hg12 : g₁₂ = -(2 * k₃) / (3 * k₁) * g₁₃ := by
        rw [hk2] at h2; field_simp [hk1]; linear_combination (2 : ℂ) * h2
      subst hk2; rw [hg11, hg12] at hB'
      exact Or.inr (Or.inl ⟨k₁, k₃, g₁₃, hk1, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩)
  · -- Case (J2)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C1.e₁ Alg3C1.e₁; set g₁₂ := B' Alg3C1.e₁ Alg3C1.e₂
    set g₁₃ := B' Alg3C1.e₁ Alg3C1.e₃
    have hB' : B' = bilin3DC1 g₁₁ g₁₂ g₁₃ := eq_bilin3DC1_of_symm_assoc hq.2.1 hinv.1
    have hg₁₃ : g₁₃ ≠ 0 := (bilin3DC1_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1)
    have h1 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₁
    have h2 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₂
    have h3 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ2_apply, bilin3DC1_apply, Alg3C1.e₁_x, Alg3C1.e₁_y,
      Alg3C1.e₁_z, Alg3C1.e₂_x, Alg3C1.e₂_y, Alg3C1.e₂_z, Alg3C1.e₃_x, Alg3C1.e₃_y, Alg3C1.e₃_z,
      Alg3C1.add_x, Alg3C1.add_y, Alg3C1.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ / 2 := by
      have hm : (k₁ + 2 * k₂) * g₁₃ = 0 := by linear_combination h3
      linear_combination (1 / 2 : ℂ) * ((mul_eq_zero.mp hm).resolve_right hg₁₃)
    have hrel1 : k₁ * g₁₁ + g₁₃ = 0 := by linear_combination (1 / 3 : ℂ) * h1
    have hk1 : k₁ ≠ 0 := fun h0 ↦ hg₁₃ (by simpa [h0] using hrel1)
    have hg11 : g₁₁ = -(1 / k₁) * g₁₃ := by field_simp [hk1]; linear_combination hrel1
    have hg12 : g₁₂ = -(2 * k₃) / (3 * k₁) * g₁₃ := by
      rw [hk2] at h2; field_simp [hk1]; linear_combination (2 : ℂ) * h2
    subst hk2; rw [hg11, hg12] at hB'
    exact Or.inr (Or.inr (Or.inl ⟨k₁, k₃, g₁₃, hk1, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩))
  · -- Case (J4)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C1.e₁ Alg3C1.e₁; set g₁₂ := B' Alg3C1.e₁ Alg3C1.e₂
    set g₁₃ := B' Alg3C1.e₁ Alg3C1.e₃
    have hB' : B' = bilin3DC1 g₁₁ g₁₂ g₁₃ := eq_bilin3DC1_of_symm_assoc hq.2.1 hinv.1
    have hg₁₃ : g₁₃ ≠ 0 := (bilin3DC1_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1)
    have h1 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₁
    have h2 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₂
    have h3 := hinv.2 Alg3C1.e₁ Alg3C1.e₁ Alg3C1.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ4_apply, bilin3DC1_apply, Alg3C1.e₁_x, Alg3C1.e₁_y,
      Alg3C1.e₁_z, Alg3C1.e₂_x, Alg3C1.e₂_y, Alg3C1.e₂_z, Alg3C1.e₃_x, Alg3C1.e₃_y, Alg3C1.e₃_z,
      Alg3C1.add_x, Alg3C1.add_y, Alg3C1.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ / 2 := by
      have hm : (k₁ + 2 * k₂) * g₁₃ = 0 := by linear_combination h3
      linear_combination (1 / 2 : ℂ) * ((mul_eq_zero.mp hm).resolve_right hg₁₃)
    have hrel1 : k₁ * g₁₁ + g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * h1
    by_cases hk1 : k₁ = 0
    · subst hk1; have hk20 : k₂ = 0 := by simpa using hk2
      subst hk20
      have hg12 : g₁₂ = 0 := by simpa using hrel1
      have hk3 : k₃ = -2 := by
        have hm : (k₃ + 2) * g₁₃ = 0 := by rw [hg12] at h2; linear_combination h2
        linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₃
      subst hk3; rw [hg12] at hB'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨g₁₁, g₁₃, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩)))))
    · have hg12 : g₁₂ = -(2 * k₃ + 4) / (3 * k₁) * g₁₃ := by
        rw [hk2] at h2; field_simp [hk1]; linear_combination (2 : ℂ) * h2
      have hg11 : g₁₁ = (2 * k₃ + 4) / (3 * k₁ ^ 2) * g₁₃ := by
        rw [hg12] at hrel1; field_simp [hk1] at hrel1 ⊢; linear_combination hrel1
      subst hk2; rw [hg11, hg12] at hB'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k₁, k₃, g₁₃, hk1, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩))))))
  · -- Case (J5)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C2.e₁ Alg3C2.e₁; set g₁₂ := B' Alg3C2.e₁ Alg3C2.e₂
    set g₁₃ := B' Alg3C2.e₁ Alg3C2.e₃
    have hB' : B' = bilin3DC2 g₁₁ g₁₂ g₁₃ := eq_bilin3DC2_of_symm_assoc hq.2.1 hinv.1
    rcases (bilin3DC2_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1) with ⟨hg₁₂, hg₁₃⟩
    have h1 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₁
    have h2 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₂
    have h3 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ5_apply, bilin3DC2_apply, Alg3C2.e₁_x, Alg3C2.e₁_y,
      Alg3C2.e₁_z, Alg3C2.e₂_x, Alg3C2.e₂_y, Alg3C2.e₂_z, Alg3C2.e₃_x, Alg3C2.e₃_y, Alg3C2.e₃_z,
      Alg3C2.add_x, Alg3C2.add_y, Alg3C2.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ := by
      have hm : (k₁ + k₂) * g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * h2
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₂
    have hk3 : k₃ = -2 * k₁ := by
      have hm : (2 * k₁ + k₃) * g₁₃ = 0 := by linear_combination h3
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₃
    have hrel1 : k₁ * (g₁₁ - g₁₂) + g₁₃ = 0 := by
      rw [hk2] at h1; linear_combination (1 / 3 : ℂ) * h1
    have hk1 : k₁ ≠ 0 := fun h0 ↦ hg₁₃ (by simpa [h0] using hrel1)
    have hg11 : g₁₁ = g₁₂ - (1 / k₁) * g₁₃ := by field_simp [hk1]; linear_combination hrel1
    subst hk2; subst hk3; rw [hg11] at hB'
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k₁, g₁₂, g₁₃, hk1, hg₁₂, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩)))))))
  · -- Case (J6)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C2.e₁ Alg3C2.e₁; set g₁₂ := B' Alg3C2.e₁ Alg3C2.e₂
    set g₁₃ := B' Alg3C2.e₁ Alg3C2.e₃
    have hB' : B' = bilin3DC2 g₁₁ g₁₂ g₁₃ := eq_bilin3DC2_of_symm_assoc hq.2.1 hinv.1
    rcases (bilin3DC2_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1) with ⟨hg₁₂, hg₁₃⟩
    have h1 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₁
    have h2 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₂
    have h3 := hinv.2 Alg3C2.e₁ Alg3C2.e₁ Alg3C2.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ6_apply, bilin3DC2_apply, Alg3C2.e₁_x, Alg3C2.e₁_y,
      Alg3C2.e₁_z, Alg3C2.e₂_x, Alg3C2.e₂_y, Alg3C2.e₂_z, Alg3C2.e₃_x, Alg3C2.e₃_y, Alg3C2.e₃_z,
      Alg3C2.add_x, Alg3C2.add_y, Alg3C2.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ := by
      have hm : (k₁ + k₂) * g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * h2
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₂
    have hk3 : k₃ = -2 * k₁ := by
      have hm : (2 * k₁ + k₃) * g₁₃ = 0 := by linear_combination h3
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₃
    by_cases hk1 : k₁ = 0
    · subst hk1; have hk20 : k₂ = 0 := by simpa using hk2
      have hk30 : k₃ = 0 := by simpa using hk3
      subst hk20; subst hk30
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨g₁₁, g₁₂, g₁₃, hg₁₂, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩))))))))
    · have hg11 : g₁₁ = g₁₂ := by
        have hm : k₁ * (g₁₁ - g₁₂) = 0 := by rw [hk2] at h1; linear_combination (1 / 3 : ℂ) * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hk1)
      subst hk2; subst hk3; rw [hg11] at hB'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k₁, g₁₂, g₁₃, hk1, hg₁₂, hg₁₃, ⟨by rw [← hB']; exact qe⟩⟩)))))))))
  · -- Case (J7)
    let qe := liftQuadraticEquiv3 e B
    set B' := LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B
    have hq := (isQuadraticJNPA_iff _ B').mp (h.of_equiv qe)
    have hinv := (isJNPAInvariantBilinForm_iff _ B').mp hq.2.2.2
    set g₁₁ := B' Alg3C3.e₁ Alg3C3.e₁; set g₁₂ := B' Alg3C3.e₁ Alg3C3.e₂
    set g₁₃ := B' Alg3C3.e₁ Alg3C3.e₃
    have hB' : B' = bilin3DC3 g₁₁ g₁₂ g₁₃ := eq_bilin3DC3_of_symm_assoc hq.2.1 hinv.1
    rcases (bilin3DC3_nondegenerate_iff ..).mp (hB' ▸ hq.2.2.1) with ⟨hg₁₂, hg₁₃, hne⟩
    have h1 := hinv.2 Alg3C3.e₁ Alg3C3.e₁ Alg3C3.e₁
    have h2 := hinv.2 Alg3C3.e₁ Alg3C3.e₁ Alg3C3.e₂
    have h3 := hinv.2 Alg3C3.e₁ Alg3C3.e₁ Alg3C3.e₃
    rw [hB'] at h1 h2 h3; simp only [circ3DJ7_apply, bilin3DC3_apply, Alg3C3.e₁_x, Alg3C3.e₁_y,
      Alg3C3.e₁_z, Alg3C3.e₂_x, Alg3C3.e₂_y, Alg3C3.e₂_z, Alg3C3.e₃_x, Alg3C3.e₃_y, Alg3C3.e₃_z,
      Alg3C3.add_x, Alg3C3.add_y, Alg3C3.add_z] at h1 h2 h3
    have hk2 : k₂ = -k₁ := by
      have hm : (k₁ + k₂) * g₁₂ = 0 := by linear_combination (1 / 3 : ℂ) * h2
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₂
    have hk3 : k₃ = -k₁ := by
      have hm : (k₁ + k₃) * g₁₃ = 0 := by linear_combination (1 / 3 : ℂ) * h3
      linear_combination (mul_eq_zero.mp hm).resolve_right hg₁₃
    have hk1 : k₁ = 0 := by
      have hm : k₁ * (g₁₁ - (g₁₂ + g₁₃)) = 0 := by
        rw [hk2, hk3] at h1; linear_combination (1 / 3 : ℂ) * h1
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)
    subst hk1; have hk20 : k₂ = 0 := by simpa using hk2
    have hk30 : k₃ = 0 := by simpa using hk3
    subst hk20; subst hk30
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨g₁₁, g₁₂, g₁₃, hg₁₂, hg₁₃, hne, ⟨by rw [← hB']; exact qe⟩⟩)))))))))
  · -- Case (C4) diagonal: impossible
    exact False.elim (not_isQuadraticJNPA_alg3C4 _ _ (h.of_equiv (liftQuadraticEquiv3 e B)))
  · -- Case (C4) Jordan: impossible
    exact False.elim (not_isQuadraticJNPA_alg3C4 _ _ (h.of_equiv (liftQuadraticEquiv3 e B)))

end Papers.arxiv_2602_12516
