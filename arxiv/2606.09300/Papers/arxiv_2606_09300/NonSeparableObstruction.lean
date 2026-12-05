module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09300.TensorDuals
public import Papers.arxiv_2606_09300.ChirpTransport
public import PaperLib.Analysis.Gabor.PainlessDual
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Explicit Non-Separable Chirped Dual Gabor Windows and Four-Point Obstruction

Formalization of Section 5 (`thm:main_constructive`, `prop:nonseparable`, and
`thm:four_point_obstruction`) of De Leonardis, Mazzoccoli, and Vellucci, "Chirp-Induced
Non-Separable Gabor Windows on $\mathbb{R}^d$" (`arXiv:2606.09300`), together with an explicit
`C_c^\infty` non-vacuity witness via `Real.smoothTransition` and
`Gabor.isDualGaborWindow_partitionOfUnity_symm`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Matrix Asymptotics

namespace Papers.arxiv_2606_09300

/-! ### Constructive compactly supported smooth dual pairs (`thm:main_constructive`) -/

section MainConstructive

/-- **Main constructive theorem (`thm:main_constructive`)**: if `(g j, γ j)` are
one-dimensional `C_c^\infty(ℝ)` dual Gabor windows for `(a j, b j)` with `a j, b j > 0`, and
`C : Matrix (Fin d) (Fin d) ℝ` is symmetric, then `U_C (⊗_j g_j)` and `U_C (⊗_j γ_j)` belong
to `C_c^\infty(ℝᵈ)` and generate dual Gabor frames on `shearedLattice a b C`. -/
theorem main_constructive_dual_gabor {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 < a j) (hb : ∀ j : Fin d, 0 < b j)
    {g γ : Fin d → ℝ → ℂ}
    (hdual : ∀ j : Fin d, Gabor.IsDualGaborWindow (g j) (γ j) (a j) (b j))
    (hcg : ∀ j : Fin d, HasCompactSupport (g j))
    (hcγ : ∀ j : Fin d, HasCompactSupport (γ j))
    (hsg : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (g j))
    (hsγ : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (γ j))
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm) :
    (∃ (hgC : MemLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (hγC : MemLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsDualGaborLp
        (hgC.toLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x))
        (hγC.toLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x))
        (shearedLattice a b C)) ∧
    (HasCompactSupport (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x)) ∧
    (HasCompactSupport (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x)) := by
  obtain ⟨⟨hg₀, hγ₀, hdual₀⟩, hcsg₀, hcsγ₀, hsg₀, hsγ₀⟩ :=
    tensor_dual_gabor_smooth_compactSupport ha hb hdual hcg hcγ hsg hsγ
  refine ⟨⟨memLp_quadraticChirpFun_mul hg₀, memLp_quadraticChirpFun_mul hγ₀, ?_⟩,
    ⟨hasCompactSupport_quadraticChirpFun_mul C hcsg₀,
      contDiff_quadraticChirpFun_mul C hsg₀⟩,
    ⟨hasCompactSupport_quadraticChirpFun_mul C hcsγ₀,
      contDiff_quadraticChirpFun_mul C hsγ₀⟩⟩
  rw [← chirpLp_toLp_eq C hg₀, ← chirpLp_toLp_eq C hγ₀, shearedLattice_eq_image_shearMap]
  exact (isDualGaborLp_chirpTransport_iff hC).mpr hdual₀

end MainConstructive

/-! ### Two-variable coordinate sections and four-point multiplicative obstruction -/

section TwoVarAndFourPoint

variable {d : ℕ}

/-- Point `x_ξ(u, v) ∈ ℝᵈ` with `j`-th coordinate `u`, `k`-th coordinate `v`, and remaining
coordinates equal to `ξ`. -/
def twoVarPoint (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update (Function.update ξ j u) k v)

theorem twoVarPoint_def (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarPoint j k ξ u v =
      WithLp.toLp 2 (Function.update (Function.update ξ j u) k v) := by
  rfl

@[simp] theorem twoVarPoint_apply (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) (m : Fin d) :
    twoVarPoint j k ξ u v m = Function.update (Function.update ξ j u) k v m := by
  rfl

theorem twoVarPoint_apply_left {j k : Fin d} (hjk : j ≠ k) (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarPoint j k ξ u v j = u := by
  simp [twoVarPoint_apply, Function.update_of_ne hjk]

theorem twoVarPoint_apply_right (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarPoint j k ξ u v k = v := by
  simp [twoVarPoint_apply]

theorem twoVarPoint_apply_ne {j k m : Fin d} (hmj : m ≠ j) (hmk : m ≠ k)
    (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarPoint j k ξ u v m = ξ m := by
  simp [twoVarPoint_apply, Function.update_of_ne hmk, Function.update_of_ne hmj]

/-- Two-variable restriction `F_ξ(u, v) = (U_C (⊗_m g_m))(x_ξ(u, v))`. -/
def twoVarSection (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) : ℂ :=
  Metaplectic.quadraticChirpFun C (twoVarPoint j k ξ u v) *
    tensorProductFun g (twoVarPoint j k ξ u v)

theorem twoVarSection_def (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarSection C g j k ξ u v =
      Metaplectic.quadraticChirpFun C (twoVarPoint j k ξ u v) *
        tensorProductFun g (twoVarPoint j k ξ u v) := by
  rfl

theorem twoVarSection_apply (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (u v : ℝ) :
    twoVarSection C g j k ξ u v =
      Metaplectic.quadraticChirpFun C (twoVarPoint j k ξ u v) *
        tensorProductFun g (twoVarPoint j k ξ u v) := by
  rfl

/-- Four-point multiplicative quotient `(F(u₁, v₁) * F(u₂, v₂)) / (F(u₁, v₂) * F(u₂, v₁))`. -/
def fourPointQuotient (F : ℝ → ℝ → ℂ) (u₁ u₂ v₁ v₂ : ℝ) : ℂ :=
  (F u₁ v₁ * F u₂ v₂) / (F u₁ v₂ * F u₂ v₁)

theorem fourPointQuotient_def (F : ℝ → ℝ → ℂ) (u₁ u₂ v₁ v₂ : ℝ) :
    fourPointQuotient F u₁ u₂ v₁ v₂ =
      (F u₁ v₁ * F u₂ v₂) / (F u₁ v₂ * F u₂ v₁) := by
  rfl

@[simp] theorem fourPointQuotient_apply (F : ℝ → ℝ → ℂ) (u₁ u₂ v₁ v₂ : ℝ) :
    fourPointQuotient F u₁ u₂ v₁ v₂ =
      (F u₁ v₁ * F u₂ v₂) / (F u₁ v₂ * F u₂ v₁) := by
  rfl

/-- The four-point quotient vanishes identically (`= 1`) for any separable function `a(u) b(v)`
that is nonzero at the denominator grid points. -/
theorem fourPointQuotient_eq_one_of_separable {F : ℝ → ℝ → ℂ} {u₁ u₂ v₁ v₂ : ℝ}
    (hsep : ∃ a b : ℝ → ℂ, ∀ u v, F u v = a u * b v)
    (h12 : F u₁ v₂ ≠ 0) (h21 : F u₂ v₁ ≠ 0) :
    fourPointQuotient F u₁ u₂ v₁ v₂ = 1 := by
  obtain ⟨a, b, hF⟩ := hsep
  rw [fourPointQuotient_apply, div_eq_one_iff_eq (mul_ne_zero h12 h21),
    hF u₁ v₁, hF u₂ v₂, hF u₁ v₂, hF u₂ v₁]
  ring

private lemma tensorProductFun_twoVarPoint {j k : Fin d} (hjk : j ≠ k)
    (g : Fin d → ℝ → ℂ) (ξ : Fin d → ℝ) (u v : ℝ) :
    tensorProductFun g (twoVarPoint j k ξ u v) =
      (∏ m ∈ (Finset.univ.erase k).erase j, g m (ξ m)) * g j u * g k v := by
  rw [tensorProductFun_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    twoVarPoint_apply_right]
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hjmem, twoVarPoint_apply_left hjk]
  have hrest :
      ∏ m ∈ (Finset.univ.erase k).erase j, g m (twoVarPoint j k ξ u v m) =
        ∏ m ∈ (Finset.univ.erase k).erase j, g m (ξ m) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    obtain ⟨hmj, hmk⟩ := Finset.mem_erase.mp hm
    rw [Finset.mem_erase] at hmk
    rw [twoVarPoint_apply_ne hmj hmk.1]
  rw [hrest]
  ring

/-- A separable function on `ℝᵈ` restricts on any two distinct coordinate directions to a
multiplicatively separable two-variable function with four-point quotient `1`. -/
theorem fourPointQuotient_twoVar_eq_one_of_isSeparable {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : IsSeparable G) {j k : Fin d} (hjk : j ≠ k) (ξ : Fin d → ℝ) {u₁ u₂ v₁ v₂ : ℝ}
    (h12 : G (twoVarPoint j k ξ u₁ v₂) ≠ 0) (h21 : G (twoVarPoint j k ξ u₂ v₁) ≠ 0) :
    fourPointQuotient (fun u v ↦ G (twoVarPoint j k ξ u v)) u₁ u₂ v₁ v₂ = 1 := by
  obtain ⟨f, hf⟩ := isSeparable_iff.mp hG
  refine fourPointQuotient_eq_one_of_separable ?_ h12 h21
  refine ⟨fun u ↦ (∏ m ∈ (Finset.univ.erase k).erase j, f m (ξ m)) * f j u, fun v ↦ f k v, ?_⟩
  intro u v
  rw [hf (twoVarPoint j k ξ u v), ← tensorProductFun_apply]
  exact tensorProductFun_twoVarPoint hjk f ξ u v

/-- Nonvanishing of `twoVarSection` on `I j × I k` when `g m` does not vanish on `I m`. -/
theorem twoVarSection_ne_zero {C : Matrix (Fin d) (Fin d) ℝ} {g : Fin d → ℝ → ℂ}
    {j k : Fin d} (hjk : j ≠ k) {I : Fin d → Set ℝ}
    (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {u v : ℝ} (hu : u ∈ I j) (hv : v ∈ I k) :
    twoVarSection C g j k ξ u v ≠ 0 := by
  rw [twoVarSection_apply, tensorProductFun_twoVarPoint hjk]
  refine mul_ne_zero (Metaplectic.quadraticChirpFun_ne_zero C _)
    (mul_ne_zero (mul_ne_zero ?_ (hI j u hu)) (hI k v hv))
  refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
  obtain ⟨hmj, hmk⟩ := Finset.mem_erase.mp hm
  rw [Finset.mem_erase] at hmk
  exact hI m (ξ m) (hξ m hmj hmk.1)

private lemma quadForm_twoVarPoint_alt_sum {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) {j k : Fin d} (hjk : j ≠ k) (ξ : Fin d → ℝ)
    (u₁ u₂ v₁ v₂ : ℝ) :
    (∑ m : Fin d, ∑ n : Fin d,
        twoVarPoint j k ξ u₁ v₁ m * C m n * twoVarPoint j k ξ u₁ v₁ n) +
      (∑ m : Fin d, ∑ n : Fin d,
        twoVarPoint j k ξ u₂ v₂ m * C m n * twoVarPoint j k ξ u₂ v₂ n) -
      (∑ m : Fin d, ∑ n : Fin d,
        twoVarPoint j k ξ u₁ v₂ m * C m n * twoVarPoint j k ξ u₁ v₂ n) -
      (∑ m : Fin d, ∑ n : Fin d,
        twoVarPoint j k ξ u₂ v₁ m * C m n * twoVarPoint j k ξ u₂ v₁ n) =
      2 * (C j k * (u₁ - u₂) * (v₁ - v₂)) := by
  let x₁₁ := twoVarPoint j k ξ u₁ v₁
  let x₂₂ := twoVarPoint j k ξ u₂ v₂
  let x₁₂ := twoVarPoint j k ξ u₁ v₂
  let x₂₁ := twoVarPoint j k ξ u₂ v₁
  let term : Fin d × Fin d → ℝ := fun p ↦
    C p.1 p.2 * (x₁₁ p.1 * x₁₁ p.2 + x₂₂ p.1 * x₂₂ p.2 -
      x₁₂ p.1 * x₁₂ p.2 - x₂₁ p.1 * x₂₁ p.2)
  have hsum :
      (∑ m : Fin d, ∑ n : Fin d, x₁₁ m * C m n * x₁₁ n) +
        (∑ m : Fin d, ∑ n : Fin d, x₂₂ m * C m n * x₂₂ n) -
        (∑ m : Fin d, ∑ n : Fin d, x₁₂ m * C m n * x₁₂ n) -
        (∑ m : Fin d, ∑ n : Fin d, x₂₁ m * C m n * x₂₁ n) =
        ∑ p : Fin d × Fin d, term p := by
    rw [Fintype.sum_prod_type]
    simp only [term, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hzero : ∀ p : Fin d × Fin d, p ≠ (j, k) → p ≠ (k, j) → term p = 0 := by
    rintro ⟨m, n⟩ hne1 hne2
    dsimp only [term]
    by_cases hmj : m = j
    · by_cases hnj : n = j
      · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hmj, hnj, twoVarPoint_apply_left hjk]
        ring
      · by_cases hnk : n = k
        · exact absurd (Prod.ext hmj hnk) hne1
        · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hmj, twoVarPoint_apply_left hjk,
            twoVarPoint_apply_ne hnj hnk]
          ring
    · by_cases hmk : m = k
      · by_cases hnj : n = j
        · exact absurd (Prod.ext hmk hnj) hne2
        · by_cases hnk : n = k
          · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hmk, hnk, twoVarPoint_apply_right]
            ring
          · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hmk, twoVarPoint_apply_right,
              twoVarPoint_apply_ne hnj hnk]
            ring
      · by_cases hnj : n = j
        · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hnj, twoVarPoint_apply_ne hmj hmk,
            twoVarPoint_apply_left hjk]
          ring
        · by_cases hnk : n = k
          · simp only [x₁₁, x₂₂, x₁₂, x₂₁, hnk, twoVarPoint_apply_ne hmj hmk,
              twoVarPoint_apply_right]
            ring
          · simp only [x₁₁, x₂₂, x₁₂, x₂₁, twoVarPoint_apply_ne hmj hmk,
              twoVarPoint_apply_ne hnj hnk]
            ring
  have hjk_pair : (k, j) ∈ (Finset.univ : Finset (Fin d × Fin d)).erase (j, k) :=
    Finset.mem_erase.mpr ⟨by simp [hjk.symm], Finset.mem_univ _⟩
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (j, k)),
    ← Finset.add_sum_erase _ _ hjk_pair]
  have hrest :
      ∑ p ∈ ((Finset.univ : Finset (Fin d × Fin d)).erase (j, k)).erase (k, j), term p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    exact hzero p (Finset.mem_erase.mp hp1).1 hp2
  rw [hrest, add_zero]
  have hCkj : C k j = C j k := by
    have h := congrFun (congrFun hC.eq j) k
    simpa [Matrix.transpose_apply] using h
  dsimp only [term, x₁₁, x₂₂, x₁₂, x₂₁]
  simp only [twoVarPoint_apply_left hjk, twoVarPoint_apply_right, hCkj]
  ring

/-- **Exact four-point quotient formula (`thm:four_point_obstruction`, part 1)**:
for `j ≠ k` and symmetric `C`, the four-point quotient of `twoVarSection C g j k ξ` equals
`exp (2π i c_{jk} (u₁ - u₂)(v₁ - v₂))` on `I j × I k`. -/
theorem fourPointQuotient_twoVarSection_eq {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Fin d → ℝ → ℂ} {j k : Fin d} (hjk : j ≠ k) (hC : C.IsSymm)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ I j) (hu₂ : u₂ ∈ I j)
    (hv₁ : v₁ ∈ I k) (hv₂ : v₂ ∈ I k) :
    fourPointQuotient (twoVarSection C g j k ξ) u₁ u₂ v₁ v₂ =
      Complex.exp (2 * Real.pi * Complex.I *
        ((C j k * (u₁ - u₂) * (v₁ - v₂) : ℝ) : ℂ)) := by
  let G₀ := ∏ m ∈ (Finset.univ.erase k).erase j, g m (ξ m)
  have hG₀ : G₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
    obtain ⟨hmj, hmk⟩ := Finset.mem_erase.mp hm
    exact hI m (ξ m) (hξ m hmj (Finset.mem_erase.mp hmk).1)
  let P : ℂ := G₀ * G₀ * g j u₁ * g j u₂ * g k v₁ * g k v₂
  have hP : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₀ hG₀)
      (hI j u₁ hu₁)) (hI j u₂ hu₂)) (hI k v₁ hv₁)) (hI k v₂ hv₂)
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ m : Fin d, ∑ n : Fin d, x m * C m n * x n
  let q₁₁ := q (twoVarPoint j k ξ u₁ v₁)
  let q₂₂ := q (twoVarPoint j k ξ u₂ v₂)
  let q₁₂ := q (twoVarPoint j k ξ u₁ v₂)
  let q₂₁ := q (twoVarPoint j k ξ u₂ v₁)
  have hnum :
      twoVarSection C g j k ξ u₁ v₁ * twoVarSection C g j k ξ u₂ v₂ =
        Complex.exp (Real.pi * Complex.I * ((q₁₁ + q₂₂ : ℝ) : ℂ)) * P := by
    simp only [twoVarSection_apply, Metaplectic.quadraticChirpFun_apply,
      tensorProductFun_twoVarPoint hjk]
    change Complex.exp (Real.pi * Complex.I * (q₁₁ : ℂ)) * (G₀ * g j u₁ * g k v₁) *
        (Complex.exp (Real.pi * Complex.I * (q₂₂ : ℂ)) * (G₀ * g j u₂ * g k v₂)) =
      Complex.exp (Real.pi * Complex.I * ((q₁₁ + q₂₂ : ℝ) : ℂ)) * P
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    dsimp only [P]
    ring
  have hden :
      twoVarSection C g j k ξ u₁ v₂ * twoVarSection C g j k ξ u₂ v₁ =
        Complex.exp (Real.pi * Complex.I * ((q₁₂ + q₂₁ : ℝ) : ℂ)) * P := by
    simp only [twoVarSection_apply, Metaplectic.quadraticChirpFun_apply,
      tensorProductFun_twoVarPoint hjk]
    change Complex.exp (Real.pi * Complex.I * (q₁₂ : ℂ)) * (G₀ * g j u₁ * g k v₂) *
        (Complex.exp (Real.pi * Complex.I * (q₂₁ : ℂ)) * (G₀ * g j u₂ * g k v₁)) =
      Complex.exp (Real.pi * Complex.I * ((q₁₂ + q₂₁ : ℝ) : ℂ)) * P
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    dsimp only [P]
    ring
  rw [fourPointQuotient_apply, hnum, hden, mul_div_mul_right _ _ hP, ← Complex.exp_sub,
    ← mul_sub, ← Complex.ofReal_sub]
  congr 1
  have halt := quadForm_twoVarPoint_alt_sum hC hjk ξ u₁ u₂ v₁ v₂
  change q₁₁ + q₂₂ - q₁₂ - q₂₁ = _ at halt
  have hsub : q₁₁ + q₂₂ - (q₁₂ + q₂₁) =
      2 * (C j k * (u₁ - u₂) * (v₁ - v₂)) := by linarith
  rw [hsub]
  push_cast
  ring

/-- **Diagonal-`C` separability remark (`main.tex:917-953`)**: if `C` is diagonal, then
`U_C (⊗_j g_j)` remains separable. -/
theorem isSeparable_quadraticChirpFun_tensorProduct_of_isDiag {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsDiag) (g : Fin d → ℝ → ℂ) :
    IsSeparable (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) := by
  refine isSeparable_iff.mpr ⟨fun j t ↦
    Complex.exp (Real.pi * Complex.I * ((C j j * t ^ 2 : ℝ) : ℂ)) * g j t, fun x ↦ ?_⟩
  rw [Metaplectic.quadraticChirpFun_apply, tensorProductFun_apply]
  have hdiag :
      (∑ i : Fin d, ∑ j : Fin d, x i * C i j * x j) = ∑ i : Fin d, C i i * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (∑ j : Fin d, x i * C i j * x j) = x i * C i i * x i :=
      Finset.sum_eq_single i (fun j _ hij ↦ by rw [hC hij.symm, mul_zero, zero_mul])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [hinner]
    ring
  rw [hdiag, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib]

/-- **Non-separability proposition (`prop:nonseparable`)**: if `C` is symmetric with a nonzero
off-diagonal entry and each `g m` is nonzero on a nonempty open set `I m ⊆ ℝ`, then
`U_C (⊗_m g_m)` is not separable. -/
theorem not_isSeparable_quadraticChirpFun_tensorProduct {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (hoff : ∃ j k : Fin d, j ≠ k ∧ C j k ≠ 0)
    (g : Fin d → ℝ → ℂ) {I : Fin d → Set ℝ}
    (hI : ∀ m, IsOpen (I m) ∧ (I m).Nonempty)
    (hg : ∀ m, ∀ t ∈ I m, g m t ≠ 0) :
    ¬ IsSeparable (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) := by
  intro hsep
  obtain ⟨j, k, hjk, hCjk⟩ := hoff
  let ξ : Fin d → ℝ := fun m ↦ (hI m).2.some
  have hξ : ∀ m, ξ m ∈ I m := fun m ↦ (hI m).2.some_mem
  obtain ⟨u₁, hu₁⟩ := (hI j).2
  obtain ⟨v₁, hv₁⟩ := (hI k).2
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp (hI j).1 u₁ hu₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp (hI k).1 v₁ hv₁
  let δ : ℝ := min (ε₁ / 2) (min (ε₂ / 2) (min (1 / 2) (1 / (2 * (|C j k| + 1)))))
  have hδ_pos : 0 < δ := by positivity
  have hu₂ : u₁ + δ ∈ I j := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁))
  have hv₂ : v₁ + δ ∈ I k := hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₂))
  have hne12 : twoVarSection C g j k ξ u₁ (v₁ + δ) ≠ 0 :=
    twoVarSection_ne_zero hjk hg (fun m _ _ ↦ hξ m) hu₁ hv₂
  have hne21 : twoVarSection C g j k ξ (u₁ + δ) v₁ ≠ 0 :=
    twoVarSection_ne_zero hjk hg (fun m _ _ ↦ hξ m) hu₂ hv₁
  have hq_one :
      fourPointQuotient (twoVarSection C g j k ξ) u₁ (u₁ + δ) v₁ (v₁ + δ) = 1 :=
    fourPointQuotient_twoVar_eq_one_of_isSeparable hsep hjk ξ hne12 hne21
  have hq_exp := fourPointQuotient_twoVarSection_eq hjk hC hg (fun m _ _ ↦ hξ m)
    hu₁ hu₂ hv₁ hv₂
  rw [hq_one] at hq_exp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hq_exp.symm
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hr_eq : C j k * (u₁ - (u₁ + δ)) * (v₁ - (v₁ + δ)) = (n : ℝ) := by
    have hc : ((C j k * (u₁ - (u₁ + δ)) * (v₁ - (v₁ + δ)) : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      exact hn.trans (mul_comm (n : ℂ) _)
    exact Complex.ofReal_inj.mp hc
  have hr_simp : C j k * δ ^ 2 = (n : ℝ) := by
    rw [← hr_eq]
    ring
  have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_bound : δ ≤ 1 / (2 * (|C j k| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn_pos : 0 < |(n : ℝ)| := by
    rw [← hr_simp, abs_mul, abs_of_pos (sq_pos_of_pos hδ_pos)]
    exact mul_pos (abs_pos.mpr hCjk) (sq_pos_of_pos hδ_pos)
  have hn_lt : |(n : ℝ)| < 1 := by
    rw [← hr_simp, abs_mul, abs_of_pos (sq_pos_of_pos hδ_pos), sq]
    have h1 : |C j k| * (δ * δ) ≤ |C j k| * (1 / (2 * (|C j k| + 1)) * (1 / 2)) := by
      gcongr
    have h2 : |C j k| * (1 / (2 * (|C j k| + 1)) * (1 / 2)) < 1 := by
      have hden : 0 < |C j k| + 1 := by positivity
      calc |C j k| * (1 / (2 * (|C j k| + 1)) * (1 / 2))
          = |C j k| / (4 * (|C j k| + 1)) := by field_simp; ring
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [abs_nonneg (C j k)]
    exact h1.trans_lt h2
  have hn_int : 0 < |n| ∧ |n| < 1 := ⟨by exact_mod_cast hn_pos, by exact_mod_cast hn_lt⟩
  omega

end TwoVarAndFourPoint

/-! ### Normalized rectangular defect and asymptotic expansion (`thm:four_point_obstruction`) -/

section RectangularDefect

/-- Normalized rectangular four-point defect squared `\mathcal{R}_{jk}(g_C; J_j, J_k)^2`. -/
def rectDefectSq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (J_j J_k : Set ℝ) : ℝ :=
  (volume.real J_j ^ 2 * volume.real J_k ^ 2)⁻¹ *
    ∫ u₁ in J_j, ∫ u₂ in J_j, ∫ v₁ in J_k, ∫ v₂ in J_k,
      ‖fourPointQuotient (twoVarSection C g j k ξ) u₁ u₂ v₁ v₂ - 1‖ ^ 2

theorem rectDefectSq_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (J_j J_k : Set ℝ) :
    rectDefectSq C g j k ξ J_j J_k =
      (volume.real J_j ^ 2 * volume.real J_k ^ 2)⁻¹ *
        ∫ u₁ in J_j, ∫ u₂ in J_j, ∫ v₁ in J_k, ∫ v₂ in J_k,
          ‖fourPointQuotient (twoVarSection C g j k ξ) u₁ u₂ v₁ v₂ - 1‖ ^ 2 := by
  rfl

theorem rectDefectSq_apply {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (J_j J_k : Set ℝ) :
    rectDefectSq C g j k ξ J_j J_k =
      (volume.real J_j ^ 2 * volume.real J_k ^ 2)⁻¹ *
        ∫ u₁ in J_j, ∫ u₂ in J_j, ∫ v₁ in J_k, ∫ v₂ in J_k,
          ‖fourPointQuotient (twoVarSection C g j k ξ) u₁ u₂ v₁ v₂ - 1‖ ^ 2 := by
  rfl

theorem rectDefectSq_nonneg {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ → ℂ)
    (j k : Fin d) (ξ : Fin d → ℝ) (J_j J_k : Set ℝ) :
    0 ≤ rectDefectSq C g j k ξ J_j J_k := by
  rw [rectDefectSq_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  refine integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _

private lemma bdd_of_isBounded {J : Set ℝ} (hJ : Bornology.IsBounded J) :
    BddBelow J ∧ BddAbove J :=
  isBounded_iff_bddBelow_bddAbove.mp hJ

private lemma nonempty_of_volume_real_pos {J : Set ℝ} (hpos : 0 < volume.real J) :
    J.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.real_def, measure_empty,
    ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma subset_Icc_sInf_sSup {J : Set ℝ} (hJ_bdd : Bornology.IsBounded J) :
    J ⊆ Set.Icc (sInf J) (sSup J) := fun _ hx ↦
  ⟨csInf_le (bdd_of_isBounded hJ_bdd).1 hx, le_csSup (bdd_of_isBounded hJ_bdd).2 hx⟩

private lemma Ioo_sInf_sSup_subset {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    Set.Ioo (sInf J) (sSup J) ⊆ J := fun _ ⟨hinf, hsup⟩ ↦ by
  have hne := nonempty_of_volume_real_pos hJ_pos
  obtain ⟨z, hz, hzx⟩ := (csInf_lt_iff (bdd_of_isBounded hJ_bdd).1 hne).mp hinf
  obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff (bdd_of_isBounded hJ_bdd).2 hne).mp hsup
  exact hJ_conv.ordConnected.out hz hy ⟨hzx.le, hxy.le⟩

private lemma sInf_lt_sSup {J : Set ℝ}
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    sInf J < sSup J := by
  by_contra hle
  push Not at hle
  have hsub : J ⊆ {sInf J} := fun _ hx ↦ by
    have hmem := subset_Icc_sInf_sSup hJ_bdd hx
    exact Set.mem_singleton_iff.mpr (le_antisymm (hmem.2.trans hle) hmem.1)
  have h0 : volume J = 0 := measure_mono_null hsub Real.volume_singleton
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hJ_pos
  exact lt_irrefl 0 hJ_pos

private lemma ae_eq_Ioo_sInf_sSup {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    J =ᵐ[volume] Set.Ioo (sInf J) (sSup J) := by
  have hsub1 := Ioo_sInf_sSup_subset hJ_conv hJ_bdd hJ_pos
  have hsub2 := subset_Icc_sInf_sSup hJ_bdd
  refine ae_iff.mpr (measure_mono_null (t := ({sInf J, sSup J} : Set ℝ)) ?_
    (Set.Finite.measure_zero (Set.toFinite _) volume))
  intro x hx
  by_contra hnot
  apply hx
  exact ⟨fun hxJ ↦ ⟨lt_of_le_of_ne (hsub2 hxJ).1 (fun h ↦ hnot (Or.inl h.symm)),
    lt_of_le_of_ne (hsub2 hxJ).2 (fun h ↦ hnot (Or.inr h))⟩, fun hxIoo ↦ hsub1 hxIoo⟩

private lemma ae_eq_Icc_sInf_sSup {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    J =ᵐ[volume] Set.Icc (sInf J) (sSup J) :=
  (ae_eq_Ioo_sInf_sSup hJ_conv hJ_bdd hJ_pos).trans Ioo_ae_eq_Icc

private lemma volume_real_eq_sSup_sub_sInf {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    volume.real J = sSup J - sInf J := by
  have hle := (sInf_lt_sSup hJ_bdd hJ_pos).le
  rw [Measure.real_def, measure_congr (ae_eq_Icc_sInf_sSup hJ_conv hJ_bdd hJ_pos),
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma restrict_eq_Ioo {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    volume.restrict J = volume.restrict (Set.Ioo (sInf J) (sSup J)) :=
  Measure.restrict_congr_set (ae_eq_Ioo_sInf_sSup hJ_conv hJ_bdd hJ_pos)

private lemma restrict_eq_Icc {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_bdd : Bornology.IsBounded J) (hJ_pos : 0 < volume.real J) :
    volume.restrict J = volume.restrict (Set.Icc (sInf J) (sSup J)) :=
  Measure.restrict_congr_set (ae_eq_Icc_sInf_sSup hJ_conv hJ_bdd hJ_pos)

private lemma setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Icc a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma norm_exp_two_pi_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * θ) ^ 2 := by
  have harg : 2 * Real.pi * Complex.I * (θ : ℂ) = Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_pow]
  have hhalf : (2 * Real.pi * θ) / 2 = Real.pi * θ := by ring
  rw [hhalf]
  norm_num

/-- **Exact sine-squared integral representation (`thm:four_point_obstruction`, part 2)**:
on bounded intervals `J_j ⊆ I j`, `J_k ⊆ I k` of positive measure, `rectDefectSq` equals
`4 / (|J_j|² |J_k|²) * ∫_{J_j²} ∫_{J_k²} sin²(π C_{jk} (u₁ - u₂) (v₁ - v₂))`. -/
theorem rectDefectSq_eq_integral_sin_sq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ → ℂ) {j k : Fin d} (hjk : j ≠ k) (hC : C.IsSymm)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {J_j J_k : Set ℝ} (hJj_sub : J_j ⊆ I j) (hJk_sub : J_k ⊆ I k)
    (hJj_conv : Convex ℝ J_j) (hJj_bdd : Bornology.IsBounded J_j) (hJj_pos : 0 < volume.real J_j)
    (hJk_conv : Convex ℝ J_k) (hJk_bdd : Bornology.IsBounded J_k) (hJk_pos : 0 < volume.real J_k) :
    rectDefectSq C g j k ξ J_j J_k =
      4 / (volume.real J_j ^ 2 * volume.real J_k ^ 2) *
        ∫ u₁ in J_j, ∫ u₂ in J_j, ∫ v₁ in J_k, ∫ v₂ in J_k,
          Real.sin (Real.pi * (C j k * (u₁ - u₂) * (v₁ - v₂))) ^ 2 := by
  have hj_sub := Ioo_sInf_sSup_subset hJj_conv hJj_bdd hJj_pos
  have hk_sub := Ioo_sInf_sSup_subset hJk_conv hJk_bdd hJk_pos
  rw [rectDefectSq_def, restrict_eq_Ioo hJj_conv hJj_bdd hJj_pos]
  simp_rw [restrict_eq_Ioo hJk_conv hJk_bdd hJk_pos]
  have hcongr :
      (∫ u₁ in Set.Ioo (sInf J_j) (sSup J_j), ∫ u₂ in Set.Ioo (sInf J_j) (sSup J_j),
          ∫ v₁ in Set.Ioo (sInf J_k) (sSup J_k), ∫ v₂ in Set.Ioo (sInf J_k) (sSup J_k),
            ‖fourPointQuotient (twoVarSection C g j k ξ) u₁ u₂ v₁ v₂ - 1‖ ^ 2) =
        ∫ u₁ in Set.Ioo (sInf J_j) (sSup J_j), ∫ u₂ in Set.Ioo (sInf J_j) (sSup J_j),
          ∫ v₁ in Set.Ioo (sInf J_k) (sSup J_k), ∫ v₂ in Set.Ioo (sInf J_k) (sSup J_k),
            4 * Real.sin (Real.pi * (C j k * (u₁ - u₂) * (v₁ - v₂))) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun u₂ hu₂ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun v₁ hv₁ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun v₂ hv₂ ↦ ?_
    rw [fourPointQuotient_twoVarSection_eq hjk hC hI hξ
      (hJj_sub (hj_sub hu₁)) (hJj_sub (hj_sub hu₂))
      (hJk_sub (hk_sub hv₁)) (hJk_sub (hk_sub hv₂)),
      norm_exp_two_pi_mul_I_sub_one_sq]
  rw [hcongr]
  simp_rw [integral_const_mul]
  rw [div_eq_mul_inv]
  ring

private lemma continuous_uncurry_app {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (Function.uncurry f)) (x : α) :
    Continuous (f x) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_setIntegral_Icc {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {a b B : ℝ} {F : α → ℝ → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_bound : ∀ x, ∀ y ∈ Set.Icc a b, ‖F x y‖ ≤ B) :
    Continuous (fun x ↦ ∫ y in Set.Icc a b, F x y) := by
  refine continuous_of_dominated (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
  · intro x
    exact (continuous_uncurry_app hF_cont x).aestronglyMeasurable
  · intro x
    exact (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hF_bound x y hy
  · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · exact .of_forall fun y ↦ hF_cont.comp (continuous_id.prodMk continuous_const)

private lemma setIntegral_Icc_nonneg_and_le {a b M : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f) (hle : ∀ y ∈ Set.Icc a b, 0 ≤ f y ∧ f y ≤ M) :
    0 ≤ (∫ y in Set.Icc a b, f y) ∧ (∫ y in Set.Icc a b, f y) ≤ M * (b - a) := by
  refine ⟨setIntegral_nonneg measurableSet_Icc fun y hy ↦ (hle y hy).1, ?_⟩
  have hconst : ∫ _ in Set.Icc a b, M = M * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  rw [← hconst]
  exact setIntegral_mono_on hf.continuousOn.integrableOn_Icc
    continuousOn_const.integrableOn_Icc measurableSet_Icc fun y hy ↦ (hle y hy).2

private lemma setIntegral_Icc_pos {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf_cont : Continuous f) (hf_nonneg : ∀ y ∈ Set.Icc a b, 0 ≤ f y)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc a b) (hpos : 0 < f y₀) :
    0 < ∫ y in Set.Icc a b, f y := by
  rw [setIntegral_Icc_eq_intervalIntegral hab.le]
  exact intervalIntegral.integral_pos hab hf_cont.continuousOn
    (fun y hy ↦ hf_nonneg y (Set.Ioc_subset_Icc_self hy)) ⟨y₀, hy₀, hpos⟩

private def sinDefect4 (c : ℝ) (p : (ℝ × ℝ) × ℝ) (v₂ : ℝ) : ℝ :=
  Real.sin (Real.pi * (c * (p.1.1 - p.1.2) * (p.2 - v₂))) ^ 2

private def sinDefect3 (c a_k b_k : ℝ) (p : ℝ × ℝ) (v₁ : ℝ) : ℝ :=
  ∫ v₂ in Set.Icc a_k b_k, sinDefect4 c (p, v₁) v₂

private def sinDefect2 (c a_k b_k : ℝ) (u₁ u₂ : ℝ) : ℝ :=
  ∫ v₁ in Set.Icc a_k b_k, sinDefect3 c a_k b_k (u₁, u₂) v₁

private def sinDefect1 (c a_j b_j a_k b_k : ℝ) (u₁ : ℝ) : ℝ :=
  ∫ u₂ in Set.Icc a_j b_j, sinDefect2 c a_k b_k u₁ u₂

private lemma integral_sinDefect1_eq (c a_j b_j a_k b_k : ℝ) :
    (∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁) =
      ∫ u₁ in Set.Icc a_j b_j, ∫ u₂ in Set.Icc a_j b_j,
        ∫ v₁ in Set.Icc a_k b_k, ∫ v₂ in Set.Icc a_k b_k,
          Real.sin (Real.pi * (c * (u₁ - u₂) * (v₁ - v₂))) ^ 2 :=
  rfl

private lemma continuous_sinDefect4 (c : ℝ) :
    Continuous (Function.uncurry (sinDefect4 c)) := by
  have h : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      Real.sin (Real.pi * (c * (q.1.1.1 - q.1.1.2) * (q.1.2 - q.2))) ^ 2 := by
    fun_prop
  exact h

private lemma sinDefect4_bounds (c : ℝ) (p : (ℝ × ℝ) × ℝ) (v₂ : ℝ) :
    0 ≤ sinDefect4 c p v₂ ∧ sinDefect4 c p v₂ ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

private lemma continuous_sinDefect3 (c a_k b_k : ℝ) :
    Continuous (Function.uncurry (sinDefect3 c a_k b_k)) := by
  refine continuous_setIntegral_Icc (B := 1) (continuous_sinDefect4 c) fun p v₂ _ ↦ ?_
  rw [Real.norm_of_nonneg (sinDefect4_bounds c p v₂).1]
  exact (sinDefect4_bounds c p v₂).2

private lemma sinDefect3_bounds {a_k b_k : ℝ} (hak : a_k ≤ b_k) (c : ℝ) (p : ℝ × ℝ) (v₁ : ℝ) :
    0 ≤ sinDefect3 c a_k b_k p v₁ ∧ sinDefect3 c a_k b_k p v₁ ≤ b_k - a_k := by
  have h := setIntegral_Icc_nonneg_and_le hak (sinDefect4 c (p, v₁))
    (continuous_uncurry_app (continuous_sinDefect4 c) (p, v₁))
    (fun v₂ _ ↦ sinDefect4_bounds c (p, v₁) v₂)
  rw [one_mul] at h
  exact h

private lemma continuous_sinDefect2 (c a_k b_k : ℝ) (hak : a_k ≤ b_k) :
    Continuous (Function.uncurry (sinDefect2 c a_k b_k)) := by
  refine continuous_setIntegral_Icc (B := b_k - a_k) (continuous_sinDefect3 c a_k b_k)
    fun p v₁ _ ↦ ?_
  rw [Real.norm_of_nonneg (sinDefect3_bounds hak c p v₁).1]
  exact (sinDefect3_bounds hak c p v₁).2

private lemma sinDefect2_bounds {a_k b_k : ℝ} (hak : a_k ≤ b_k) (c u₁ u₂ : ℝ) :
    0 ≤ sinDefect2 c a_k b_k u₁ u₂ ∧ sinDefect2 c a_k b_k u₁ u₂ ≤ (b_k - a_k) ^ 2 := by
  have h := setIntegral_Icc_nonneg_and_le hak (sinDefect3 c a_k b_k (u₁, u₂))
    (continuous_uncurry_app (continuous_sinDefect3 c a_k b_k) (u₁, u₂))
    (fun v₁ _ ↦ sinDefect3_bounds hak c (u₁, u₂) v₁)
  rw [← sq] at h
  exact h

private lemma continuous_sinDefect1 (c a_j b_j a_k b_k : ℝ) (hak : a_k ≤ b_k) :
    Continuous (sinDefect1 c a_j b_j a_k b_k) := by
  refine continuous_setIntegral_Icc (B := (b_k - a_k) ^ 2) (continuous_sinDefect2 c a_k b_k hak)
    fun u₁ u₂ _ ↦ ?_
  rw [Real.norm_of_nonneg (sinDefect2_bounds hak c u₁ u₂).1]
  exact (sinDefect2_bounds hak c u₁ u₂).2

private lemma sinDefect1_bounds {a_j b_j a_k b_k : ℝ} (haj : a_j ≤ b_j) (hak : a_k ≤ b_k)
    (c u₁ : ℝ) :
    0 ≤ sinDefect1 c a_j b_j a_k b_k u₁ ∧
      sinDefect1 c a_j b_j a_k b_k u₁ ≤ (b_k - a_k) ^ 2 * (b_j - a_j) :=
  setIntegral_Icc_nonneg_and_le haj (sinDefect2 c a_k b_k u₁)
    (continuous_uncurry_app (continuous_sinDefect2 c a_k b_k hak) u₁)
    (fun u₂ _ ↦ sinDefect2_bounds hak c u₁ u₂)

/-- **Zero-defect equivalence (`thm:four_point_obstruction`, part 3)**:
`rectDefectSq C g j k ξ J_j J_k = 0 ↔ C j k = 0`. -/
theorem rectDefectSq_eq_zero_iff {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ → ℂ) {j k : Fin d} (hjk : j ≠ k) (hC : C.IsSymm)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {J_j J_k : Set ℝ} (hJj_sub : J_j ⊆ I j) (hJk_sub : J_k ⊆ I k)
    (hJj_conv : Convex ℝ J_j) (hJj_bdd : Bornology.IsBounded J_j) (hJj_pos : 0 < volume.real J_j)
    (hJk_conv : Convex ℝ J_k) (hJk_bdd : Bornology.IsBounded J_k) (hJk_pos : 0 < volume.real J_k) :
    rectDefectSq C g j k ξ J_j J_k = 0 ↔ C j k = 0 := by
  rw [rectDefectSq_eq_integral_sin_sq C g hjk hC hI hξ hJj_sub hJk_sub hJj_conv hJj_bdd hJj_pos
    hJk_conv hJk_bdd hJk_pos]
  constructor
  · intro h0
    by_contra hc
    have hcoeff_pos : 0 < 4 / (volume.real J_j ^ 2 * volume.real J_k ^ 2) := by positivity
    have hint0 :
        (∫ u₁ in J_j, ∫ u₂ in J_j, ∫ v₁ in J_k, ∫ v₂ in J_k,
          Real.sin (Real.pi * (C j k * (u₁ - u₂) * (v₁ - v₂))) ^ 2) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hcoeff_pos.ne'
    rw [restrict_eq_Icc hJj_conv hJj_bdd hJj_pos] at hint0
    simp_rw [restrict_eq_Icc hJk_conv hJk_bdd hJk_pos] at hint0
    rw [← integral_sinDefect1_eq (C j k) (sInf J_j) (sSup J_j) (sInf J_k) (sSup J_k)] at hint0
    let a_j := sInf J_j
    let b_j := sSup J_j
    let a_k := sInf J_k
    let b_k := sSup J_k
    have haj : a_j < b_j := sInf_lt_sSup hJj_bdd hJj_pos
    have hak : a_k < b_k := sInf_lt_sSup hJk_bdd hJk_pos
    let c := C j k
    let δ : ℝ := min (b_j - a_j) (min (b_k - a_k) (min (1 / 2) (1 / (2 * (|c| + 1)))))
    have hδ_pos : 0 < δ := by
      have hj0 : 0 < b_j - a_j := sub_pos.mpr haj
      have hk0 : 0 < b_k - a_k := sub_pos.mpr hak
      positivity
    have hδ_j : δ ≤ b_j - a_j := min_le_left _ _
    have hδ_k : δ ≤ b_k - a_k := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half : δ ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_c : δ ≤ 1 / (2 * (|c| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsin_pos : 0 < sinDefect4 c ((a_j, a_j + δ), a_k) (a_k + δ) := by
      dsimp only [sinDefect4]
      have hr : (a_j - (a_j + δ)) * (a_k - (a_k + δ)) = δ ^ 2 := by ring
      have harg : c * (a_j - (a_j + δ)) * (a_k - (a_k + δ)) = c * δ ^ 2 := by
        rw [mul_assoc, hr]
      rw [harg]
      refine sq_pos_iff.mpr fun hsin ↦ ?_
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
      have hcr : c * δ ^ 2 = (n : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        linarith
      have hn_pos : 0 < |(n : ℝ)| := by
        rw [← hcr, abs_mul, abs_of_pos (sq_pos_of_pos hδ_pos)]
        exact mul_pos (abs_pos.mpr hc) (sq_pos_of_pos hδ_pos)
      have hn_lt : |(n : ℝ)| < 1 := by
        rw [← hcr, abs_mul, abs_of_pos (sq_pos_of_pos hδ_pos), sq]
        have h1 : |c| * (δ * δ) ≤ |c| * (1 / (2 * (|c| + 1)) * (1 / 2)) := by gcongr
        have h2 : |c| * (1 / (2 * (|c| + 1)) * (1 / 2)) < 1 := by
          have hden : 0 < |c| + 1 := by positivity
          calc |c| * (1 / (2 * (|c| + 1)) * (1 / 2))
              = |c| / (4 * (|c| + 1)) := by field_simp; ring
            _ < 1 := by
                rw [div_lt_one (by positivity)]
                linarith [abs_nonneg c]
        exact h1.trans_lt h2
      have hn_int : 0 < |n| ∧ |n| < 1 := ⟨by exact_mod_cast hn_pos, by exact_mod_cast hn_lt⟩
      omega
    have hS₃_pos : 0 < sinDefect3 c a_k b_k (a_j, a_j + δ) a_k :=
      setIntegral_Icc_pos hak (sinDefect4 c ((a_j, a_j + δ), a_k))
        (continuous_uncurry_app (continuous_sinDefect4 c) ((a_j, a_j + δ), a_k))
        (fun v₂ _ ↦ (sinDefect4_bounds c ((a_j, a_j + δ), a_k) v₂).1)
        ⟨by linarith, by linarith⟩ hsin_pos
    have hS₂_pos : 0 < sinDefect2 c a_k b_k a_j (a_j + δ) :=
      setIntegral_Icc_pos hak (sinDefect3 c a_k b_k (a_j, a_j + δ))
        (continuous_uncurry_app (continuous_sinDefect3 c a_k b_k) (a_j, a_j + δ))
        (fun v₁ _ ↦ (sinDefect3_bounds hak.le c (a_j, a_j + δ) v₁).1)
        ⟨le_rfl, hak.le⟩ hS₃_pos
    have hS₁_pos : 0 < sinDefect1 c a_j b_j a_k b_k a_j :=
      setIntegral_Icc_pos haj (sinDefect2 c a_k b_k a_j)
        (continuous_uncurry_app (continuous_sinDefect2 c a_k b_k hak.le) a_j)
        (fun u₂ _ ↦ (sinDefect2_bounds hak.le c a_j u₂).1)
        ⟨by linarith, by linarith⟩ hS₂_pos
    have hS₀_pos : 0 < ∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁ :=
      setIntegral_Icc_pos haj (sinDefect1 c a_j b_j a_k b_k)
        (continuous_sinDefect1 c a_j b_j a_k b_k hak.le)
        (fun u₁ _ ↦ (sinDefect1_bounds haj.le hak.le c u₁).1) ⟨le_rfl, haj.le⟩ hS₁_pos
    exact hS₀_pos.ne' hint0
  · intro hc
    simp [hc]

theorem rectDefectSq_pos_iff {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ → ℂ) {j k : Fin d} (hjk : j ≠ k) (hC : C.IsSymm)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {J_j J_k : Set ℝ} (hJj_sub : J_j ⊆ I j) (hJk_sub : J_k ⊆ I k)
    (hJj_conv : Convex ℝ J_j) (hJj_bdd : Bornology.IsBounded J_j) (hJj_pos : 0 < volume.real J_j)
    (hJk_conv : Convex ℝ J_k) (hJk_bdd : Bornology.IsBounded J_k) (hJk_pos : 0 < volume.real J_k) :
    0 < rectDefectSq C g j k ξ J_j J_k ↔ C j k ≠ 0 := by
  have hne : rectDefectSq C g j k ξ J_j J_k ≠ 0 ↔ C j k ≠ 0 :=
    not_congr (rectDefectSq_eq_zero_iff C g hjk hC hI hξ hJj_sub hJk_sub hJj_conv hJj_bdd hJj_pos
      hJk_conv hJk_bdd hJk_pos)
  rw [← hne]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (rectDefectSq_nonneg C g j k ξ J_j J_k) h.symm⟩

private lemma setIntegral_Icc_const_sub_sq {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ t in Set.Icc a b, (u - t) ^ 2 = ((u - a) ^ 3 - (u - b) ^ 3) / 3 := by
  rw [setIntegral_Icc_eq_intervalIntegral hab]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ -(u - s) ^ 3 / 3) ((u - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ (u - s) ^ 3) (3 * (u - t) ^ 2 * (-1)) t := by
      simpa using ((hasDerivAt_id t).const_sub u).fun_pow 3
    convert h1.fun_neg.div_const 3 using 1
    ring
  have hint : IntervalIntegrable (fun t ↦ (u - t) ^ 2) volume a b :=
    (by fun_prop : Continuous fun t ↦ (u - t) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma setIntegral_Icc_sub_cube_diff {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, ((t - a) ^ 3 - (t - b) ^ 3) / 3 = (b - a) ^ 4 / 6 := by
  rw [setIntegral_Icc_eq_intervalIntegral hab]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ ((s - a) ^ 4 - (s - b) ^ 4) / 12)
        (((t - a) ^ 3 - (t - b) ^ 3) / 3) t := fun t _ ↦ by
    have ha : HasDerivAt (fun s ↦ (s - a) ^ 4) (4 * (t - a) ^ 3 * 1) t := by
      simpa using ((hasDerivAt_id t).sub_const a).fun_pow 4
    have hb : HasDerivAt (fun s ↦ (s - b) ^ 4) (4 * (t - b) ^ 3 * 1) t := by
      simpa using ((hasDerivAt_id t).sub_const b).fun_pow 4
    convert (ha.fun_sub hb).div_const 12 using 1
    ring
  have hint : IntervalIntegrable (fun t ↦ ((t - a) ^ 3 - (t - b) ^ 3) / 3) volume a b :=
    (by fun_prop : Continuous fun t ↦ ((t - a) ^ 3 - (t - b) ^ 3) / 3).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma sin_sq_sub_le (z : ℝ) :
    0 ≤ z ^ 2 - Real.sin z ^ 2 ∧ z ^ 2 - Real.sin z ^ 2 ≤ z ^ 4 / 3 := by
  refine ⟨sub_nonneg.mpr Real.sin_sq_le_sq, ?_⟩
  have hsub : |z - Real.sin z| ≤ |z| ^ 3 / 6 := Real.abs_sub_sin_le z
  have hadd : |z + Real.sin z| ≤ 2 * |z| := by
    have h1 : |z + Real.sin z| ≤ |z| + |Real.sin z| := abs_add_le z (Real.sin z)
    linarith [Real.abs_sin_le_abs (x := z)]
  have hprod : |z ^ 2 - Real.sin z ^ 2| ≤ |z| ^ 4 / 3 := by
    calc |z ^ 2 - Real.sin z ^ 2|
        = |z - Real.sin z| * |z + Real.sin z| := by
            rw [← abs_mul]; congr 1; ring
      _ ≤ (|z| ^ 3 / 6) * (2 * |z|) :=
            mul_le_mul hsub hadd (abs_nonneg _) (by positivity)
      _ = |z| ^ 4 / 3 := by ring
  calc z ^ 2 - Real.sin z ^ 2
      ≤ |z ^ 2 - Real.sin z ^ 2| := le_abs_self _
    _ ≤ |z| ^ 4 / 3 := hprod
    _ = z ^ 4 / 3 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

private lemma setIntegral_Icc_sub_bounds {a b K : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y ∈ Set.Icc a b, 0 ≤ f y - g y ∧ f y - g y ≤ K) :
    0 ≤ (∫ y in Set.Icc a b, f y) - (∫ y in Set.Icc a b, g y) ∧
      (∫ y in Set.Icc a b, f y) - (∫ y in Set.Icc a b, g y) ≤ K * (b - a) := by
  rw [← integral_sub hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc]
  exact setIntegral_Icc_nonneg_and_le hab (fun y ↦ f y - g y) (hf.sub hg) hfg

/-- **Explicit global quadratic-error bound (`thm:four_point_obstruction`, part 4a)**:
`|rectDefectSq C g j k ξ J_j J_k - (π² / 9) c_{jk}² L_j² L_k²| ≤ (4 π⁴ / 3) c_{jk}⁴ L_j⁴ L_k⁴`. -/
theorem abs_rectDefectSq_sub_le {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ → ℂ) {j k : Fin d} (hjk : j ≠ k) (hC : C.IsSymm)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {J_j J_k : Set ℝ} (hJj_sub : J_j ⊆ I j) (hJk_sub : J_k ⊆ I k)
    (hJj_conv : Convex ℝ J_j) (hJj_bdd : Bornology.IsBounded J_j) (hJj_pos : 0 < volume.real J_j)
    (hJk_conv : Convex ℝ J_k) (hJk_bdd : Bornology.IsBounded J_k) (hJk_pos : 0 < volume.real J_k) :
    |rectDefectSq C g j k ξ J_j J_k -
        (Real.pi ^ 2 / 9) * (C j k) ^ 2 * volume.real J_j ^ 2 * volume.real J_k ^ 2| ≤
      (4 * Real.pi ^ 4 / 3) * (C j k) ^ 4 * volume.real J_j ^ 4 * volume.real J_k ^ 4 := by
  rw [rectDefectSq_eq_integral_sin_sq C g hjk hC hI hξ hJj_sub hJk_sub hJj_conv hJj_bdd hJj_pos
    hJk_conv hJk_bdd hJk_pos, restrict_eq_Icc hJj_conv hJj_bdd hJj_pos]
  simp_rw [restrict_eq_Icc hJk_conv hJk_bdd hJk_pos]
  rw [← integral_sinDefect1_eq (C j k) (sInf J_j) (sSup J_j) (sInf J_k) (sSup J_k)]
  let a_j := sInf J_j
  let b_j := sSup J_j
  let a_k := sInf J_k
  let b_k := sSup J_k
  let L_j := volume.real J_j
  let L_k := volume.real J_k
  have haj : a_j < b_j := sInf_lt_sSup hJj_bdd hJj_pos
  have hak : a_k < b_k := sInf_lt_sSup hJk_bdd hJk_pos
  have hLj : L_j = b_j - a_j := volume_real_eq_sSup_sub_sInf hJj_conv hJj_bdd hJj_pos
  have hLk : L_k = b_k - a_k := volume_real_eq_sSup_sub_sInf hJk_conv hJk_bdd hJk_pos
  let c := C j k
  let Q₄ : ((ℝ × ℝ) × ℝ) → ℝ → ℝ :=
    fun p v₂ ↦ (Real.pi * (c * (p.1.1 - p.1.2) * (p.2 - v₂))) ^ 2
  let Q₃ : (ℝ × ℝ) → ℝ → ℝ := fun p v₁ ↦
    Real.pi ^ 2 * c ^ 2 * (p.1 - p.2) ^ 2 * (((v₁ - a_k) ^ 3 - (v₁ - b_k) ^ 3) / 3)
  let Q₂ : ℝ → ℝ → ℝ := fun u₁ u₂ ↦
    Real.pi ^ 2 * c ^ 2 * (u₁ - u₂) ^ 2 * (L_k ^ 4 / 6)
  let Q₁ : ℝ → ℝ := fun u₁ ↦
    Real.pi ^ 2 * c ^ 2 * (L_k ^ 4 / 6) * (((u₁ - a_j) ^ 3 - (u₁ - b_j) ^ 3) / 3)
  have hQ₃_eq : ∀ u₁ u₂ v₁, ∫ v₂ in Set.Icc a_k b_k, Q₄ ((u₁, u₂), v₁) v₂ = Q₃ (u₁, u₂) v₁ := by
    intro u₁ u₂ v₁
    have hfac : Q₄ ((u₁, u₂), v₁) =
        fun v₂ ↦ (Real.pi ^ 2 * c ^ 2 * (u₁ - u₂) ^ 2) * (v₁ - v₂) ^ 2 := by
      ext v₂; dsimp only [Q₄]; ring
    rw [hfac, integral_const_mul, setIntegral_Icc_const_sub_sq hak.le v₁]
  have hQ₂_eq : ∀ u₁ u₂, ∫ v₁ in Set.Icc a_k b_k, Q₃ (u₁, u₂) v₁ = Q₂ u₁ u₂ := fun u₁ u₂ ↦ by
    have hfac : Q₃ (u₁, u₂) =
        fun v₁ ↦ (Real.pi ^ 2 * c ^ 2 * (u₁ - u₂) ^ 2) *
          (((v₁ - a_k) ^ 3 - (v₁ - b_k) ^ 3) / 3) := rfl
    rw [hfac, integral_const_mul, setIntegral_Icc_sub_cube_diff hak.le]
    dsimp only [Q₂]
    rw [hLk]
  have hQ₁_eq : ∀ u₁, ∫ u₂ in Set.Icc a_j b_j, Q₂ u₁ u₂ = Q₁ u₁ := fun u₁ ↦ by
    have hfac : Q₂ u₁ =
        fun u₂ ↦ (Real.pi ^ 2 * c ^ 2 * (L_k ^ 4 / 6)) * (u₁ - u₂) ^ 2 := funext fun u₂ ↦ by
      dsimp only [Q₂]; ring
    rw [hfac, integral_const_mul, setIntegral_Icc_const_sub_sq haj.le u₁]
  have hQ₀_eq : ∫ u₁ in Set.Icc a_j b_j, Q₁ u₁ =
      Real.pi ^ 2 * c ^ 2 * (L_j ^ 4 / 6) * (L_k ^ 4 / 6) := by
    have hfac : Q₁ = fun u₁ ↦ (Real.pi ^ 2 * c ^ 2 * (L_k ^ 4 / 6)) *
        (((u₁ - a_j) ^ 3 - (u₁ - b_j) ^ 3) / 3) := rfl
    rw [hfac, integral_const_mul, setIntegral_Icc_sub_cube_diff haj.le, hLj]
    ring
  let M : ℝ := (Real.pi ^ 4 / 3) * c ^ 4 * L_j ^ 4 * L_k ^ 4
  have h4 : ∀ u₁ ∈ Set.Icc a_j b_j, ∀ u₂ ∈ Set.Icc a_j b_j,
      ∀ v₁ ∈ Set.Icc a_k b_k, ∀ v₂ ∈ Set.Icc a_k b_k,
      0 ≤ Q₄ ((u₁, u₂), v₁) v₂ - sinDefect4 c ((u₁, u₂), v₁) v₂ ∧
        Q₄ ((u₁, u₂), v₁) v₂ - sinDefect4 c ((u₁, u₂), v₁) v₂ ≤ M := by
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂
    obtain ⟨h0, hle⟩ := sin_sq_sub_le (Real.pi * (c * (u₁ - u₂) * (v₁ - v₂)))
    refine ⟨h0, hle.trans ?_⟩
    have hu_abs : |u₁ - u₂| ≤ L_j := by
      rw [hLj, abs_le]
      exact ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
    have hv_abs : |v₁ - v₂| ≤ L_k := by
      rw [hLk, abs_le]
      exact ⟨by linarith [hv₁.1, hv₂.2], by linarith [hv₁.2, hv₂.1]⟩
    have hu4 : (u₁ - u₂) ^ 4 ≤ L_j ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, ← sq_abs (u₁ - u₂)]
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (abs_nonneg _) hu_abs 2) 2
    have hv4 : (v₁ - v₂) ^ 4 ≤ L_k ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, ← sq_abs (v₁ - v₂)]
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (abs_nonneg _) hv_abs 2) 2
    have hpow : (Real.pi * (c * (u₁ - u₂) * (v₁ - v₂))) ^ 4 / 3 =
        (Real.pi ^ 4 / 3) * c ^ 4 * (u₁ - u₂) ^ 4 * (v₁ - v₂) ^ 4 := by ring
    rw [hpow]
    dsimp only [M]
    gcongr
  have h3 : ∀ u₁ ∈ Set.Icc a_j b_j, ∀ u₂ ∈ Set.Icc a_j b_j, ∀ v₁ ∈ Set.Icc a_k b_k,
      0 ≤ Q₃ (u₁, u₂) v₁ - sinDefect3 c a_k b_k (u₁, u₂) v₁ ∧
        Q₃ (u₁, u₂) v₁ - sinDefect3 c a_k b_k (u₁, u₂) v₁ ≤ M * L_k := by
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁
    rw [← hQ₃_eq u₁ u₂ v₁, hLk]
    exact setIntegral_Icc_sub_bounds hak.le (Q₄ ((u₁, u₂), v₁)) (sinDefect4 c ((u₁, u₂), v₁))
      (by dsimp only [Q₄]; fun_prop)
      (continuous_uncurry_app (continuous_sinDefect4 c) ((u₁, u₂), v₁))
      (fun v₂ hv₂ ↦ h4 u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂)
  have h2 : ∀ u₁ ∈ Set.Icc a_j b_j, ∀ u₂ ∈ Set.Icc a_j b_j,
      0 ≤ Q₂ u₁ u₂ - sinDefect2 c a_k b_k u₁ u₂ ∧
        Q₂ u₁ u₂ - sinDefect2 c a_k b_k u₁ u₂ ≤ M * L_k ^ 2 := by
    intro u₁ hu₁ u₂ hu₂
    rw [← hQ₂_eq u₁ u₂, show M * L_k ^ 2 = (M * L_k) * (b_k - a_k) by rw [hLk]; ring]
    exact setIntegral_Icc_sub_bounds hak.le (Q₃ (u₁, u₂)) (sinDefect3 c a_k b_k (u₁, u₂))
      (by dsimp only [Q₃]; fun_prop)
      (continuous_uncurry_app (continuous_sinDefect3 c a_k b_k) (u₁, u₂))
      (fun v₁ hv₁ ↦ h3 u₁ hu₁ u₂ hu₂ v₁ hv₁)
  have h1 : ∀ u₁ ∈ Set.Icc a_j b_j,
      0 ≤ Q₁ u₁ - sinDefect1 c a_j b_j a_k b_k u₁ ∧
        Q₁ u₁ - sinDefect1 c a_j b_j a_k b_k u₁ ≤ M * L_k ^ 2 * L_j := by
    intro u₁ hu₁
    rw [← hQ₁_eq u₁, hLj]
    exact setIntegral_Icc_sub_bounds haj.le (Q₂ u₁) (sinDefect2 c a_k b_k u₁)
      (by dsimp only [Q₂]; fun_prop)
      (continuous_uncurry_app (continuous_sinDefect2 c a_k b_k hak.le) u₁)
      (fun u₂ hu₂ ↦ h2 u₁ hu₁ u₂ hu₂)
  have h0 :
      0 ≤ (Real.pi ^ 2 * c ^ 2 * (L_j ^ 4 / 6) * (L_k ^ 4 / 6)) -
          (∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁) ∧
        (Real.pi ^ 2 * c ^ 2 * (L_j ^ 4 / 6) * (L_k ^ 4 / 6)) -
          (∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁) ≤
          M * (L_j ^ 2 * L_k ^ 2) := by
    rw [← hQ₀_eq, show M * (L_j ^ 2 * L_k ^ 2) = (M * L_k ^ 2 * L_j) * (b_j - a_j) by
      rw [hLj]; ring]
    exact setIntegral_Icc_sub_bounds haj.le Q₁ (sinDefect1 c a_j b_j a_k b_k)
      (by dsimp only [Q₁]; fun_prop)
      (continuous_sinDefect1 c a_j b_j a_k b_k hak.le) h1
  have hlead : 4 / (L_j ^ 2 * L_k ^ 2) * (Real.pi ^ 2 * c ^ 2 * (L_j ^ 4 / 6) * (L_k ^ 4 / 6)) =
      (Real.pi ^ 2 / 9) * c ^ 2 * L_j ^ 2 * L_k ^ 2 := by
    field_simp [hJj_pos.ne', hJk_pos.ne']
    ring
  have hscale : 0 ≤ 4 / (L_j ^ 2 * L_k ^ 2) := by positivity
  have hdiff_nonneg :
      0 ≤ (Real.pi ^ 2 / 9) * c ^ 2 * L_j ^ 2 * L_k ^ 2 -
        4 / (L_j ^ 2 * L_k ^ 2) *
          (∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁) := by
    rw [← hlead, ← mul_sub]
    exact mul_nonneg hscale h0.1
  have hdiff_le :
      (Real.pi ^ 2 / 9) * c ^ 2 * L_j ^ 2 * L_k ^ 2 -
        4 / (L_j ^ 2 * L_k ^ 2) *
          (∫ u₁ in Set.Icc a_j b_j, sinDefect1 c a_j b_j a_k b_k u₁) ≤
      (4 * Real.pi ^ 4 / 3) * c ^ 4 * L_j ^ 4 * L_k ^ 4 := by
    rw [← hlead, ← mul_sub]
    have hle1 := mul_le_mul_of_nonneg_left h0.2 hscale
    have hle2 : 4 / (L_j ^ 2 * L_k ^ 2) * (M * (L_j ^ 2 * L_k ^ 2)) =
        (4 * Real.pi ^ 4 / 3) * c ^ 4 * L_j ^ 4 * L_k ^ 4 := by
      dsimp only [M]
      field_simp [hJj_pos.ne', hJk_pos.ne']
    exact hle1.trans_eq hle2
  rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
  exact hdiff_le

/-- **Asymptotic defect expansion (`thm:four_point_obstruction`, part 4b)**:
varying `C c` smoothly with `C c j k = c`,
`rectDefectSq (C c) g j k ξ J_j J_k - (π² / 9) c² L_j² L_k² = O(c⁴ L_j⁴ L_k⁴)` as `c → 0`. -/
theorem rectDefectSq_isBigO {d : ℕ} (C : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ → ℂ) {j k : Fin d} (hjk : j ≠ k)
    (hC : ∀ c, (C c).IsSymm) (hCjk : ∀ c, C c j k = c)
    {I : Fin d → Set ℝ} (hI : ∀ m, ∀ t ∈ I m, g m t ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ∀ m, m ≠ j → m ≠ k → ξ m ∈ I m)
    {J_j J_k : Set ℝ} (hJj_sub : J_j ⊆ I j) (hJk_sub : J_k ⊆ I k)
    (hJj_conv : Convex ℝ J_j) (hJj_bdd : Bornology.IsBounded J_j) (hJj_pos : 0 < volume.real J_j)
    (hJk_conv : Convex ℝ J_k) (hJk_bdd : Bornology.IsBounded J_k) (hJk_pos : 0 < volume.real J_k) :
    (fun c : ℝ ↦ rectDefectSq (C c) g j k ξ J_j J_k -
        (Real.pi ^ 2 / 9) * c ^ 2 * volume.real J_j ^ 2 * volume.real J_k ^ 2)
      =O[𝓝 0] fun c : ℝ ↦ c ^ 4 * volume.real J_j ^ 4 * volume.real J_k ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (4 * Real.pi ^ 4 / 3) (.of_forall fun c ↦ ?_)
  have h := abs_rectDefectSq_sub_le (C c) g hjk (hC c) hI hξ hJj_sub hJk_sub hJj_conv hJj_bdd
    hJj_pos hJk_conv hJk_bdd hJk_pos
  rw [hCjk c] at h
  have hpow4 : 0 ≤ c ^ 4 * volume.real J_j ^ 4 * volume.real J_k ^ 4 := by
    have hc4 : 0 ≤ c ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact sq_nonneg _
    exact mul_nonneg (mul_nonneg hc4 (pow_nonneg ENNReal.toReal_nonneg 4))
      (pow_nonneg ENNReal.toReal_nonneg 4)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow4]
  exact h.trans_eq (by ring)

end RectangularDefect

/-! ### Explicit `C_c^\infty` partition-of-unity witness (`2 ≤ d`) -/

section SmoothCompactWitness

/-- Smooth compactly supported partition-of-unity bump
`smoothTransition (x + 1) - smoothTransition x`, supported in `[-1, 1]`, strictly positive on
`(-1, 1)`, and summing to `1` over `ℤ`-translates. -/
def smoothPou (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

theorem smoothPou_def (x : ℝ) :
    smoothPou x = Real.smoothTransition (x + 1) - Real.smoothTransition x := by
  rfl

@[simp] theorem smoothPou_apply (x : ℝ) :
    smoothPou x = Real.smoothTransition (x + 1) - Real.smoothTransition x := by
  rfl

theorem contDiff_smoothPou : ContDiff ℝ (⊤ : ℕ∞) smoothPou := by
  have heq : smoothPou = fun x : ℝ ↦ Real.smoothTransition (x + 1) - Real.smoothTransition x :=
    rfl
  rw [heq]
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem smoothPou_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    smoothPou x = 0 := by
  rw [smoothPou_apply]
  rcases lt_or_ge x (-1) with hlt | hge
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · have h1 : 1 < x := lt_of_not_ge fun hle ↦ hx ⟨hge, hle⟩
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h1.le, sub_self]

theorem hasCompactSupport_smoothPou : HasCompactSupport smoothPou :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun hnot ↦ hx (smoothPou_eq_zero_of_notMem_Icc hnot)

theorem smoothPou_nonneg (x : ℝ) : 0 ≤ smoothPou x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem smoothPou_le_one (x : ℝ) : smoothPou x ≤ 1 := by
  rw [smoothPou_apply]
  linarith [Real.smoothTransition.le_one (x + 1), Real.smoothTransition.nonneg x]

theorem smoothPou_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < smoothPou x := by
  rw [smoothPou_apply]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [Real.smoothTransition.zero_of_nonpos hx0, sub_zero]
    exact Real.smoothTransition.pos_of_pos (by linarith [hx.1])
  · rw [Real.smoothTransition.one_of_one_le (by linarith [hx0])]
    exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hx.2)

theorem tsum_smoothPou_sub_int (x : ℝ) : (∑' m : ℤ, smoothPou (x - m)) = 1 := by
  let K : ℕ := ⌈|x|⌉.toNat + 2
  have hK_ge : |x| + 2 ≤ (K : ℝ) := by
    have h1 : |x| ≤ (⌈|x|⌉ : ℝ) := Int.le_ceil |x|
    have h2 : (⌈|x|⌉ : ℝ) ≤ (⌈|x|⌉.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈|x|⌉
    have h3 : (K : ℝ) = (⌈|x|⌉.toNat : ℝ) + 2 := by push_cast [K]; ring
    linarith
  let s : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hout : ∀ m ∉ s, smoothPou (x - m) = 0 := fun m hm ↦ by
    apply smoothPou_eq_zero_of_notMem_Icc
    rw [Finset.mem_Icc] at hm
    push Not at hm
    intro ⟨hlo, hhi⟩
    rcases lt_or_ge m (-(K : ℤ)) with hlt | hge
    · have hm_le : (m : ℝ) ≤ -(K : ℝ) - 1 := by exact_mod_cast (show m ≤ -(K : ℤ) - 1 by omega)
      linarith [neg_abs_le x]
    · have hm_ge : (K : ℝ) + 1 ≤ (m : ℝ) := by
        have hgt := hm hge
        exact_mod_cast (show (K : ℤ) + 1 ≤ m by omega)
      linarith [le_abs_self x]
  rw [tsum_eq_sum hout]
  let f : ℕ → ℝ := fun i ↦ Real.smoothTransition (x - (-(K : ℤ) + i : ℤ) + 1)
  have hbij :
      ∑ i ∈ Finset.range (2 * K + 1), (f i - f (i + 1)) = ∑ m ∈ s, smoothPou (x - m) := by
    refine Finset.sum_bij (fun i _ ↦ (-(K : ℤ) + i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨(m + K).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      dsimp only [f]
      rw [smoothPou_apply]
      congr 2
      push_cast
      ring
  rw [← hbij, Finset.sum_range_sub' f (2 * K + 1)]
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le]
    push_cast
    linarith [neg_abs_le x]
  have hfend : f (2 * K + 1) = 0 := by
    dsimp only [f]
    rw [Real.smoothTransition.zero_of_nonpos]
    push_cast
    linarith [le_abs_self x]
  rw [hf0, hfend, sub_zero]

/-- Elementary symmetric matrix with entry `c` at `(j, k)` and `(k, j)` and `0` elsewhere. -/
def offDiagSymmMatrix {d : ℕ} (j k : Fin d) (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun m n ↦ if (m = j ∧ n = k) ∨ (m = k ∧ n = j) then c else 0

theorem offDiagSymmMatrix_def {d : ℕ} (j k : Fin d) (c : ℝ) :
    offDiagSymmMatrix j k c =
      Matrix.of fun m n ↦ if (m = j ∧ n = k) ∨ (m = k ∧ n = j) then c else 0 := by
  rfl

@[simp] theorem offDiagSymmMatrix_apply {d : ℕ} (j k : Fin d) (c : ℝ) (m n : Fin d) :
    offDiagSymmMatrix j k c m n =
      if (m = j ∧ n = k) ∨ (m = k ∧ n = j) then c else 0 := by
  rfl

theorem offDiagSymmMatrix_isSymm {d : ℕ} (j k : Fin d) (c : ℝ) :
    (offDiagSymmMatrix j k c).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, offDiagSymmMatrix_apply]
  by_cases h1 : (n = j ∧ m = k) ∨ (n = k ∧ m = j)
  · have h2 : (m = j ∧ n = k) ∨ (m = k ∧ n = j) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((m = j ∧ n = k) ∨ (m = k ∧ n = j)) := by tauto
    simp [h1, h2]

/-- **Explicit `C_c^\infty` non-vacuity witness (`2 ≤ d`)**: using `smoothPou` and its symmetric
partition-of-unity dual (`N = 2`, `β = 1/3`) together with a nonzero off-diagonal symmetric
matrix `C`, witnesses `thm:main_constructive`, `prop:nonseparable`, and
`thm:four_point_obstruction` simultaneously. -/
theorem exists_smooth_compactSupport_nonseparable_dual_witness {d : ℕ} (hd : 2 ≤ d) :
    ∃ (a b : Fin d → ℝ) (g γ : Fin d → ℝ → ℂ) (C : Matrix (Fin d) (Fin d) ℝ)
      (j k : Fin d) (ξ : Fin d → ℝ) (J_j J_k : Set ℝ),
      (∀ m, 0 < a m) ∧ (∀ m, 0 < b m) ∧ C.IsSymm ∧ j ≠ k ∧ C j k ≠ 0 ∧
      (∃ (hgC : MemLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (hγC : MemLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        IsDualGaborLp
          (hgC.toLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x))
          (hγC.toLp (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x))
          (shearedLattice a b C)) ∧
      HasCompactSupport (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) ∧
      HasCompactSupport (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun γ x) ∧
      ¬ IsSeparable (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) ∧
      0 < rectDefectSq C g j k ξ J_j J_k := by
  let g₁ : ℝ → ℂ := fun x ↦ (smoothPou x : ℂ)
  let γ₁_real : ℝ → ℝ := Gabor.partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou
  let γ₁ : ℝ → ℂ := fun x ↦ (γ₁_real x : ℂ)
  have hsupp_2 : ∀ x ∉ Set.Icc (-1 : ℝ) (-1 + (2 : ℕ)), smoothPou x = 0 := fun x hx ↦
    smoothPou_eq_zero_of_notMem_Icc fun ⟨h1, h2⟩ ↦ hx ⟨h1, by norm_num; linarith⟩
  have hdual₁ : Gabor.IsDualGaborWindow g₁ γ₁ 1 (1 / 3) :=
    Gabor.isDualGaborWindow_partitionOfUnity_symm (by omega) (-1)
      contDiff_smoothPou.continuous.aestronglyMeasurable
      ⟨1, fun x ↦ by rw [abs_of_nonneg (smoothPou_nonneg x)]; exact smoothPou_le_one x⟩
      hsupp_2 (.of_forall tsum_smoothPou_sub_int) (by norm_num)
  have hcs_g₁ : HasCompactSupport g₁ :=
    hasCompactSupport_smoothPou.comp_left Complex.ofReal_zero
  have hcs_γ₁ : HasCompactSupport γ₁ :=
    (Gabor.hasCompactSupport_partitionDualWindow 2 _ hsupp_2).comp_left Complex.ofReal_zero
  have hcd_g₁ : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
    Complex.ofRealCLM.contDiff.comp contDiff_smoothPou
  have hcd_γ₁_real : ContDiff ℝ (⊤ : ℕ∞) γ₁_real := by
    have hsum : γ₁_real =
        fun x ↦ ∑ n ∈ Finset.Icc (-(2 : ℤ) + 1) ((2 : ℤ) - 1),
          (1 / 3 : ℝ) * smoothPou (x + n) := by
      ext x
      exact Gabor.partitionDualWindow_apply 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou x
    rw [hsum]
    refine ContDiff.sum fun n _ ↦ ?_
    exact contDiff_const.mul (contDiff_smoothPou.comp (contDiff_id.add contDiff_const))
  have hcd_γ₁ : ContDiff ℝ (⊤ : ℕ∞) γ₁ := Complex.ofRealCLM.contDiff.comp hcd_γ₁_real
  let a : Fin d → ℝ := fun _ ↦ 1
  let b : Fin d → ℝ := fun _ ↦ 1 / 3
  let g : Fin d → ℝ → ℂ := fun _ ↦ g₁
  let γ : Fin d → ℝ → ℂ := fun _ ↦ γ₁
  let j₀ : Fin d := ⟨0, by omega⟩
  let k₀ : Fin d := ⟨1, by omega⟩
  have hjk : j₀ ≠ k₀ := by
    intro h
    have := congrArg Fin.val h
    norm_num [j₀, k₀] at this
  let C : Matrix (Fin d) (Fin d) ℝ := offDiagSymmMatrix j₀ k₀ 1
  have hC : C.IsSymm := offDiagSymmMatrix_isSymm j₀ k₀ 1
  have hCjk : C j₀ k₀ ≠ 0 := by
    simp [C, offDiagSymmMatrix_apply]
  obtain ⟨hlp, ⟨hcsg, hcdg⟩, ⟨hcsγ, hcdγ⟩⟩ :=
    main_constructive_dual_gabor (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
      (fun _ ↦ hdual₁) (fun _ ↦ hcs_g₁) (fun _ ↦ hcs_γ₁)
      (fun _ ↦ hcd_g₁) (fun _ ↦ hcd_γ₁) hC
  let I : Fin d → Set ℝ := fun _ ↦ Set.Ioo (-1 : ℝ) 1
  have hI_open : ∀ m, IsOpen (I m) ∧ (I m).Nonempty := fun _ ↦
    ⟨isOpen_Ioo, ⟨0, Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hg_ne : ∀ m, ∀ t ∈ I m, g m t ≠ 0 := fun _ t ht ↦ by
    simp only [g, g₁, Complex.ofReal_ne_zero]
    exact (smoothPou_pos_of_mem_Ioo ht).ne'
  have hnonsep : ¬ IsSeparable (fun x ↦ Metaplectic.quadraticChirpFun C x * tensorProductFun g x) :=
    not_isSeparable_quadraticChirpFun_tensorProduct hC ⟨j₀, k₀, hjk, hCjk⟩ g hI_open hg_ne
  let J : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hJ_sub : J ⊆ Set.Ioo (-1 : ℝ) 1 := fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hJ_pos : 0 < volume.real J := by
    rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hrect : 0 < rectDefectSq C g j₀ k₀ (fun _ ↦ 0) J J :=
    (rectDefectSq_pos_iff C g hjk hC hg_ne (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
      hJ_sub hJ_sub (convex_Ioo _ _) (Metric.isBounded_Ioo _ _) hJ_pos
      (convex_Ioo _ _) (Metric.isBounded_Ioo _ _) hJ_pos).mpr hCjk
  exact ⟨a, b, g, γ, C, j₀, k₀, fun _ ↦ 0, J, J,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, hC, hjk, hCjk,
    hlp, hcsg, hcdg, hcsγ, hcdγ, hnonsep, hrect⟩

end SmoothCompactWitness

end Papers.arxiv_2606_09300
