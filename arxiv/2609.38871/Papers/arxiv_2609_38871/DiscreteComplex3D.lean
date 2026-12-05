module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.IncidenceComplex2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Cell-Centered Discrete De Rham Complex

Formalization of the three-dimensional cell-centered divergence, zero-boundary scalar and relative
edge potentials, matching discrete gradient and curl operators, kernel of the curl, and exactness
`range(curl3D) = ker(divHat3D)` from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid
Preconditioner for Cell-Centered Nearly Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Main declarations

- **Potentials and operators**: `divHat3D`, `Potential3D`, `extendPotential3D`, `Edge3D`,
  `extendEdgeX`, `extendEdgeY`, `extendEdgeZ`, `grad3D`, `curl3D`.
- **Complex relations and exactness**: `divHat3D_comp_curl3D`, `curl3D_comp_grad3D`,
  `grad3D_injective`, `ker_curl3D_eq_range_grad3D`, `finrank_ker_divHat3D`,
  `finrank_ker_divHat3D_eq_factored`, `finrank_ker_divHat3D_of_two_le`,
  `range_curl3D_eq_ker_divHat3D`.

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 3.1: `divHat3D_comp_curl3D`.
  - Section 4.2: `divHat3D`, `Potential3D`, `Edge3D`,
    `grad3D`, `curl3D`, `curl3D_comp_grad3D`, `grad3D_injective`, `ker_curl3D_eq_range_grad3D`,
    `finrank_ker_divHat3D`, `finrank_ker_divHat3D_eq_factored`, `finrank_ker_divHat3D_of_two_le`,
    `range_curl3D_eq_ker_divHat3D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38871

open Matrix Module

private lemma zero_of_zero_of_add_succ_eq_zero {n : ℕ} (g : Fin (n + 1) → ℝ)
    (hg0 : g 0 = 0) (hadd : ∀ i : Fin n, g i.succ + g i.castSucc = 0) :
    ∀ a : Fin (n + 1), g a = 0 := fun a ↦ by
  have hind : ∀ k (hk : k < n + 1), g ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k with
    | zero => intro _; exact hg0
    | succ k ih =>
      intro hk; have hs := hadd ⟨k, by omega⟩
      have h1 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, hk⟩ := rfl
      have h2 : (⟨k, by omega⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
      rw [h1, h2, ih (by omega), add_zero] at hs; exact hs
  exact hind a.val a.isLt

private lemma fin_prefix_diff_sum {n : ℕ} (g : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    ∑ i : Fin n, (if (i : ℕ) < (a : ℕ) then g i.succ - g i.castSucc else 0) = g a - g 0 := by
  have hind : ∀ k (hk : k < n + 1),
      ∑ i : Fin n, (if (i : ℕ) < k then g i.succ - g i.castSucc else 0) = g ⟨k, hk⟩ - g 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; let i₀ : Fin n := ⟨k, by omega⟩
      have hsplit : ∑ i : Fin n, (if (i : ℕ) < k + 1 then g i.succ - g i.castSucc else 0) =
          (∑ i : Fin n, if (i : ℕ) < k then g i.succ - g i.castSucc else 0) +
            (g i₀.succ - g i₀.castSucc) := by
        rw [← show ∑ i : Fin n, (if i = i₀ then g i₀.succ - g i₀.castSucc else 0) =
            g i₀.succ - g i₀.castSucc by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          simp [hi, show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
      rw [hsplit, ih (by omega)]
      change g ⟨k, by omega⟩ - g 0 + (g ⟨k + 1, hk⟩ - g ⟨k, by omega⟩) = _; ring
  exact hind a.val a.isLt

private lemma fin3_cases (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by
  rcases d with ⟨_ | _ | _ | _, hd⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr rfl); omega]

private lemma finrank_sub_three_sq_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * n ^ 3 + 1 - 3 * n ^ 2 = (n - 1) ^ 2 * (2 * n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h : 2 * (k + 1) ^ 3 + 1 = 3 * (k + 1) ^ 2 + k ^ 2 * (2 * (k + 1) + 1) := by ring
    omega


/-! ### Three-dimensional cell-centered complex -/

/-- The unweighted 3D cell-centered divergence operator
`[G ⊗ M ⊗ M, M ⊗ G ⊗ M, M ⊗ M ⊗ G]`. -/
def divHat3D (n : ℕ) :
    ((Fin n × Fin n × Fin n) × Fin 3 → ℝ) →ₗ[ℝ]
      (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → ℝ) where
  toFun v p := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    (matG n p.1 i * matM n p.2.1 j * matM n p.2.2 k * v ((i, j, k), 0) +
      matM n p.1 i * matG n p.2.1 j * matM n p.2.2 k * v ((i, j, k), 1) +
      matM n p.1 i * matM n p.2.1 j * matG n p.2.2 k * v ((i, j, k), 2))
  map_add' u v := funext fun p ↦ by
    have hadd : ∀ (f g : Fin n → Fin n → Fin n → ℝ),
        (∑ i, ∑ j, ∑ k, f i j k) + (∑ i, ∑ j, ∑ k, g i j k) = ∑ i, ∑ j, ∑ k, (f i j k + g i j k) :=
      fun f g ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib.symm
    dsimp only [Pi.add_apply]; rw [hadd]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  map_smul' c v := funext fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

/-- Definitional expansion of `divHat3D`. -/
theorem divHat3D_def (n : ℕ) (v : (Fin n × Fin n × Fin n) × Fin 3 → ℝ)
    (p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    divHat3D n v p = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (matG n p.1 i * matM n p.2.1 j * matM n p.2.2 k * v ((i, j, k), 0) +
        matM n p.1 i * matG n p.2.1 j * matM n p.2.2 k * v ((i, j, k), 1) +
        matM n p.1 i * matM n p.2.1 j * matG n p.2.2 k * v ((i, j, k), 2)) := rfl

@[simp] theorem divHat3D_apply (n : ℕ) (v : (Fin n × Fin n × Fin n) × Fin 3 → ℝ)
    (a b c : Fin (n + 1)) :
    divHat3D n v (a, b, c) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (matG n a i * matM n b j * matM n c k * v ((i, j, k), 0) +
        matM n a i * matG n b j * matM n c k * v ((i, j, k), 1) +
        matM n a i * matM n b j * matG n c k * v ((i, j, k), 2)) := rfl

/-- Space of zero-boundary 3D interior scalar potentials on an `n × n × n` grid. -/
abbrev Potential3D (n : ℕ) := Fin (n - 1) × Fin (n - 1) × Fin (n - 1) → ℝ

/-- Zero-extension of an interior 3D scalar potential to all grid vertices. -/
def extendPotential3D (n : ℕ) :
    Potential3D n →ₗ[ℝ] (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → ℝ) where
  toFun ψ p :=
    extend1D n (fun a ↦ extendPotential2D n (fun q ↦ ψ (a, q.1, q.2)) (p.2.1, p.2.2)) p.1
  map_add' ψ₁ ψ₂ := funext fun p ↦ by
    have hfun : (fun a ↦ extendPotential2D n (fun q ↦ (ψ₁ + ψ₂) (a, q.1, q.2)) (p.2.1, p.2.2)) =
        (fun a ↦ extendPotential2D n (fun q ↦ ψ₁ (a, q.1, q.2)) (p.2.1, p.2.2)) +
        (fun a ↦ extendPotential2D n (fun q ↦ ψ₂ (a, q.1, q.2)) (p.2.1, p.2.2)) :=
      funext fun a ↦ by
        change extendPotential2D n ((fun q ↦ ψ₁ (a, q.1, q.2)) + (fun q ↦ ψ₂ (a, q.1, q.2)))
          (p.2.1, p.2.2) = _
        rw [map_add, Pi.add_apply]; rfl
    rw [hfun, map_add, Pi.add_apply]; rfl
  map_smul' r ψ := funext fun p ↦ by
    have hfun : (fun a ↦ extendPotential2D n (fun q ↦ (r • ψ) (a, q.1, q.2)) (p.2.1, p.2.2)) =
        r • (fun a ↦ extendPotential2D n (fun q ↦ ψ (a, q.1, q.2)) (p.2.1, p.2.2)) :=
      funext fun a ↦ by
        change extendPotential2D n (r • fun q ↦ ψ (a, q.1, q.2)) (p.2.1, p.2.2) = _
        rw [map_smul, Pi.smul_apply]; rfl
    rw [hfun, map_smul, Pi.smul_apply, RingHom.id_apply]; rfl

@[simp] theorem extendPotential3D_zero_1 (n : ℕ) (ψ : Potential3D n) (b c : Fin (n + 1)) :
    extendPotential3D n ψ (0, b, c) = 0 := by
  dsimp only [extendPotential3D, LinearMap.coe_mk, AddHom.coe_mk]; exact extend1D_zero n _
@[simp] theorem extendPotential3D_last_1 (n : ℕ) (ψ : Potential3D n) (b c : Fin (n + 1)) :
    extendPotential3D n ψ (Fin.last n, b, c) = 0 := by
  dsimp only [extendPotential3D, LinearMap.coe_mk, AddHom.coe_mk]; exact extend1D_last n _
@[simp] theorem extendPotential3D_zero_2 (n : ℕ) (ψ : Potential3D n) (a c : Fin (n + 1)) :
    extendPotential3D n ψ (a, 0, c) = 0 := by
  change extend1D n (fun x ↦ extendPotential2D n (fun q ↦ ψ (x, q.1, q.2)) (0, c)) a = 0
  simp only [extendPotential2D_zero_left]
  exact congrFun (map_zero (extend1D n)) a
@[simp] theorem extendPotential3D_last_2 (n : ℕ) (ψ : Potential3D n) (a c : Fin (n + 1)) :
    extendPotential3D n ψ (a, Fin.last n, c) = 0 := by
  change extend1D n (fun x ↦ extendPotential2D n (fun q ↦ ψ (x, q.1, q.2)) (Fin.last n, c)) a = 0
  simp only [extendPotential2D_last_left]
  exact congrFun (map_zero (extend1D n)) a
@[simp] theorem extendPotential3D_zero_3 (n : ℕ) (ψ : Potential3D n) (a b : Fin (n + 1)) :
    extendPotential3D n ψ (a, b, 0) = 0 := by
  change extend1D n (fun x ↦ extendPotential2D n (fun q ↦ ψ (x, q.1, q.2)) (b, 0)) a = 0
  simp only [extendPotential2D_zero_right]
  exact congrFun (map_zero (extend1D n)) a
@[simp] theorem extendPotential3D_last_3 (n : ℕ) (ψ : Potential3D n) (a b : Fin (n + 1)) :
    extendPotential3D n ψ (a, b, Fin.last n) = 0 := by
  change extend1D n (fun x ↦ extendPotential2D n (fun q ↦ ψ (x, q.1, q.2)) (b, Fin.last n)) a = 0
  simp only [extendPotential2D_last_right]
  exact congrFun (map_zero (extend1D n)) a
@[simp] theorem extendPotential3D_interior (n : ℕ) (ψ : Potential3D n) (a b c : Fin (n - 1)) :
    extendPotential3D n ψ (⟨(a : ℕ) + 1, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩,
      ⟨(c : ℕ) + 1, by omega⟩) = ψ (a, b, c) := by
  change extend1D n (fun x ↦ extendPotential2D n (fun q ↦ ψ (x, q.1, q.2))
    (⟨(b : ℕ) + 1, by omega⟩, ⟨(c : ℕ) + 1, by omega⟩)) ⟨(a : ℕ) + 1, by omega⟩ = ψ (a, b, c)
  rw [extend1D_interior, extendPotential2D_interior]

/-- Injectivity of the three-dimensional zero-boundary potential extension. -/
theorem extendPotential3D_injective (n : ℕ) : Function.Injective (extendPotential3D n) :=
  fun _ _ h ↦ by
    ext ⟨a, b, c⟩; simpa using congrFun h
      (⟨(a : ℕ) + 1, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩, ⟨(c : ℕ) + 1, by omega⟩)

/-- Space of relative 3D edge potentials with vanishing transverse-boundary cochain values. -/
abbrev Edge3D (n : ℕ) := (Fin n × Fin (n - 1) × Fin (n - 1) → ℝ) ×
  (Fin (n - 1) × Fin n × Fin (n - 1) → ℝ) × (Fin (n - 1) × Fin (n - 1) × Fin n → ℝ)

/-- Zero-extension of the `x`-component of `Edge3D n` to transverse boundary vertices. -/
def extendEdgeX (n : ℕ) (ex : Fin n × Fin (n - 1) × Fin (n - 1) → ℝ) (i : Fin n)
    (b c : Fin (n + 1)) : ℝ := extendPotential2D n (fun p ↦ ex (i, p.1, p.2)) (b, c)
/-- Zero-extension of the `y`-component of `Edge3D n` to transverse boundary vertices. -/
def extendEdgeY (n : ℕ) (ey : Fin (n - 1) × Fin n × Fin (n - 1) → ℝ) (a : Fin (n + 1))
    (j : Fin n) (c : Fin (n + 1)) : ℝ := extendPotential2D n (fun p ↦ ey (p.1, j, p.2)) (a, c)
/-- Zero-extension of the `z`-component of `Edge3D n` to transverse boundary vertices. -/
def extendEdgeZ (n : ℕ) (ez : Fin (n - 1) × Fin (n - 1) × Fin n → ℝ) (a b : Fin (n + 1))
    (k : Fin n) : ℝ := extendPotential2D n (fun p ↦ ez (p.1, p.2, k)) (a, b)

/-- The 3D discrete gradient `∇_h : Potential3D n →ₗ[ℝ] Edge3D n` with reversed vertex
coordinates `[L ⊗ I ⊗ I, I ⊗ L ⊗ I, I ⊗ I ⊗ L]`. -/
def grad3D (n : ℕ) : Potential3D n →ₗ[ℝ] Edge3D n where
  toFun ψ :=
    let ψExt := extendPotential3D n ψ
    (fun q ↦ ∑ a, matL n q.1 a * ψExt (a, ⟨(q.2.1 : ℕ) + 1, by omega⟩, ⟨(q.2.2 : ℕ) + 1, by omega⟩),
     fun q ↦ ∑ b, matL n q.2.1 b * ψExt (⟨(q.1 : ℕ) + 1, by omega⟩, b, ⟨(q.2.2 : ℕ) + 1, by omega⟩),
     fun q ↦ ∑ c, matL n q.2.2 c * ψExt (⟨(q.1 : ℕ) + 1, by omega⟩, ⟨(q.2.1 : ℕ) + 1, by omega⟩, c))
  map_add' _ _ := by
    ext ⟨_, _, _⟩ <;> simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext ⟨_, _, _⟩ <;> simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd, Finset.mul_sum, mul_left_comm]

private lemma extendEdgeX_grad3D (n : ℕ) (ψ : Potential3D n) (i : Fin n) (b c : Fin (n + 1)) :
    extendEdgeX n (grad3D n ψ).1 i b c = ∑ a, matL n i a * extendPotential3D n ψ (a, b, c) := by
  rcases extend1D_cases n (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    [simp [extendEdgeX]; simp [extendEdgeX];
      rcases extend1D_cases n (fun _ ↦ 0) c with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        simp [extendEdgeX, grad3D]]

private lemma extendEdgeY_grad3D (n : ℕ) (ψ : Potential3D n) (a : Fin (n + 1)) (j : Fin n)
    (c : Fin (n + 1)) :
    extendEdgeY n (grad3D n ψ).2.1 a j c = ∑ b, matL n j b * extendPotential3D n ψ (a, b, c) := by
  rcases extend1D_cases n (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    [simp [extendEdgeY]; simp [extendEdgeY];
      rcases extend1D_cases n (fun _ ↦ 0) c with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        simp [extendEdgeY, grad3D]]

private lemma extendEdgeZ_grad3D (n : ℕ) (ψ : Potential3D n) (a b : Fin (n + 1)) (k : Fin n) :
    extendEdgeZ n (grad3D n ψ).2.2 a b k = ∑ c, matL n k c * extendPotential3D n ψ (a, b, c) := by
  rcases extend1D_cases n (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    [simp [extendEdgeZ]; simp [extendEdgeZ];
      rcases extend1D_cases n (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        simp [extendEdgeZ, grad3D]]

private lemma extendEdgeX_add (n : ℕ) (ex₁ ex₂ : Fin n × Fin (n - 1) × Fin (n - 1) → ℝ)
    (i : Fin n) (b c : Fin (n + 1)) :
    extendEdgeX n (ex₁ + ex₂) i b c = extendEdgeX n ex₁ i b c + extendEdgeX n ex₂ i b c :=
  congrFun (map_add (extendPotential2D n)
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ex₁ (i, p.1, p.2))
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ex₂ (i, p.1, p.2))) (b, c)

private lemma extendEdgeY_add (n : ℕ) (ey₁ ey₂ : Fin (n - 1) × Fin n × Fin (n - 1) → ℝ)
    (a : Fin (n + 1)) (j : Fin n) (c : Fin (n + 1)) :
    extendEdgeY n (ey₁ + ey₂) a j c = extendEdgeY n ey₁ a j c + extendEdgeY n ey₂ a j c :=
  congrFun (map_add (extendPotential2D n)
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ey₁ (p.1, j, p.2))
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ey₂ (p.1, j, p.2))) (a, c)

private lemma extendEdgeZ_add (n : ℕ) (ez₁ ez₂ : Fin (n - 1) × Fin (n - 1) × Fin n → ℝ)
    (a b : Fin (n + 1)) (k : Fin n) :
    extendEdgeZ n (ez₁ + ez₂) a b k = extendEdgeZ n ez₁ a b k + extendEdgeZ n ez₂ a b k :=
  congrFun (map_add (extendPotential2D n)
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ez₁ (p.1, p.2, k))
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ez₂ (p.1, p.2, k))) (a, b)

private lemma extendEdgeX_smul (n : ℕ) (r : ℝ) (ex : Fin n × Fin (n - 1) × Fin (n - 1) → ℝ)
    (i : Fin n) (b c : Fin (n + 1)) :
    extendEdgeX n (r • ex) i b c = r * extendEdgeX n ex i b c :=
  congrFun (map_smul (extendPotential2D n) r
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ex (i, p.1, p.2))) (b, c)

private lemma extendEdgeY_smul (n : ℕ) (r : ℝ) (ey : Fin (n - 1) × Fin n × Fin (n - 1) → ℝ)
    (a : Fin (n + 1)) (j : Fin n) (c : Fin (n + 1)) :
    extendEdgeY n (r • ey) a j c = r * extendEdgeY n ey a j c :=
  congrFun (map_smul (extendPotential2D n) r
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ey (p.1, j, p.2))) (a, c)

private lemma extendEdgeZ_smul (n : ℕ) (r : ℝ) (ez : Fin (n - 1) × Fin (n - 1) × Fin n → ℝ)
    (a b : Fin (n + 1)) (k : Fin n) :
    extendEdgeZ n (r • ez) a b k = r * extendEdgeZ n ez a b k :=
  congrFun (map_smul (extendPotential2D n) r
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ ez (p.1, p.2, k))) (a, b)

/-- The 3D cell-centered discrete curl `K_h : Edge3D n →ₗ[ℝ] ((Fin n × Fin n × Fin n) × Fin 3 → ℝ)`
in reversed vertex and transverse edge coordinates. -/
noncomputable def curl3D (n : ℕ) (h : ℝ) :
    Edge3D n →ₗ[ℝ] ((Fin n × Fin n × Fin n) × Fin 3 → ℝ) where
  toFun e q := let i := q.1.1; let j := q.1.2.1; let k := q.1.2.2; h⁻¹ ^ 2 *
    if q.2 = 0 then (∑ a, ∑ b, matA n i a * matL n j b * extendEdgeZ n e.2.2 a b k) -
      (∑ a, ∑ c, matA n i a * matL n k c * extendEdgeY n e.2.1 a j c)
    else if q.2 = 1 then (∑ b, ∑ c, matA n j b * matL n k c * extendEdgeX n e.1 i b c) -
      (∑ a, ∑ b, matL n i a * matA n j b * extendEdgeZ n e.2.2 a b k)
    else (∑ a, ∑ c, matL n i a * matA n k c * extendEdgeY n e.2.1 a j c) -
      (∑ b, ∑ c, matL n j b * matA n k c * extendEdgeX n e.1 i b c)
  map_add' e₁ e₂ := funext fun q ↦ by
    rcases q with ⟨⟨i, j, k⟩, d⟩
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    rcases fin3_cases d with rfl | rfl | rfl <;>
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, extendEdgeX_add, extendEdgeY_add,
        extendEdgeZ_add, mul_add, Finset.sum_add_distrib, ↓reduceIte, h10, h20, h21]; ring
  map_smul' r e := funext fun q ↦ by
    rcases q with ⟨⟨i, j, k⟩, d⟩
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    rcases fin3_cases d with rfl | rfl | rfl <;>
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        extendEdgeX_smul, extendEdgeY_smul, extendEdgeZ_smul, ↓reduceIte, h10, h20, h21]
      simp_rw [mul_left_comm _ r, ← Finset.mul_sum]; ring

@[simp] theorem curl3D_apply_zero (n : ℕ) (h : ℝ) (e : Edge3D n) (i j k : Fin n) :
    curl3D n h e ((i, j, k), 0) = h⁻¹ ^ 2 *
      ((∑ a, ∑ b, matA n i a * matL n j b * extendEdgeZ n e.2.2 a b k) -
        (∑ a, ∑ c, matA n i a * matL n k c * extendEdgeY n e.2.1 a j c)) := rfl
@[simp] theorem curl3D_apply_one (n : ℕ) (h : ℝ) (e : Edge3D n) (i j k : Fin n) :
    curl3D n h e ((i, j, k), 1) = h⁻¹ ^ 2 *
      ((∑ b, ∑ c, matA n j b * matL n k c * extendEdgeX n e.1 i b c) -
        (∑ a, ∑ b, matL n i a * matA n j b * extendEdgeZ n e.2.2 a b k)) := by simp [curl3D]
@[simp] theorem curl3D_apply_two (n : ℕ) (h : ℝ) (e : Edge3D n) (i j k : Fin n) :
    curl3D n h e ((i, j, k), 2) = h⁻¹ ^ 2 *
      ((∑ a, ∑ c, matL n i a * matA n k c * extendEdgeY n e.2.1 a j c) -
        (∑ b, ∑ c, matL n j b * matA n k c * extendEdgeX n e.1 i b c)) := by simp [curl3D]

private lemma sum_matA_matL_comp_rev {n : ℕ} (i j : Fin n) (g : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ r, ∑ s, matA n i r * matL n j s * g (Fin.rev r) (Fin.rev s) = (1 / 2 : ℝ) *
      (g i.castSucc j.succ + g i.succ j.succ - g i.castSucc j.castSucc - g i.succ j.castSucc) := by
  have hs : ∀ r, ∑ s, matA n i r * matL n j s * g (Fin.rev r) (Fin.rev s) =
      matA n i r * ∑ s, matL n j s * g (Fin.rev r) (Fin.rev s) := fun r ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hs, matL_mulVec_comp_rev]
  rw [matA_mulVec_comp_rev n (fun r ↦ g r j.succ - g r j.castSucc) i]; ring

private lemma sum_matL_matA_comp_rev {n : ℕ} (i j : Fin n) (g : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ r, ∑ s, matL n i r * matA n j s * g (Fin.rev r) (Fin.rev s) = (1 / 2 : ℝ) *
      (g i.succ j.castSucc + g i.succ j.succ - g i.castSucc j.castSucc - g i.castSucc j.succ) := by
  have hs : ∀ r, ∑ s, matL n i r * matA n j s * g (Fin.rev r) (Fin.rev s) =
      matL n i r * ∑ s, matA n j s * g (Fin.rev r) (Fin.rev s) := fun r ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hs, matA_mulVec_comp_rev]
  rw [matL_mulVec_comp_rev n (fun r ↦ (1 / 2 : ℝ) * (g r j.succ + g r j.castSucc)) i]; ring

private lemma sum_GM_AL_cancel {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf0l : ∀ s, f 0 s = 0) (hfnl : ∀ s, f (Fin.last n) s = 0)
    (hf0r : ∀ r, f r 0 = 0) (hfnr : ∀ r, f r (Fin.last n) = 0) (u v : Fin (n + 1)) :
    ∑ i, ∑ j, (matG n u i * matM n v j * (∑ r, ∑ s, matA n i r * matL n j s * f r s) -
      matM n u i * matG n v j * (∑ r, ∑ s, matL n i r * matA n j s * f r s)) = 0 := by
  let fR : Fin (n + 1) → Fin (n + 1) → ℝ := fun r s ↦ f (Fin.rev r) (Fin.rev s)
  have hf_eq : ∀ r s, f r s = fR (Fin.rev r) (Fin.rev s) := fun r s ↦ by simp [fR, Fin.rev_rev]
  have h1 : ∀ i j, ∑ r, ∑ s, matA n i r * matL n j s * f r s = (1 / 2 : ℝ) *
      (fR i.castSucc j.succ + fR i.succ j.succ - fR i.castSucc j.castSucc -
        fR i.succ j.castSucc) := fun i j ↦ by simp_rw [hf_eq]; exact sum_matA_matL_comp_rev i j fR
  have h2 : ∀ i j, ∑ r, ∑ s, matL n i r * matA n j s * f r s = (1 / 2 : ℝ) *
      (fR i.succ j.castSucc + fR i.succ j.succ - fR i.castSucc j.castSucc -
        fR i.castSucc j.succ) := fun i j ↦ by simp_rw [hf_eq]; exact sum_matL_matA_comp_rev i j fR
  simp only [h1, h2]
  have hf := sum_GM_MG_cancel fR (fun s ↦ by simp [fR, hfnl]) (fun s ↦ by simp [fR, hf0l])
    (fun r ↦ by simp [fR, hfnr]) (fun r ↦ by simp [fR, hf0r]) u v
  rw [show ∑ i, ∑ j, (matG n u i * matM n v j * ((1 / 2 : ℝ) * (fR i.castSucc j.succ +
        fR i.succ j.succ - fR i.castSucc j.castSucc - fR i.succ j.castSucc)) -
      matM n u i * matG n v j * ((1 / 2 : ℝ) * (fR i.succ j.castSucc + fR i.succ j.succ -
        fR i.castSucc j.castSucc - fR i.castSucc j.succ))) = (1 / 2 : ℝ) * ∑ i, ∑ j,
      (matG n u i * matM n v j * (fR i.castSucc j.succ + fR i.succ j.succ -
        fR i.castSucc j.castSucc - fR i.succ j.castSucc) - matM n u i * matG n v j *
        (fR i.succ j.castSucc + fR i.succ j.succ - fR i.castSucc j.castSucc -
        fR i.castSucc j.succ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hf, mul_zero]

/-- Exact complex property `D̂_h K_h = 0` in 3D. -/
theorem divHat3D_comp_curl3D (n : ℕ) (h : ℝ) : (divHat3D n).comp (curl3D n h) = 0 := by
  refine LinearMap.ext fun e ↦ funext fun p ↦ ?_; rcases p with ⟨a, b, c⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, divHat3D_apply,
    curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  let exT (i j k : Fin n) := ∑ b', ∑ c', matA n j b' * matL n k c' * extendEdgeX n e.1 i b' c'
  let exT' (i j k : Fin n) := ∑ b', ∑ c', matL n j b' * matA n k c' * extendEdgeX n e.1 i b' c'
  let eyT (i j k : Fin n) := ∑ a', ∑ c', matA n i a' * matL n k c' * extendEdgeY n e.2.1 a' j c'
  let eyT' (i j k : Fin n) := ∑ a', ∑ c', matL n i a' * matA n k c' * extendEdgeY n e.2.1 a' j c'
  let ezT (i j k : Fin n) := ∑ a', ∑ b', matA n i a' * matL n j b' * extendEdgeZ n e.2.2 a' b' k
  let ezT' (i j k : Fin n) := ∑ a', ∑ b', matL n i a' * matA n j b' * extendEdgeZ n e.2.2 a' b' k
  have hX : ∀ i, ∑ j, ∑ k, (matG n b j * matM n c k * exT i j k -
      matM n b j * matG n c k * exT' i j k) = 0 := fun i ↦
    sum_GM_AL_cancel (fun b' c' ↦ extendEdgeX n e.1 i b' c')
      (fun s ↦ extendPotential2D_zero_left n _ s) (fun s ↦ extendPotential2D_last_left n _ s)
      (fun r ↦ extendPotential2D_zero_right n _ r) (fun r ↦ extendPotential2D_last_right n _ r) b c
  have hY : ∀ j, ∑ i, ∑ k, (matG n a i * matM n c k * eyT i j k -
      matM n a i * matG n c k * eyT' i j k) = 0 := fun j ↦
    sum_GM_AL_cancel (fun a' c' ↦ extendEdgeY n e.2.1 a' j c')
      (fun s ↦ extendPotential2D_zero_left n _ s) (fun s ↦ extendPotential2D_last_left n _ s)
      (fun r ↦ extendPotential2D_zero_right n _ r) (fun r ↦ extendPotential2D_last_right n _ r) a c
  have hZ : ∀ k, ∑ i, ∑ j, (matG n a i * matM n b j * ezT i j k -
      matM n a i * matG n b j * ezT' i j k) = 0 := fun k ↦
    sum_GM_AL_cancel (fun a' b' ↦ extendEdgeZ n e.2.2 a' b' k)
      (fun s ↦ extendPotential2D_zero_left n _ s) (fun s ↦ extendPotential2D_last_left n _ s)
      (fun r ↦ extendPotential2D_zero_right n _ r) (fun r ↦ extendPotential2D_last_right n _ r) a b
  have hterm : ∀ i j k : Fin n,
      matG n a i * matM n b j * matM n c k * (h⁻¹ ^ 2 * (ezT i j k - eyT i j k)) +
        matM n a i * matG n b j * matM n c k * (h⁻¹ ^ 2 * (exT i j k - ezT' i j k)) +
        matM n a i * matM n b j * matG n c k * (h⁻¹ ^ 2 * (eyT' i j k - exT' i j k)) =
      h⁻¹ ^ 2 * ((matM n a i * (matG n b j * matM n c k * exT i j k -
          matM n b j * matG n c k * exT' i j k)) -
        (matM n b j * (matG n a i * matM n c k * eyT i j k -
          matM n a i * matG n c k * eyT' i j k)) +
        (matM n c k * (matG n a i * matM n b j * ezT i j k -
          matM n a i * matG n b j * ezT' i j k))) := fun i j k ↦ by ring
  change ∑ i, ∑ j, ∑ k,
    (matG n a i * matM n b j * matM n c k * (h⁻¹ ^ 2 * (ezT i j k - eyT i j k)) +
      matM n a i * matG n b j * matM n c k * (h⁻¹ ^ 2 * (exT i j k - ezT' i j k)) +
      matM n a i * matM n b j * matG n c k * (h⁻¹ ^ 2 * (eyT' i j k - exT' i j k))) = 0
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hx0 : ∑ i, ∑ j, ∑ k, matM n a i *
      (matG n b j * matM n c k * exT i j k - matM n b j * matG n c k * exT' i j k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp_rw [← Finset.mul_sum]; rw [hX i, mul_zero]
  have hy0 : ∑ i, ∑ j, ∑ k, matM n b j *
      (matG n a i * matM n c k * eyT i j k - matM n a i * matG n c k * eyT' i j k) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
      simp_rw [← Finset.mul_sum]; rw [hY j, mul_zero]
  have hz0 : ∑ i, ∑ j, ∑ k, matM n c k *
      (matG n a i * matM n b j * ezT i j k - matM n a i * matG n b j * ezT' i j k) = 0 := by
    rw [Finset.sum_comm]; conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [hZ k, mul_zero]
  rw [hx0, hy0, hz0, sub_zero, add_zero, mul_zero]

/-- Exact complex property `K_h ∇_h = 0` in 3D. -/
theorem curl3D_comp_grad3D (n : ℕ) (h : ℝ) : (curl3D n h).comp (grad3D n) = 0 := by
  refine LinearMap.ext fun ψ ↦ funext fun q ↦ ?_; rcases q with ⟨⟨i, j, k⟩, d⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  rcases fin3_cases d with rfl | rfl | rfl
  · rw [curl3D_apply_zero]; simp_rw [extendEdgeZ_grad3D, extendEdgeY_grad3D, Finset.mul_sum]
    have hc : ∑ a, ∑ b, ∑ c,
          matA n i a * matL n j b * (matL n k c * extendPotential3D n ψ (a, b, c)) =
        ∑ a, ∑ c, ∑ b,
          matA n i a * matL n k c * (matL n j b * extendPotential3D n ψ (a, b, c)) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, sub_self, mul_zero]
  · rw [curl3D_apply_one]; simp_rw [extendEdgeX_grad3D, extendEdgeZ_grad3D, Finset.mul_sum]
    have hc : ∑ b, ∑ c, ∑ a,
          matA n j b * matL n k c * (matL n i a * extendPotential3D n ψ (a, b, c)) =
        ∑ a, ∑ b, ∑ c,
          matL n i a * matA n j b * (matL n k c * extendPotential3D n ψ (a, b, c)) := by
      conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, sub_self, mul_zero]
  · rw [curl3D_apply_two]; simp_rw [extendEdgeY_grad3D, extendEdgeX_grad3D, Finset.mul_sum]
    have hc : ∑ a, ∑ c, ∑ b,
          matL n i a * matA n k c * (matL n j b * extendPotential3D n ψ (a, b, c)) =
        ∑ b, ∑ c, ∑ a,
          matL n j b * matA n k c * (matL n i a * extendPotential3D n ψ (a, b, c)) := by
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, sub_self, mul_zero]

private lemma matL_mulVec_eq_zero_of_zero_bdry {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hvlast : v (Fin.last n) = 0)
    (hL : ∀ i : Fin n, ∑ a : Fin (n + 1), matL n i a * v a = 0) : ∀ a : Fin (n + 1), v a = 0 := by
  have hrev : ∀ k (hk : k < n + 1), v (Fin.rev ⟨k, hk⟩) = 0 := fun k ↦ by
    induction k with
    | zero => intro _; simpa using hvlast
    | succ k ih =>
      intro hk; have hs := hL ⟨k, by omega⟩
      change (matL n *ᵥ v) ⟨k, by omega⟩ = 0 at hs; rw [matL_mulVec_apply] at hs
      change v (Fin.rev ⟨k + 1, hk⟩) - v (Fin.rev ⟨k, by omega⟩) = 0 at hs
      rw [ih (by omega), sub_zero] at hs; exact hs
  intro a; rw [← Fin.rev_rev a]; exact hrev (Fin.rev a).val (Fin.rev a).isLt

/-- Injectivity of `grad3D n` on zero-boundary 3D potentials. -/
theorem grad3D_injective (n : ℕ) : Function.Injective (grad3D n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ψ hgrad; rw [LinearMap.mem_ker] at hgrad
  apply extendPotential3D_injective n; ext ⟨a, b, c⟩; rw [map_zero, Pi.zero_apply]
  refine matL_mulVec_eq_zero_of_zero_bdry (v := fun a' ↦ extendPotential3D n ψ (a', b, c))
    (extendPotential3D_last_1 n ψ b c) (fun i ↦ ?_) a
  rw [← extendEdgeX_grad3D, hgrad]
  exact congrFun (map_zero (extendPotential2D n)) _

/-- Exactness `ker(K_h) = range(∇_h)` in 3D when `h ≠ 0`. -/
theorem ker_curl3D_eq_range_grad3D (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    LinearMap.ker (curl3D n h) = LinearMap.range (grad3D n) := by
  refine le_antisymm ?_ ?_
  · intro e he; rw [LinearMap.mem_ker] at he
    have hh2 : h⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hh)
    let fx (i : Fin n) (b c : Fin (n + 1)) := extendEdgeX n e.1 i (Fin.rev b) (Fin.rev c)
    let fy (a : Fin (n + 1)) (j : Fin n) (c : Fin (n + 1)) :=
      extendEdgeY n e.2.1 (Fin.rev a) j (Fin.rev c)
    let fz (a b : Fin (n + 1)) (k : Fin n) := extendEdgeZ n e.2.2 (Fin.rev a) (Fin.rev b) k
    have hfx_b0 : ∀ i c, fx i 0 c = 0 := fun i c ↦ by simp [fx, extendEdgeX]
    have hfx_bn : ∀ i c, fx i (Fin.last n) c = 0 := fun i c ↦ by simp [fx, extendEdgeX]
    have hfx_c0 : ∀ i b, fx i b 0 = 0 := fun i b ↦ by simp [fx, extendEdgeX]
    have hfx_cn : ∀ i b, fx i b (Fin.last n) = 0 := fun i b ↦ by simp [fx, extendEdgeX]
    have hfy_a0 : ∀ j c, fy 0 j c = 0 := fun j c ↦ by simp [fy, extendEdgeY]
    have hfy_an : ∀ j c, fy (Fin.last n) j c = 0 := fun j c ↦ by simp [fy, extendEdgeY]
    have hfy_c0 : ∀ a j, fy a j 0 = 0 := fun a j ↦ by simp [fy, extendEdgeY]
    have hfz_a0 : ∀ b k, fz 0 b k = 0 := fun b k ↦ by simp [fz, extendEdgeZ]
    have hfz_b0 : ∀ a k, fz a 0 k = 0 := fun a k ↦ by simp [fz, extendEdgeZ]
    have hfz_eq : ∀ a b k, extendEdgeZ n e.2.2 a b k = fz (Fin.rev a) (Fin.rev b) k :=
      fun a b k ↦ by simp [fz, Fin.rev_rev]
    have hfy_eq : ∀ a j c, extendEdgeY n e.2.1 a j c = fy (Fin.rev a) j (Fin.rev c) :=
      fun a j c ↦ by simp [fy, Fin.rev_rev]
    have hfx_eq : ∀ i b c, extendEdgeX n e.1 i b c = fx i (Fin.rev b) (Fin.rev c) :=
      fun i b c ↦ by simp [fx, Fin.rev_rev]
    have hphi_x : ∀ a (j k : Fin n),
        (fz a j.succ k - fz a j.castSucc k) - (fy a j k.succ - fy a j k.castSucc) = 0 :=
      fun a j k ↦ zero_of_zero_of_add_succ_eq_zero (fun a' ↦ (fz a' j.succ k - fz a' j.castSucc k) -
        (fy a' j k.succ - fy a' j k.castSucc)) (by simp [hfz_a0, hfy_a0]) (fun i ↦ by
        have h0 := congrFun he ((i, j, k), 0)
        rw [curl3D_apply_zero, Pi.zero_apply, mul_eq_zero,
          or_iff_right_of_imp (fun c ↦ absurd c hh2)] at h0
        simp_rw [hfz_eq, hfy_eq] at h0
        rw [sum_matA_matL_comp_rev i j (fun a' b' ↦ fz a' b' k),
          sum_matA_matL_comp_rev i k (fun a' c' ↦ fy a' j c')] at h0; linarith) a
    have hphi_y : ∀ (i : Fin n) b (k : Fin n),
        (fx i b k.succ - fx i b k.castSucc) - (fz i.succ b k - fz i.castSucc b k) = 0 :=
      fun i b k ↦ zero_of_zero_of_add_succ_eq_zero (fun b' ↦ (fx i b' k.succ - fx i b' k.castSucc) -
        (fz i.succ b' k - fz i.castSucc b' k)) (by simp [hfx_b0, hfz_b0]) (fun j ↦ by
        have h1 := congrFun he ((i, j, k), 1)
        rw [curl3D_apply_one, Pi.zero_apply, mul_eq_zero,
          or_iff_right_of_imp (fun c ↦ absurd c hh2)] at h1
        simp_rw [hfx_eq, hfz_eq] at h1
        rw [sum_matA_matL_comp_rev j k (fun b' c' ↦ fx i b' c'),
          sum_matL_matA_comp_rev i j (fun a' b' ↦ fz a' b' k)] at h1; linarith) b
    have hphi_z : ∀ (i j : Fin n) c,
        (fy i.succ j c - fy i.castSucc j c) - (fx i j.succ c - fx i j.castSucc c) = 0 :=
      fun i j c ↦ zero_of_zero_of_add_succ_eq_zero (fun c' ↦ (fy i.succ j c' - fy i.castSucc j c') -
        (fx i j.succ c' - fx i j.castSucc c')) (by simp [hfy_c0, hfx_c0]) (fun k ↦ by
        have h2 := congrFun he ((i, j, k), 2)
        rw [curl3D_apply_two, Pi.zero_apply, mul_eq_zero,
          or_iff_right_of_imp (fun c ↦ absurd c hh2)] at h2
        simp_rw [hfy_eq, hfx_eq] at h2
        rw [sum_matL_matA_comp_rev i k (fun a' c' ↦ fy a' j c'),
          sum_matL_matA_comp_rev j k (fun b' c' ↦ fx i b' c')] at h2; linarith) c
    let ψStd (a b c : Fin (n + 1)) : ℝ := ∑ i : Fin n, if (i : ℕ) < (a : ℕ) then fx i b c else 0
    have hψ_x : ∀ i b c, ψStd i.succ b c - ψStd i.castSucc b c = fx i b c := fun i b c ↦ by
      simp only [ψStd, ← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
        simp [show (k : ℕ) < i.val + 1 ↔ (k : ℕ) < i.val by omega]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hψ_y : ∀ a j c, ψStd a j.succ c - ψStd a j.castSucc c = fy a j c := fun a j c ↦ by
      simp only [ψStd, ← Finset.sum_sub_distrib]
      rw [show ∑ i : Fin n, ((if (i : ℕ) < (a : ℕ) then fx i j.succ c else 0) -
          (if (i : ℕ) < (a : ℕ) then fx i j.castSucc c else 0)) =
          ∑ i : Fin n, if (i : ℕ) < (a : ℕ) then fy i.succ j c - fy i.castSucc j c else 0
        from Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [linarith [hphi_z i j c]; ring],
        fin_prefix_diff_sum (fun a' ↦ fy a' j c) a, hfy_a0, sub_zero]
    have hψ_z : ∀ a b k, ψStd a b k.succ - ψStd a b k.castSucc = fz a b k := fun a b k ↦ by
      simp only [ψStd, ← Finset.sum_sub_distrib]
      rw [show ∑ i : Fin n, ((if (i : ℕ) < (a : ℕ) then fx i b k.succ else 0) -
          (if (i : ℕ) < (a : ℕ) then fx i b k.castSucc else 0)) =
          ∑ i : Fin n, if (i : ℕ) < (a : ℕ) then fz i.succ b k - fz i.castSucc b k else 0
        from Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [linarith [hphi_y i b k]; ring],
        fin_prefix_diff_sum (fun a' ↦ fz a' b k) a, hfz_a0, sub_zero]
    have hψ_last : ∀ b c, ψStd (Fin.last n) b c = 0 := fun b c ↦ by
      have hind : ∀ m (hm : m < n + 1), ψStd (Fin.last n) ⟨m, hm⟩ c = 0 := fun m ↦ by
        induction m with | zero => intro _; simp [ψStd, hfx_b0] | succ m ih =>
          intro hm; have hy := hψ_y (Fin.last n) ⟨m, by omega⟩ c; rw [hfy_an] at hy
          change ψStd (Fin.last n) ⟨m + 1, hm⟩ c - ψStd (Fin.last n) ⟨m, by omega⟩ c = 0 at hy
          rw [ih (by omega), sub_zero] at hy; exact hy
      exact hind b.val b.isLt
    let ψ : Potential3D n := fun q ↦
      ψStd (Fin.rev ⟨(q.1 : ℕ) + 1, by omega⟩) (Fin.rev ⟨(q.2.1 : ℕ) + 1, by omega⟩)
        (Fin.rev ⟨(q.2.2 : ℕ) + 1, by omega⟩)
    have hψ_ext : ∀ a b c, extendPotential3D n ψ (a, b, c) =
        ψStd (Fin.rev a) (Fin.rev b) (Fin.rev c) := fun a b c ↦ by
      rcases extend1D_cases n (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨a₀, rfl, _⟩
      · simp [hψ_last]
      · simp [ψStd]
      · rcases extend1D_cases n (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b₀, rfl, _⟩
        · simp [ψStd, hfx_bn]
        · simp [ψStd, hfx_b0]
        · rcases extend1D_cases n (fun _ ↦ 0) c with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨c₀, rfl, _⟩
          · simp [ψStd, hfx_cn]
          · simp [ψStd, hfx_c0]
          · simp [ψ]
    refine ⟨ψ, ?_⟩; ext ⟨j, b, c⟩
    · change ∑ a, matL n j a * extendPotential3D n ψ (a, ⟨(b : ℕ) + 1, by omega⟩,
        ⟨(c : ℕ) + 1, by omega⟩) = e.1 (j, b, c)
      simp_rw [hψ_ext]; rw [matL_mulVec_comp_rev n (fun a' ↦ ψStd a'
        (Fin.rev ⟨(b : ℕ) + 1, by omega⟩) (Fin.rev ⟨(c : ℕ) + 1, by omega⟩)) j, hψ_x]
      dsimp only [fx]; rw [Fin.rev_rev, Fin.rev_rev]; exact extendPotential2D_interior n _ b c
    · change ∑ b', matL n b b' * extendPotential3D n ψ (⟨(j : ℕ) + 1, by omega⟩, b',
        ⟨(c : ℕ) + 1, by omega⟩) = e.2.1 (j, b, c)
      simp_rw [hψ_ext]; rw [matL_mulVec_comp_rev n (fun b'' ↦ ψStd
        (Fin.rev ⟨(j : ℕ) + 1, by omega⟩) b'' (Fin.rev ⟨(c : ℕ) + 1, by omega⟩)) b, hψ_y]
      dsimp only [fy]; rw [Fin.rev_rev, Fin.rev_rev]; exact extendPotential2D_interior n _ j c
    · change ∑ c', matL n c c' * extendPotential3D n ψ (⟨(j : ℕ) + 1, by omega⟩,
        ⟨(b : ℕ) + 1, by omega⟩, c') = e.2.2 (j, b, c)
      simp_rw [hψ_ext]; rw [matL_mulVec_comp_rev n (fun c'' ↦ ψStd
        (Fin.rev ⟨(j : ℕ) + 1, by omega⟩) (Fin.rev ⟨(b : ℕ) + 1, by omega⟩) c'') c, hψ_z]
      dsimp only [fz]; rw [Fin.rev_rev, Fin.rev_rev]; exact extendPotential2D_interior n _ j b
  · rintro e ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, curl3D_comp_grad3D, LinearMap.zero_apply]

private def divHat3DMat (n : ℕ) :
    Matrix (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) ((Fin n × Fin n × Fin n) × Fin 3) ℝ :=
  Matrix.of fun p q ↦
    if q.2 = 0 then matG n p.1 q.1.1 * matM n p.2.1 q.1.2.1 * matM n p.2.2 q.1.2.2
    else if q.2 = 1 then matM n p.1 q.1.1 * matG n p.2.1 q.1.2.1 * matM n p.2.2 q.1.2.2
    else matM n p.1 q.1.1 * matM n p.2.1 q.1.2.1 * matG n p.2.2 q.1.2.2

private lemma divHat3DMat_mulVecLin (n : ℕ) : (divHat3DMat n).mulVecLin = divHat3D n := by
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [mulVecLin_apply, mulVec, dotProduct, divHat3DMat, Matrix.of_apply, divHat3D_def,
    Fintype.sum_prod_type, Fin.sum_univ_three, ↓reduceIte, h10, h20, h21]

private lemma divHat3DMat_transpose_apply (n : ℕ) (w : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → ℝ)
    (i j k : Fin n) :
    ((divHat3DMat n)ᵀ *ᵥ w) ((i, j, k), 0) =
      (w (i.succ, j.succ, k.succ) + w (i.succ, j.succ, k.castSucc) +
        w (i.succ, j.castSucc, k.succ) + w (i.succ, j.castSucc, k.castSucc)) -
      (w (i.castSucc, j.succ, k.succ) + w (i.castSucc, j.succ, k.castSucc) +
        w (i.castSucc, j.castSucc, k.succ) + w (i.castSucc, j.castSucc, k.castSucc)) ∧
    ((divHat3DMat n)ᵀ *ᵥ w) ((i, j, k), 1) =
      (w (i.succ, j.succ, k.succ) + w (i.succ, j.succ, k.castSucc) +
        w (i.castSucc, j.succ, k.succ) + w (i.castSucc, j.succ, k.castSucc)) -
      (w (i.succ, j.castSucc, k.succ) + w (i.succ, j.castSucc, k.castSucc) +
        w (i.castSucc, j.castSucc, k.succ) + w (i.castSucc, j.castSucc, k.castSucc)) ∧
    ((divHat3DMat n)ᵀ *ᵥ w) ((i, j, k), 2) =
      (w (i.succ, j.succ, k.succ) + w (i.succ, j.castSucc, k.succ) +
        w (i.castSucc, j.succ, k.succ) + w (i.castSucc, j.castSucc, k.succ)) -
      (w (i.succ, j.succ, k.castSucc) + w (i.succ, j.castSucc, k.castSucc) +
        w (i.castSucc, j.succ, k.castSucc) + w (i.castSucc, j.castSucc, k.castSucc)) := by
  have hk : ∀ (X Y Z : Fin (n + 1) → ℝ), ∑ a, ∑ b, ∑ c, X a * Y b * Z c * w (a, b, c) =
      ∑ a, X a * ∑ b, Y b * ∑ c, Z c * w (a, b, c) :=
    fun X Y Z ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [show ∑ b, ∑ c, X a * Y b * Z c * w (a, b, c) =
        ∑ b, ∑ c, X a * (Y b * (Z c * w (a, b, c))) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp only [← Finset.mul_sum]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hG3 : ∀ a b, ∑ c, matG n c k * w (a, b, c) = w (a, b, k.succ) - w (a, b, k.castSucc) :=
    fun a b ↦ matG_transpose_mulVec_apply n (fun c ↦ w (a, b, c)) k
  have hM3 : ∀ a b, ∑ c, matM n c k * w (a, b, c) = w (a, b, k.succ) + w (a, b, k.castSucc) :=
    fun a b ↦ matM_transpose_mulVec_apply n (fun c ↦ w (a, b, c)) k
  have hG2 : ∀ f : Fin (n + 1) → ℝ, ∑ b, matG n b j * f b = f j.succ - f j.castSucc :=
    fun f ↦ matG_transpose_mulVec_apply n f j
  have hM2 : ∀ f : Fin (n + 1) → ℝ, ∑ b, matM n b j * f b = f j.succ + f j.castSucc :=
    fun f ↦ matM_transpose_mulVec_apply n f j
  have hG1 : ∀ f : Fin (n + 1) → ℝ, ∑ a, matG n a i * f a = f i.succ - f i.castSucc :=
    fun f ↦ matG_transpose_mulVec_apply n f i
  have hM1 : ∀ f : Fin (n + 1) → ℝ, ∑ a, matM n a i * f a = f i.succ + f i.castSucc :=
    fun f ↦ matM_transpose_mulVec_apply n f i
  refine ⟨?_, ?_, ?_⟩
  · simp only [mulVec, dotProduct, transpose_apply, divHat3DMat, Matrix.of_apply, ↓reduceIte,
      Fintype.sum_prod_type]
    rw [hk]; simp_rw [hM3, hM2, hG1]; ring
  · simp only [mulVec, dotProduct, transpose_apply, divHat3DMat, Matrix.of_apply, h10, ↓reduceIte,
      Fintype.sum_prod_type]
    rw [hk]; simp_rw [hM3, hG2, hM1]; ring
  · simp only [mulVec, dotProduct, transpose_apply, divHat3DMat, Matrix.of_apply, h20, h21,
      ↓reduceIte, Fintype.sum_prod_type]
    rw [hk]; simp_rw [hG3, hM2, hM1]; ring

private lemma finrank_ker_divHat3DMat_transpose_le {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat3DMat n)ᵀ.mulVecLin) ≤ 3 * n + 2 := by
  have hn1 : 1 < n + 1 := by omega
  let proj : LinearMap.ker (divHat3DMat n)ᵀ.mulVecLin →ₗ[ℝ]
      (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    { toFun := fun w ↦ (fun a ↦ w.1 (a, 0, 0), fun b ↦ w.1 (0, b.succ, 0),
        fun c ↦ w.1 (0, 0, c.succ), w.1 (⟨1, hn1⟩, ⟨1, hn1⟩, ⟨1, hn1⟩))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨w, hw⟩ h0
    rw [LinearMap.mem_ker] at hw h0
    have hax : ∀ a (ha : a < n + 1), w (⟨a, ha⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) = 0 :=
      fun a ha ↦ congrFun (congrArg Prod.fst h0) ⟨a, ha⟩
    have hay : ∀ b (hb : b < n), w (⟨0, by omega⟩, ⟨b + 1, by omega⟩, ⟨0, by omega⟩) = 0 :=
      fun b hb ↦ congrFun (congrArg (fun p ↦ p.2.1) h0) ⟨b, hb⟩
    have haz : ∀ c (hc : c < n), w (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨c + 1, by omega⟩) = 0 :=
      fun c hc ↦ congrFun (congrArg (fun p ↦ p.2.2.1) h0) ⟨c, hc⟩
    have hw111 : w (⟨1, hn1⟩, ⟨1, hn1⟩, ⟨1, hn1⟩) = 0 := congrArg (fun p ↦ p.2.2.2) h0
    have hcell : ∀ i j k (hi : i < n) (hj : j < n) (hk : k < n),
        let c000 := w (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
        let c100 := w (⟨i + 1, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
        let c010 := w (⟨i, by omega⟩, ⟨j + 1, by omega⟩, ⟨k, by omega⟩)
        let c001 := w (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k + 1, by omega⟩)
        let c110 := w (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩, ⟨k, by omega⟩)
        let c101 := w (⟨i + 1, by omega⟩, ⟨j, by omega⟩, ⟨k + 1, by omega⟩)
        let c011 := w (⟨i, by omega⟩, ⟨j + 1, by omega⟩, ⟨k + 1, by omega⟩)
        let c111 := w (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩, ⟨k + 1, by omega⟩)
        c111 + c110 = c001 + c000 ∧ c111 + c101 = c010 + c000 ∧ c111 + c011 = c100 + c000 ∧
          c101 + c100 = c011 + c010 ∧ c110 + c100 = c011 + c001 ∧ c110 + c010 = c101 + c001 := by
      intro i j k hi hj hk
      obtain ⟨e0, e1, e2⟩ := divHat3DMat_transpose_apply n w ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
      have h0' : ((divHat3DMat n)ᵀ *ᵥ w) ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 0) = 0 :=
        congrFun hw ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 0)
      have h1' : ((divHat3DMat n)ᵀ *ᵥ w) ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 1) = 0 :=
        congrFun hw ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 1)
      have h2' : ((divHat3DMat n)ᵀ *ᵥ w) ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 2) = 0 :=
        congrFun hw ((⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), 2)
      rw [e0] at h0'; rw [e1] at h1'; rw [e2] at h2'
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h0' h1' h2'
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hcube : w (⟨0, by omega⟩, ⟨1, hn1⟩, ⟨1, hn1⟩) = 0 ∧
        w (⟨1, hn1⟩, ⟨0, by omega⟩, ⟨1, hn1⟩) = 0 ∧ w (⟨1, hn1⟩, ⟨1, hn1⟩, ⟨0, by omega⟩) = 0 := by
      obtain ⟨c1, c2, c3, _, _, _⟩ := hcell 0 0 0 hn hn hn
      refine ⟨by linarith [hax 1 hn1, hax 0 (by omega), hw111],
        by linarith [hay 0 hn, hax 0 (by omega), hw111],
        by linarith [haz 0 hn, hax 0 (by omega), hw111]⟩
    have hstep1 : ∀ a (ha : a < n + 1) b (hb : b ≤ 1) c (hc : c ≤ 1),
        w (⟨a, ha⟩, ⟨b, by omega⟩, ⟨c, by omega⟩) = 0 := fun a ↦ by
      induction a with
      | zero => intro _ b hb c hc; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;>
          [exact hax 0 _; exact haz 0 hn; exact hay 0 hn; exact hcube.1]
      | succ a ih =>
        intro ha b hb c hc
        obtain ⟨c1, _, _, c4, c5, _⟩ := hcell a 0 0 (by omega) hn hn
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
        · exact hax (a + 1) ha
        · linarith [ih (by omega) 0 (by omega) 1 (by omega),
            ih (by omega) 1 (by omega) 0 (by omega), ih (by omega) 1 (by omega) 1 (by omega),
            hax (a + 1) ha]
        · linarith [ih (by omega) 0 (by omega) 1 (by omega),
            ih (by omega) 1 (by omega) 1 (by omega), hax (a + 1) ha]
        · linarith [ih (by omega) 0 (by omega) 0 (by omega),
            ih (by omega) 0 (by omega) 1 (by omega), ih (by omega) 1 (by omega) 0 (by omega),
            ih (by omega) 1 (by omega) 1 (by omega), hax (a + 1) ha]
    have hstep2 : ∀ b (hb : b < n + 1) a (ha : a < n + 1) c (hc : c ≤ 1),
        w (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, by omega⟩) = 0 := fun b ↦ by
      induction b with
      | zero => intro _ a ha c hc; exact hstep1 a ha 0 (by omega) c hc
      | succ b ih =>
        intro hb a ha c hc
        have h0c : ∀ c' (hc' : c' ≤ 1), w (⟨0, by omega⟩, ⟨b + 1, hb⟩, ⟨c', by omega⟩) = 0 :=
          fun c' hc' ↦ by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with rfl | rfl
            · exact hay b (by omega)
            · obtain ⟨_, _, _, c4, _, _⟩ := hcell 0 b 0 hn (by omega) hn
              linarith [ih (by omega) 1 hn1 0 (by omega), ih (by omega) 1 hn1 1 (by omega),
                hay b (by omega)]
        have ha_ind : ∀ a' (ha' : a' < n + 1) c' (hc' : c' ≤ 1),
            w (⟨a', ha'⟩, ⟨b + 1, hb⟩, ⟨c', by omega⟩) = 0 := fun a' ↦ by
          induction a' with | zero => exact fun _ ↦ h0c | succ a' iha =>
            intro ha' c' hc'
            obtain ⟨c1, _, _, _, _, c6⟩ := hcell a' b 0 (by omega) (by omega) hn
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with rfl | rfl
            · linarith [ih (by omega) a' (by omega) 1 (by omega),
                ih (by omega) (a' + 1) ha' 1 (by omega), iha (by omega) 0 (by omega)]
            · linarith [ih (by omega) a' (by omega) 0 (by omega),
                ih (by omega) a' (by omega) 1 (by omega), ih (by omega) (a' + 1) ha' 1 (by omega),
                iha (by omega) 0 (by omega)]
        exact ha_ind a ha c hc
    have hstep3 : ∀ c (hc : c < n + 1) a (ha : a < n + 1) b (hb : b < n + 1),
        w (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩) = 0 := fun c ↦ by
      induction c with
      | zero => intro _ a ha b hb; exact hstep2 b hb a ha 0 (by omega)
      | succ c ih =>
        intro hc
        have hb0 : ∀ a (ha : a < n + 1), w (⟨a, ha⟩, ⟨0, by omega⟩, ⟨c + 1, hc⟩) = 0 := fun a ↦ by
          induction a with | zero => intro _; exact haz c (by omega) | succ a iha =>
            intro ha; obtain ⟨_, _, _, _, _, c6⟩ := hcell a 0 c (by omega) hn (by omega)
            linarith [ih (by omega) (a + 1) ha 1 hn1, ih (by omega) a (by omega) 1 hn1,
              iha (by omega)]
        have hba : ∀ b (hb : b < n + 1) a (ha : a < n + 1),
            w (⟨a, ha⟩, ⟨b, hb⟩, ⟨c + 1, hc⟩) = 0 := fun b ↦ by
          induction b with | zero => exact fun _ a ha ↦ hb0 a ha | succ b ihb =>
            intro hb a ha; cases a with
            | zero => obtain ⟨_, _, _, _, c5, _⟩ := hcell 0 b c hn (by omega) (by omega)
                      linarith [ih (by omega) 1 hn1 (b + 1) hb, ih (by omega) 1 hn1 b (by omega),
                        ihb (by omega) 0 (by omega)]
            | succ a => obtain ⟨c1, _, _, _, _, _⟩ := hcell a b c (by omega) (by omega) (by omega)
                        linarith [ih (by omega) (a + 1) ha (b + 1) hb,
                          ih (by omega) a (by omega) b (by omega), ihb (by omega) a (by omega)]
        intro a ha b hb; exact hba b hb a ha
    ext ⟨a, b, c⟩; exact hstep3 c.val c.isLt a.val a.isLt b.val b.isLt
  calc
    Module.finrank ℝ (LinearMap.ker (divHat3DMat n)ᵀ.mulVecLin) ≤
        Module.finrank ℝ ((Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = 3 * n + 2 := by
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, finrank_self]; ring

/-- For `1 ≤ n`, the kernel of `divHat3D n` has dimension `2 * n^3 + 1 - 3 * n^2`. -/
theorem finrank_ker_divHat3D {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat3D n)) = 2 * n ^ 3 + 1 - 3 * n ^ 2 := by
  have hle_curl : LinearMap.range (curl3D n 1) ≤ LinearMap.ker (divHat3D n) := by
    rintro v ⟨e, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, divHat3D_comp_curl3D, LinearMap.zero_apply]
  have hdim_curl : Module.finrank ℝ (LinearMap.range (curl3D n 1)) = (n - 1) ^ 2 * (2 * n + 1) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (curl3D n 1)
    rw [ker_curl3D_eq_range_grad3D n one_ne_zero,
      LinearMap.finrank_range_of_inj (grad3D_injective n)] at hrk
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrk
    cases n with | zero => omega | succ k =>
      simp only [Nat.add_sub_cancel] at hrk ⊢
      have heq : (k + 1) * (k * k) + (k * ((k + 1) * k) + k * (k * (k + 1))) =
          k * (k * k) + k ^ 2 * (2 * (k + 1) + 1) := by ring
      omega
  have hlower : (n - 1) ^ 2 * (2 * n + 1) ≤ Module.finrank ℝ (LinearMap.ker (divHat3D n)) := by
    rw [← hdim_curl]; exact Submodule.finrank_mono hle_curl
  have hrk := LinearMap.finrank_range_add_finrank_ker (divHat3D n)
  have hrkAdj := LinearMap.finrank_range_add_finrank_ker (divHat3DMat n)ᵀ.mulVecLin
  have htr : Module.finrank ℝ (LinearMap.range (divHat3D n)) =
      Module.finrank ℝ (LinearMap.range (divHat3DMat n)ᵀ.mulVecLin) := by
    rw [← divHat3DMat_mulVecLin]; exact (Matrix.rank_transpose (divHat3DMat n)).symm
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrk hrkAdj
  have hAdj := finrank_ker_divHat3DMat_transpose_le hn
  rw [finrank_sub_three_sq_add_one hn]
  cases n with | zero => omega | succ k =>
    simp only [Nat.add_sub_cancel] at hlower ⊢
    have heq : (k + 1) * ((k + 1) * (k + 1)) * 3 + (3 * (k + 1) + 2) =
        (k + 1 + 1) * ((k + 1 + 1) * (k + 1 + 1)) + k ^ 2 * (2 * (k + 1) + 1) := by ring
    omega

/-- Factored form of `finrank_ker_divHat3D` valid for all `1 ≤ n`. -/
theorem finrank_ker_divHat3D_eq_factored {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat3D n)) = (n - 1) ^ 2 * (2 * n + 1) :=
  (finrank_ker_divHat3D hn).trans (finrank_sub_three_sq_add_one hn)

/-- For `2 ≤ n`, the kernel of `divHat3D n` has dimension `2 * n^3 - 3 * n^2 + 1`. -/
theorem finrank_ker_divHat3D_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat3D n)) = 2 * n ^ 3 - 3 * n ^ 2 + 1 := by
  have hle : 3 * n ^ 2 ≤ 2 * n ^ 3 := by nlinarith
  rw [finrank_ker_divHat3D (by omega)]; omega

/-- Exactness `range(curl3D n h) = ker(divHat3D n)` in three dimensions for `1 ≤ n` and `h ≠ 0`. -/
theorem range_curl3D_eq_ker_divHat3D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : h ≠ 0) :
    LinearMap.range (curl3D n h) = LinearMap.ker (divHat3D n) := by
  have hle : LinearMap.range (curl3D n h) ≤ LinearMap.ker (divHat3D n) := by
    rintro v ⟨e, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, divHat3D_comp_curl3D, LinearMap.zero_apply]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hrk := LinearMap.finrank_range_add_finrank_ker (curl3D n h)
  rw [ker_curl3D_eq_range_grad3D n hh, LinearMap.finrank_range_of_inj (grad3D_injective n)] at hrk
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrk
  rw [finrank_ker_divHat3D_eq_factored hn]
  cases n with | zero => omega | succ k =>
    simp only [Nat.add_sub_cancel] at hrk ⊢
    have heq : (k + 1) * (k * k) + (k * ((k + 1) * k) + k * (k * (k + 1))) =
        k * (k * k) + k ^ 2 * (2 * (k + 1) + 1) := by ring
    omega


end Papers.arxiv_2609_38871
