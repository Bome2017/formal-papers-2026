module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony A. Ruffa and Bourama Toni,
   "A Finitely Generated Module Representation of the Bickley-Naylor Functions",
   arXiv:2606.26415v1, https://arxiv.org/abs/2606.26415v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Papers.arxiv_2606_26415.Defs

/-!
# Polynomial Module of Functions on `(0, ∞)` and Bickley–Naylor Recurrence

Algebraic `ℝ[X]`-module structure on real-valued functions over `ℝ⁺ = (0, ∞)` where a polynomial
`p ∈ ℝ[X]` acts by pointwise multiplication `(p • f)(x) = p(x) f(x)` via `Module.AEval`, together
with the module-level three-term recurrence, three-step submodule closure principle, and rapid-decay
obstruction `1 ∉ Span_{ℝ[X]}({Ki_n : n ≥ 0})` from Anthony A. Ruffa and Bourama Toni, *A Finitely
Generated Module Representation of the Bickley-Naylor Functions* (`arXiv:2606.26415v1`,
`sn-article.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2606_26415`.

* `PosRealFunModule`, `toPosRealFunModule`, `evalPosReal`, `PosRealFunModule.ext`,
  `evalPosReal_zero`, `evalPosReal_add`, `evalPosReal_sub`, `evalPosReal_neg`,
  `evalPosReal_smul_real`, `evalPosReal_smul_poly`, `evalPosReal_toPosRealFunModule`,
  `toPosRealFunModule_mul_id`, `toPosRealFunModule_poly_mul`: canonical `ℝ[X]`-module of functions
  `(0, ∞) → ℝ` with pointwise polynomial multiplication and evaluation API.
* `genOne`, `genBesselK0`, `genBesselK1`, `bickleyNaylorElem`, `bickleyNaylorElem_zero`,
  `add_two_smul_bickleyNaylorElem_add_three`, `natCast_smul_bickleyNaylorElem_succ`,
  `bickleyNaylorElem_mem_of_base`: module elements for `1`, `K_0`, `K_1`, and `Ki_n`, the
  `ℝ[X]`-module three-term recurrence, and the three-step `ℝ[X]`-submodule inductive closure
  criterion from `{Ki_0, Ki_1, Ki_2}`.
* `two_mul_bickleyNaylor_three_ne_missing_x`, `two_mul_bickleyNaylor_three_two_ne_missing_x`,
  `two_smul_bickleyNaylorElem_three_ne_missing_x`: pointwise and module-level non-equalities at
  `n = 2` witnessing that the factor `x` before `Ki_{n - 2}` in the recurrence cannot be omitted.
* `evalPosRealAt`, `tendsto_evalPosRealAt_poly_smul_bickleyNaylor_atTop`,
  `tendsto_evalPosRealAt_atTop_of_mem_span_bickleyNaylor`, `genOne_notMem_span_bickleyNaylorElem`,
  `genOne_notMem_range_bickleyNaylorElem`: decay at infinity of every `ℝ[X]`-linear combination of
  `{Ki_n : n ∈ ℕ}` and proof that the constant function `1` lies outside both
  `Set.range bickleyNaylorElem` and its `ℝ[X]`-span.

## Source correspondence

* `sn-article.tex` (`arXiv:2606.26415v1`):
  - Section 1, Eq. (3) (`lines 103–109`) and Section 2 (`lines 320–353`, `ℝ[x]`-module action and
    inductive step of Theorem 2): `PosRealFunModule`, `toPosRealFunModule`, `evalPosReal`,
    `genOne`, `genBesselK0`, `genBesselK1`, `bickleyNaylorElem`, `bickleyNaylorElem_zero`,
    `add_two_smul_bickleyNaylorElem_add_three`, `natCast_smul_bickleyNaylorElem_succ`,
    `bickleyNaylorElem_mem_of_base`.
  - Section 2 (`lines 354–355`) and Section 3 (`lines 357–366`, strict inclusion and asymptotic
    decay of `Span_{ℝ[x]}({Ki_n})` vs. `1`): `evalPosRealAt`,
    `tendsto_evalPosRealAt_poly_smul_bickleyNaylor_atTop`,
    `tendsto_evalPosRealAt_atTop_of_mem_span_bickleyNaylor`,
    `genOne_notMem_span_bickleyNaylorElem`, `genOne_notMem_range_bickleyNaylorElem`.
-/

public section

noncomputable section

open Polynomial Set Filter Real
open scoped Topology

namespace Papers.arxiv_2606_26415

/-! ### Canonical `ℝ[X]`-module `PosRealFunModule` of functions on `(0, ∞)` -/

/-- The canonical `ℝ[X]`-module of real-valued functions on `ℝ⁺ = Ioi (0 : ℝ)`, where a polynomial
`p : ℝ[X]` acts by pointwise multiplication `(p • g)(x) = p.eval x * g(x)` via `Module.AEval`
associated to the coordinate inclusion `Subtype.val : Ioi (0 : ℝ) → ℝ`. -/
abbrev PosRealFunModule : Type :=
  Module.AEval ℝ (Ioi (0 : ℝ) → ℝ) (Subtype.val : Ioi (0 : ℝ) → ℝ)

/-- `ℝ`-linear restriction map sending a function `f : ℝ → ℝ` to its class in `PosRealFunModule`
on `(0, ∞)`. -/
def toPosRealFunModule : (ℝ → ℝ) →ₗ[ℝ] PosRealFunModule where
  toFun f := Module.AEval.of ℝ (Ioi (0 : ℝ) → ℝ) Subtype.val (fun x ↦ f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolds `toPosRealFunModule` on `f : ℝ → ℝ`. -/
theorem toPosRealFunModule_apply (f : ℝ → ℝ) :
    toPosRealFunModule f = Module.AEval.of ℝ (Ioi (0 : ℝ) → ℝ) Subtype.val (fun x ↦ f x) := by
  rfl

/-- Pointwise evaluation of `g : PosRealFunModule` at `x : Ioi (0 : ℝ)`. -/
def evalPosReal (g : PosRealFunModule) (x : Ioi (0 : ℝ)) : ℝ :=
  (Module.AEval.of ℝ (Ioi (0 : ℝ) → ℝ) Subtype.val).symm g x

/-- Unfolds `evalPosReal` via `(Module.AEval.of ...).symm`. -/
theorem evalPosReal_def (g : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal g x = (Module.AEval.of ℝ (Ioi (0 : ℝ) → ℝ) Subtype.val).symm g x := by
  rfl

/-- Extensionality for `PosRealFunModule`: two elements coincide if their evaluations agree at
every `x > 0`. -/
@[ext]
theorem PosRealFunModule.ext {f g : PosRealFunModule}
    (h : ∀ x : ℝ, (hx : 0 < x) → evalPosReal f ⟨x, hx⟩ = evalPosReal g ⟨x, hx⟩) : f = g := by
  apply (Module.AEval.of ℝ (Ioi (0 : ℝ) → ℝ) Subtype.val).symm.injective
  ext ⟨x, hx⟩
  exact h x hx

/-- Evaluation of `0 : PosRealFunModule` at `x ∈ (0, ∞)`. -/
@[simp, grind =]
theorem evalPosReal_zero (x : Ioi (0 : ℝ)) : evalPosReal 0 x = 0 := by
  rw [evalPosReal_def, map_zero, Pi.zero_apply]

/-- Evaluation of `f + g` in `PosRealFunModule` at `x ∈ (0, ∞)`. -/
@[simp, grind =]
theorem evalPosReal_add (f g : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal (f + g) x = evalPosReal f x + evalPosReal g x := by
  rw [evalPosReal_def, evalPosReal_def, evalPosReal_def, map_add, Pi.add_apply]

/-- Evaluation of `f - g` in `PosRealFunModule` at `x ∈ (0, ∞)`. -/
@[simp, grind =]
theorem evalPosReal_sub (f g : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal (f - g) x = evalPosReal f x - evalPosReal g x := by
  rw [evalPosReal_def, evalPosReal_def, evalPosReal_def, map_sub, Pi.sub_apply]

/-- Evaluation of `-f` in `PosRealFunModule` at `x ∈ (0, ∞)`. -/
@[simp, grind =]
theorem evalPosReal_neg (f : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal (-f) x = -evalPosReal f x := by
  rw [evalPosReal_def, evalPosReal_def, map_neg, Pi.neg_apply]

/-- Evaluation of real scalar multiplication `c • f` (`c : ℝ`) at `x ∈ (0, ∞)`. -/
@[simp, grind =]
theorem evalPosReal_smul_real (c : ℝ) (f : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal (c • f) x = c * evalPosReal f x := by
  rw [evalPosReal_def, evalPosReal_def, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Evaluation of polynomial scalar multiplication `p • f` (`p : ℝ[X]`) at `x ∈ (0, ∞)`:
`evalPosReal (p • f) x = p.eval (x : ℝ) * evalPosReal f x`. -/
@[simp, grind =]
theorem evalPosReal_smul_poly (p : ℝ[X]) (f : PosRealFunModule) (x : Ioi (0 : ℝ)) :
    evalPosReal (p • f) x = p.eval (x : ℝ) * evalPosReal f x := by
  rw [evalPosReal_def, evalPosReal_def, Module.AEval.of_symm_smul, smul_eq_mul, Pi.mul_apply]
  congr 1
  have h := aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : Ioi (0 : ℝ) ↦ ℝ) x)
    (Subtype.val : Ioi (0 : ℝ) → ℝ) p
  rw [Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at h
  rw [← h, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]

/-- Evaluation of `toPosRealFunModule f` at `x ∈ (0, ∞)` recovers `f x`. -/
@[simp, grind =]
theorem evalPosReal_toPosRealFunModule (f : ℝ → ℝ) (x : Ioi (0 : ℝ)) :
    evalPosReal (toPosRealFunModule f) x = f x := by
  rw [evalPosReal_def, toPosRealFunModule_apply, LinearEquiv.symm_apply_apply]

/-- Pointwise multiplication by `x` corresponds to `(X : ℝ[X]) • ·` in `PosRealFunModule`. -/
theorem toPosRealFunModule_mul_id (f : ℝ → ℝ) :
    toPosRealFunModule (fun x ↦ x * f x) = (X : ℝ[X]) • toPosRealFunModule f := by
  ext x hx; simp

/-- Pointwise multiplication by `p.eval x` (`p : ℝ[X]`) corresponds to `p • ·` in
`PosRealFunModule`. -/
theorem toPosRealFunModule_poly_mul (p : ℝ[X]) (f : ℝ → ℝ) :
    toPosRealFunModule (fun x ↦ p.eval x * f x) = p • toPosRealFunModule f := by
  ext x hx; simp

/-! ### Module elements for `1`, `K_0`, `K_1`, `Ki_n`, recurrence, and three-step closure -/

/-- The constant function `1` on `(0, ∞)` as an element of `PosRealFunModule`. -/
def genOne : PosRealFunModule := toPosRealFunModule 1

/-- Unfolds `genOne` to `toPosRealFunModule 1`. -/
theorem genOne_def : genOne = toPosRealFunModule 1 := by rfl

/-- Evaluation of `genOne` at `x ∈ (0, ∞)` equals `1`. -/
@[simp, grind =]
theorem evalPosReal_genOne (x : Ioi (0 : ℝ)) : evalPosReal genOne x = 1 := by
  rw [genOne_def, evalPosReal_toPosRealFunModule, Pi.one_apply]

/-- Macdonald's modified Bessel function `K_0` on `(0, ∞)` as an element of `PosRealFunModule`. -/
def genBesselK0 : PosRealFunModule := toPosRealFunModule (besselK 0)

/-- Unfolds `genBesselK0` to `toPosRealFunModule (besselK 0)`. -/
theorem genBesselK0_def : genBesselK0 = toPosRealFunModule (besselK 0) := by rfl

/-- Evaluation of `genBesselK0` at `x ∈ (0, ∞)` equals `besselK 0 x`. -/
@[simp, grind =]
theorem evalPosReal_genBesselK0 (x : Ioi (0 : ℝ)) : evalPosReal genBesselK0 x = besselK 0 x := by
  rw [genBesselK0_def, evalPosReal_toPosRealFunModule]

/-- Macdonald's modified Bessel function `K_1` on `(0, ∞)` as an element of `PosRealFunModule`. -/
def genBesselK1 : PosRealFunModule := toPosRealFunModule (besselK 1)

/-- Unfolds `genBesselK1` to `toPosRealFunModule (besselK 1)`. -/
theorem genBesselK1_def : genBesselK1 = toPosRealFunModule (besselK 1) := by rfl

/-- Evaluation of `genBesselK1` at `x ∈ (0, ∞)` equals `besselK 1 x`. -/
@[simp, grind =]
theorem evalPosReal_genBesselK1 (x : Ioi (0 : ℝ)) : evalPosReal genBesselK1 x = besselK 1 x := by
  rw [genBesselK1_def, evalPosReal_toPosRealFunModule]

/-- The `n`th Bickley–Naylor function `Ki_n` on `(0, ∞)` as an element of `PosRealFunModule`. -/
def bickleyNaylorElem (n : ℕ) : PosRealFunModule := toPosRealFunModule (bickleyNaylor n)

/-- Unfolds `bickleyNaylorElem n` to `toPosRealFunModule (bickleyNaylor n)`. -/
theorem bickleyNaylorElem_def (n : ℕ) :
    bickleyNaylorElem n = toPosRealFunModule (bickleyNaylor n) := by rfl

/-- Evaluation of `bickleyNaylorElem n` at `x ∈ (0, ∞)` equals `bickleyNaylor n x`. -/
@[simp, grind =]
theorem evalPosReal_bickleyNaylorElem (n : ℕ) (x : Ioi (0 : ℝ)) :
    evalPosReal (bickleyNaylorElem n) x = bickleyNaylor n x := by
  rw [bickleyNaylorElem_def, evalPosReal_toPosRealFunModule]

/-- Zero-order identity `Ki_0 = K_0` in `PosRealFunModule`. -/
@[simp, grind =]
theorem bickleyNaylorElem_zero : bickleyNaylorElem 0 = genBesselK0 := by ext x hx; simp

/-- Shifted-index three-term recurrence in `PosRealFunModule`: for every `k : ℕ`,
`(k + 2) • Ki_{k + 3} = -X • Ki_{k + 2} + (k + 1) • Ki_{k + 1} + X • Ki_k`. -/
theorem add_two_smul_bickleyNaylorElem_add_three (k : ℕ) :
    ((k : ℝ) + 2) • bickleyNaylorElem (k + 3) =
      -(X : ℝ[X]) • bickleyNaylorElem (k + 2) + ((k : ℝ) + 1) • bickleyNaylorElem (k + 1) +
        (X : ℝ[X]) • bickleyNaylorElem k := by
  ext x hx
  simp only [evalPosReal_smul_real, evalPosReal_bickleyNaylorElem, evalPosReal_add,
    evalPosReal_smul_poly, eval_neg, eval_X]
  exact add_two_mul_bickleyNaylor_add_three k hx

/-- Three-term recurrence in `PosRealFunModule` for `2 ≤ n`:
`n • Ki_{n + 1} = -X • Ki_n + (n - 1) • Ki_{n - 1} + X • Ki_{n - 2}`. -/
theorem natCast_smul_bickleyNaylorElem_succ {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) • bickleyNaylorElem (n + 1) =
      -(X : ℝ[X]) • bickleyNaylorElem n + ((n : ℝ) - 1) • bickleyNaylorElem (n - 1) +
        (X : ℝ[X]) • bickleyNaylorElem (n - 2) := by
  ext x hx
  simp only [evalPosReal_smul_real, evalPosReal_bickleyNaylorElem, evalPosReal_add,
    evalPosReal_smul_poly, eval_neg, eval_X]
  exact mul_bickleyNaylor_succ hn hx

/-- **Three-step `ℝ[X]`-submodule closure principle** for Bickley–Naylor elements: any
`ℝ[X]`-submodule `M` of `PosRealFunModule` containing `Ki_0`, `Ki_1`, and `Ki_2` contains `Ki_n`
for all `n : ℕ`. -/
theorem bickleyNaylorElem_mem_of_base (M : Submodule ℝ[X] PosRealFunModule)
    (h0 : bickleyNaylorElem 0 ∈ M) (h1 : bickleyNaylorElem 1 ∈ M)
    (h2 : bickleyNaylorElem 2 ∈ M) (n : ℕ) : bickleyNaylorElem n ∈ M := by
  suffices htriple : ∀ k : ℕ, bickleyNaylorElem k ∈ M ∧ bickleyNaylorElem (k + 1) ∈ M ∧
      bickleyNaylorElem (k + 2) ∈ M from (htriple n).1
  intro k
  induction k with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    refine ⟨ih1, ih2, ?_⟩
    have hsum : ((k : ℝ) + 2) • bickleyNaylorElem (k + 3) ∈ M := by
      rw [add_two_smul_bickleyNaylorElem_add_three k]
      exact M.add_mem (M.add_mem (M.smul_mem (-X) ih2)
        (M.smul_of_tower_mem ((k : ℝ) + 1) ih1)) (M.smul_mem X ih0)
    have hinv := M.smul_of_tower_mem (((k : ℝ) + 2)⁻¹) hsum
    rwa [inv_smul_smul₀ (by positivity : (k : ℝ) + 2 ≠ 0)] at hinv

/-! ### Non-equality witness when `x` is omitted before `Ki_{n - 2}` -/

/-- For every `x > 0` with `x ≠ 1`, omitting the factor `x` before `Ki_0(x)` in the `n = 2`
recurrence fails: `2 * Ki_3(x) ≠ -x * Ki_2(x) + Ki_1(x) + Ki_0(x)`, since their difference is
`(x - 1) * K_0(x) ≠ 0`. -/
theorem two_mul_bickleyNaylor_three_ne_missing_x {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    2 * bickleyNaylor 3 x ≠ -x * bickleyNaylor 2 x + bickleyNaylor 1 x + bickleyNaylor 0 x := by
  intro heq
  have hrec := add_two_mul_bickleyNaylor_add_three 0 hx
  simp only [Nat.cast_zero, zero_add, one_mul, bickleyNaylor_zero] at hrec heq
  have hdiff : (x - 1) * besselK 0 x = 0 := by linarith
  exact mul_ne_zero (sub_ne_zero.mpr hx1) (besselK_pos 0 hx).ne' hdiff

/-- Concrete evaluation at `x = 2` witnessing `2 * Ki_3(2) ≠ -2 * Ki_2(2) + Ki_1(2) + Ki_0(2)`. -/
theorem two_mul_bickleyNaylor_three_two_ne_missing_x :
    2 * bickleyNaylor 3 2 ≠ -(2 : ℝ) * bickleyNaylor 2 2 + bickleyNaylor 1 2 + bickleyNaylor 0 2 :=
  two_mul_bickleyNaylor_three_ne_missing_x zero_lt_two (by norm_num)

/-- Module-level witness that `(2 : ℝ) • Ki_3` is distinct from `-X • Ki_2 + Ki_1 + Ki_0` in
`PosRealFunModule` when the polynomial factor `X` on `Ki_0` is omitted. -/
theorem two_smul_bickleyNaylorElem_three_ne_missing_x :
    (2 : ℝ) • bickleyNaylorElem 3 ≠
      -(X : ℝ[X]) • bickleyNaylorElem 2 + bickleyNaylorElem 1 + bickleyNaylorElem 0 := by
  intro heq
  have h2 := congrArg (fun g ↦ evalPosReal g ⟨2, zero_lt_two⟩) heq
  simp only [evalPosReal_smul_real, evalPosReal_bickleyNaylorElem, evalPosReal_add,
    evalPosReal_smul_poly, eval_neg, eval_X] at h2
  exact two_mul_bickleyNaylor_three_two_ne_missing_x h2

/-! ### Asymptotic decay of the `ℝ[X]`-span of `{Ki_n}` and non-membership of `1` -/

/-- Totalized evaluation of `g : PosRealFunModule` at `x : ℝ`, equal to `evalPosReal g ⟨x, hx⟩` for
`0 < x` and `0` for `x ≤ 0`. -/
def evalPosRealAt (g : PosRealFunModule) (x : ℝ) : ℝ :=
  if hx : 0 < x then evalPosReal g ⟨x, hx⟩ else 0

/-- Unfolds `evalPosRealAt`. -/
theorem evalPosRealAt_def (g : PosRealFunModule) (x : ℝ) :
    evalPosRealAt g x = if hx : 0 < x then evalPosReal g ⟨x, hx⟩ else 0 := by rfl

/-- On `(0, ∞)`, `evalPosRealAt g x` agrees with `evalPosReal g ⟨x, hx⟩`. -/
@[simp, grind =]
theorem evalPosRealAt_of_pos (g : PosRealFunModule) {x : ℝ} (hx : 0 < x) :
    evalPosRealAt g x = evalPosReal g ⟨x, hx⟩ := by
  simp [evalPosRealAt_def, hx]

/-- Evaluation of `0 : PosRealFunModule` via `evalPosRealAt` vanishes everywhere on `ℝ`. -/
@[simp, grind =]
theorem evalPosRealAt_zero (x : ℝ) : evalPosRealAt 0 x = 0 := by
  rw [evalPosRealAt_def]; split_ifs <;> simp

/-- `evalPosRealAt` is additive on all of `ℝ`. -/
@[simp, grind =]
theorem evalPosRealAt_add (f g : PosRealFunModule) (x : ℝ) :
    evalPosRealAt (f + g) x = evalPosRealAt f x + evalPosRealAt g x := by
  rw [evalPosRealAt_def, evalPosRealAt_def, evalPosRealAt_def]; split_ifs <;> simp

/-- `evalPosRealAt` intertwines `p • ·` (`p : ℝ[X]`) with multiplication by `p.eval x` on `ℝ`. -/
@[simp, grind =]
theorem evalPosRealAt_smul_poly (p : ℝ[X]) (f : PosRealFunModule) (x : ℝ) :
    evalPosRealAt (p • f) x = p.eval x * evalPosRealAt f x := by
  rw [evalPosRealAt_def, evalPosRealAt_def]; split_ifs <;> simp

/-- Every polynomial multiple `p • Ki_n` (`p : ℝ[X]`, `n : ℕ`) decays to `0` as `x → ∞`. -/
theorem tendsto_evalPosRealAt_poly_smul_bickleyNaylor_atTop (p : ℝ[X]) (n : ℕ) :
    Tendsto (evalPosRealAt (p • bickleyNaylorElem n)) atTop (𝓝 0) := by
  refine Polynomial.induction_on' p (fun q₁ q₂ h₁ h₂ ↦ ?_) (fun k a ↦ ?_)
  · have hsum := h₁.add h₂; rw [add_zero] at hsum
    exact hsum.congr fun x ↦ by rw [add_smul, evalPosRealAt_add]
  · have hlim : Tendsto (fun x : ℝ ↦ a * (x ^ k * bickleyNaylor n x)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_bickleyNaylor_atTop k n).const_mul a
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [evalPosRealAt_of_pos _ hx, evalPosReal_smul_poly, evalPosReal_bickleyNaylorElem,
      eval_monomial, mul_assoc]

/-- Every element `g` in the `ℝ[X]`-submodule spanned by `{Ki_n : n ∈ ℕ}` decays to `0` as
`x → ∞`. -/
theorem tendsto_evalPosRealAt_atTop_of_mem_span_bickleyNaylor {g : PosRealFunModule}
    (hg : g ∈ Submodule.span ℝ[X] (Set.range bickleyNaylorElem)) :
    Tendsto (evalPosRealAt g) atTop (𝓝 0) := by
  suffices hstrong : ∀ q : ℝ[X], Tendsto (evalPosRealAt (q • g)) atTop (𝓝 0) by
    simpa only [one_smul] using hstrong 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, rfl⟩ q; exact tendsto_evalPosRealAt_poly_smul_bickleyNaylor_atTop q n
  · intro q
    rw [smul_zero]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun x ↦ (evalPosRealAt_zero x).symm
  · intro f₁ f₂ _ _ hf₁ hf₂ q
    have hsum := (hf₁ q).add (hf₂ q); rw [add_zero] at hsum
    exact hsum.congr fun x ↦ by rw [smul_add, evalPosRealAt_add]
  · intro p f _ hf q; rw [← mul_smul]; exact hf (q * p)

/-- The constant function `1` (`genOne`) does not belong to the `ℝ[X]`-span of the
Bickley–Naylor family `{Ki_n : n ∈ ℕ}`, because every element of that span decays to `0` at `∞`. -/
theorem genOne_notMem_span_bickleyNaylorElem :
    genOne ∉ Submodule.span ℝ[X] (Set.range bickleyNaylorElem) := by
  intro hmem
  have h0 := tendsto_evalPosRealAt_atTop_of_mem_span_bickleyNaylor hmem
  have h1 : Tendsto (evalPosRealAt genOne) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [hx])
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- The constant function `1` (`genOne`) is not equal to `Ki_n` for any `n : ℕ`. -/
theorem genOne_notMem_range_bickleyNaylorElem : genOne ∉ Set.range bickleyNaylorElem :=
  fun h ↦ genOne_notMem_span_bickleyNaylorElem (Submodule.subset_span h)

end Papers.arxiv_2606_26415

end
