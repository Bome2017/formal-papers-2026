module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2608_11179.Framework
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The Motzkin Model: Hamiltonian, Polynomials, and Narayana Expansion

Formalizes the Hamiltonian, equations of motion, Motzkin polynomials, OEIS A001006 specialization,
and Narayana expansion of Section 3 (`\label{sec:motzkin}`, equations `\eqref{MotzkinHamiltonian}`–
`\eqref{MotzkinPolynomial}`) of Fatma Aydogmus and Mustafa Mullahasanoglu,
*Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.motzkinHamiltonianDensity`: Hamiltonian density
  $\mathcal{H}(\pi, \phi') = \pi^2 \phi' + \pi \phi'^2$ (`\eqref{MotzkinHamiltonian}`).
- `Papers.arxiv_2608_11179.motzkinEOM_of_isHamiltonianEvolution`: Canonical equations of motion
  `\eqref{MotzkinEOM}` for the Motzkin Hamiltonian.
- `Papers.arxiv_2608_11179.isHydrodynamicSystem_motzkin_iff`: Hydrodynamic representation
  $u_t = (u^2 + 2uv)_x$, $v_t = (v^2 + 2uv)_x$ (`\eqref{MotzkinHydro}`).
- `Papers.arxiv_2608_11179.motzkinCoeff`, `Papers.arxiv_2608_11179.motzkinPoly`:
  Motzkin polynomial coefficients $t_{n,k}$ and polynomials $P_n(\alpha, \beta)$
  (`\eqref{MotzkinPolynomial}`).
- `Papers.arxiv_2608_11179.motzkinPoly_one_one`: Evaluation $P_n(1, 1) = M_{n-2}$ connecting
  to OEIS A001006 (`Nat.motzkin`).
- `Papers.arxiv_2608_11179.motzkinChargeDensity_eq_narayana_sum`: Narayana expansion of
  $P_n(uv, u + v)$ for $n \ge 2$.
- `Papers.arxiv_2608_11179.motzkin_cross_hessian`: Cross-Hessian symmetry
  $u\,\partial_u^2(P_n(uv, u+v)) = v\,\partial_v^2(P_n(uv, u+v))$.

## Source correspondence

- `\eqref{MotzkinHamiltonian}`: `motzkinHamiltonianDensity`
- `\eqref{MotzkinEOM}`: `motzkinEOM_of_isHamiltonianEvolution`
- `\eqref{MotzkinHydro}`:
  `isHydrodynamicSystem_motzkin_iff`, `motzkinHydro_of_isHamiltonianEvolution`
- `\eqref{MotzkinI}`: `chargeFunctional L (motzkinChargeDensity n) φ π`
- `\eqref{MotzkinPolynomial}`: `motzkinCoeff`, `motzkinPoly`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11179

open Finset MeasureTheory intervalIntegral

/-! ### 1. Motzkin Hamiltonian, Equations of Motion, and Hydrodynamic Form -/

/-- Hamiltonian density of the Motzkin model (`\eqref{MotzkinHamiltonian}`):
$\mathcal{H}(\pi, \phi') = \pi^2 \phi' + \pi \phi'^2$. -/
def motzkinHamiltonianDensity (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2

/-- Definitional unfolding of `motzkinHamiltonianDensity`. -/
theorem motzkinHamiltonianDensity_def :
    motzkinHamiltonianDensity = fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 := rfl

/-- Pointwise evaluation of `motzkinHamiltonianDensity`. -/
@[simp]
theorem motzkinHamiltonianDensity_apply (u v : ℝ) :
    motzkinHamiltonianDensity (u, v) = u ^ 2 * v + u * v ^ 2 := rfl

/-- Smoothness of `motzkinHamiltonianDensity`. -/
theorem contDiff_motzkinHamiltonianDensity {m : WithTop ℕ∞} :
    ContDiff ℝ m motzkinHamiltonianDensity := by
  rw [motzkinHamiltonianDensity_def]
  exact ((contDiff_fst.pow 2).mul contDiff_snd).add (contDiff_fst.mul (contDiff_snd.pow 2))

private lemma deriv_motzkinHamiltonianDensity_fst (u v : ℝ) :
    deriv (fun a ↦ motzkinHamiltonianDensity (a, v)) u = 2 * u * v + v ^ 2 := by
  have hd : HasDerivAt (fun a ↦ a ^ 2 * v + a * v ^ 2)
      ((2 * u ^ 1) * v + 1 * v ^ 2) u :=
    ((hasDerivAt_pow 2 u).mul_const v).add ((hasDerivAt_id' u).mul_const (v ^ 2))
  simpa [motzkinHamiltonianDensity_apply, pow_one] using hd.deriv

private lemma deriv_motzkinHamiltonianDensity_snd (u v : ℝ) :
    deriv (fun b ↦ motzkinHamiltonianDensity (u, b)) v = u ^ 2 + 2 * u * v := by
  have hd : HasDerivAt (fun b ↦ u ^ 2 * b + u * b ^ 2)
      (u ^ 2 * 1 + u * (2 * v ^ 1)) v :=
    ((hasDerivAt_id' v).const_mul (u ^ 2)).add ((hasDerivAt_pow 2 v).const_mul u)
  have h := hd.deriv
  simpa [motzkinHamiltonianDensity_apply, pow_one] using by linarith

private lemma dx_motzkin_snd_grad {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : ℝ) :
    dx (fun y ↦ u y ^ 2 + 2 * u y * v y) x =
      2 * u x * dx u x + 2 * dx u x * v x + 2 * u x * dx v x := by
  have hdu : HasDerivAt u (dx u x) x := (hu.differentiable one_ne_zero x).hasDerivAt
  have hdv : HasDerivAt v (dx v x) x := (hv.differentiable one_ne_zero x).hasDerivAt
  have hd : HasDerivAt (fun y ↦ u y ^ 2 + 2 * u y * v y)
      ((2 * u x ^ 1 * dx u x) + ((2 * dx u x) * v x + 2 * u x * dx v x)) x :=
    (hdu.pow 2).add ((hdu.const_mul 2).mul hdv)
  rw [dx_def, hd.deriv]
  ring

private lemma dx_motzkin_fst_grad {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : ℝ) :
    dx (fun y ↦ 2 * u y * v y + v y ^ 2) x =
      2 * v x * dx v x + 2 * dx u x * v x + 2 * u x * dx v x := by
  have hdu : HasDerivAt u (dx u x) x := (hu.differentiable one_ne_zero x).hasDerivAt
  have hdv : HasDerivAt v (dx v x) x := (hv.differentiable one_ne_zero x).hasDerivAt
  have hd : HasDerivAt (fun y ↦ 2 * u y * v y + v y ^ 2)
      (((2 * dx u x) * v x + 2 * u x * dx v x) + (2 * v x ^ 1 * dx v x)) x :=
    ((hdu.const_mul 2).mul hdv).add (hdv.pow 2)
  rw [dx_def, hd.deriv]
  ring

private lemma contDiff_dx_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dx f) := by
  have h := hf.fderiv_right (m := 1) (by decide)
  have heq : dx f = fun y ↦ fderiv ℝ f y 1 := by
    ext y
    have hfd := (hf.differentiable two_ne_zero y).hasFDerivAt
    rw [dx_def]
    exact (hfd.comp_hasDerivAt y (hasDerivAt_id' y)).deriv
  rw [heq]
  exact h.clm_apply contDiff_const

/-- Canonical Hamilton equations for `motzkinHamiltonianDensity` on $C^2$ fields $\phi, \pi$. -/
theorem isHamiltonianEvolution_motzkin_iff {φ π : ℝ → ℝ → ℝ}
    (hφ : ∀ t, ContDiff ℝ 2 (fun x ↦ φ x t)) (hπ : ∀ t, ContDiff ℝ 1 (fun x ↦ π x t)) :
    IsHamiltonianEvolution motzkinHamiltonianDensity φ π ↔
      ∀ x t : ℝ,
        dt φ x t = 2 * π x t * dx (fun y ↦ φ y t) x + dx (fun y ↦ φ y t) x ^ 2 ∧
        dt π x t = 2 * π x t * dx (fun y ↦ π y t) x +
          2 * dx (fun y ↦ π y t) x * dx (fun y ↦ φ y t) x +
          2 * π x t * dx (dx (fun y ↦ φ y t)) x := by
  constructor
  · intro heom x t
    obtain ⟨h1, h2⟩ := heom x t
    rw [varDerivPi_def, deriv_motzkinHamiltonianDensity_fst] at h1
    rw [varDerivPhi_def, neg_neg] at h2
    have hgrad : (fun y ↦ deriv (fun v ↦ motzkinHamiltonianDensity (π y t, v))
        (dx (fun z ↦ φ z t) y)) =
        fun y ↦ π y t ^ 2 + 2 * π y t * dx (fun z ↦ φ z t) y :=
      funext fun y ↦ deriv_motzkinHamiltonianDensity_snd _ _
    rw [hgrad, dx_motzkin_snd_grad (hπ t) (contDiff_dx_of_two (hφ t)) x] at h2
    exact ⟨h1, h2⟩
  · intro h x t
    obtain ⟨h1, h2⟩ := h x t
    refine ⟨?_, ?_⟩
    · rw [varDerivPi_def, deriv_motzkinHamiltonianDensity_fst]
      exact h1
    · rw [varDerivPhi_def, neg_neg]
      have hgrad : (fun y ↦ deriv (fun v ↦ motzkinHamiltonianDensity (π y t, v))
          (dx (fun z ↦ φ z t) y)) =
          fun y ↦ π y t ^ 2 + 2 * π y t * dx (fun z ↦ φ z t) y :=
        funext fun y ↦ deriv_motzkinHamiltonianDensity_snd _ _
      rw [hgrad, dx_motzkin_snd_grad (hπ t) (contDiff_dx_of_two (hφ t)) x]
      exact h2

/-- Derivation of Hamilton's equations `\eqref{MotzkinEOM}`:
$\dot{\pi} = 2\pi\pi' + 2\pi'\phi' + 2\pi\phi''$ and
$\dot{\phi}' = 2\phi'\phi'' + 2\pi'\phi' + 2\pi\phi''$. -/
theorem motzkinEOM_of_isHamiltonianEvolution {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφx : ∀ t, ContDiff ℝ 2 (fun x ↦ φ x t))
    (hπx : ∀ t, ContDiff ℝ 1 (fun x ↦ π x t))
    (heom : IsHamiltonianEvolution motzkinHamiltonianDensity φ π) (x t : ℝ) :
    dt π x t = 2 * π x t * dx (fun y ↦ π y t) x +
      2 * dx (fun y ↦ π y t) x * dx (fun y ↦ φ y t) x +
      2 * π x t * dx (dx (fun y ↦ φ y t)) x ∧
    dt (dx2 φ) x t = 2 * dx (fun y ↦ φ y t) x * dx (dx (fun y ↦ φ y t)) x +
      2 * dx (fun y ↦ π y t) x * dx (fun y ↦ φ y t) x +
      2 * π x t * dx (dx (fun y ↦ φ y t)) x := by
  have hiff := (isHamiltonianEvolution_motzkin_iff hφx hπx).mp heom
  refine ⟨(hiff x t).2, ?_⟩
  rw [dt_dx2_eq_dx_dt hφ x t]
  have hdt : (fun y ↦ dt φ y t) =
      fun y ↦ 2 * π y t * dx (fun z ↦ φ z t) y + dx (fun z ↦ φ z t) y ^ 2 :=
    funext fun y ↦ (hiff y t).1
  rw [hdt, dx_motzkin_fst_grad (hπx t) (contDiff_dx_of_two (hφx t)) x]

/-- Hydrodynamic representation `\eqref{MotzkinHydro}` of the Motzkin equations of motion:
$u_t = (u^2 + 2uv)_x$ and $v_t = (v^2 + 2uv)_x$. -/
theorem isHydrodynamicSystem_motzkin_iff (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem motzkinHamiltonianDensity u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t) x ∧
        dt v x t = dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t) x := by
  rw [isHydrodynamicSystem_iff]
  refine forall₂_congr fun x t ↦ ?_
  have hb : (fun y ↦ deriv (fun b ↦ motzkinHamiltonianDensity (u y t, b)) (v y t)) =
      fun y ↦ u y t ^ 2 + 2 * u y t * v y t :=
    funext fun y ↦ deriv_motzkinHamiltonianDensity_snd _ _
  have ha : (fun y ↦ deriv (fun a ↦ motzkinHamiltonianDensity (a, v y t)) (u y t)) =
      fun y ↦ v y t ^ 2 + 2 * u y t * v y t :=
    funext fun y ↦ by rw [deriv_motzkinHamiltonianDensity_fst]; ring
  rw [hb, ha]

/-- Any $C^2$ canonical solution $(\phi, \pi)$ of Hamilton's equations for the Motzkin Hamiltonian
gives a solution $(u, v) = (\pi, \partial_x \phi)$ of `\eqref{MotzkinHydro}`. -/
theorem motzkinHydro_of_isHamiltonianEvolution {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (heom : IsHamiltonianEvolution motzkinHamiltonianDensity φ π) (x t : ℝ) :
    dt π x t = dx (fun y ↦ π y t ^ 2 + 2 * π y t * dx2 φ y t) x ∧
    dt (dx2 φ) x t = dx (fun y ↦ dx2 φ y t ^ 2 + 2 * π y t * dx2 φ y t) x :=
  (isHydrodynamicSystem_motzkin_iff π (dx2 φ)).mp
    (isHydrodynamicSystem_of_isHamiltonianEvolution hφ heom) x t

/-! ### 2. Motzkin Polynomials, Explicit Values, and OEIS A001006 Connection -/

/-- Motzkin polynomial coefficient (`\eqref{MotzkinPolynomial}`):
$t_{n,k} = \frac{(n-2)!}{(n-2k)!\,k!\,(k-1)!}$. -/
noncomputable def motzkinCoeff (n k : ℕ) : ℝ :=
  (Nat.factorial (n - 2) : ℝ) /
    ((Nat.factorial (n - 2 * k) : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (k - 1) : ℝ))

/-- Definitional unfolding of `motzkinCoeff`. -/
theorem motzkinCoeff_def (n k : ℕ) :
    motzkinCoeff n k = (Nat.factorial (n - 2) : ℝ) /
      ((Nat.factorial (n - 2 * k) : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (k - 1) : ℝ)) :=
  rfl

/-- Motzkin polynomial $P_n(\alpha, \beta)$ (`\eqref{MotzkinPolynomial}`), with $P_0 = 0$,
$P_1(\alpha, \beta) = \beta$, and
$P_n(\alpha, \beta) = \sum_{k=1}^{\lfloor n/2 \rfloor} \alpha^k \beta^{n-2k} t_{n,k}$ for
$n \ge 2$. -/
noncomputable def motzkinPoly (n : ℕ) (α β : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => β
  | n + 2 =>
    ∑ k ∈ Finset.Icc 1 ((n + 2) / 2),
      α ^ k * β ^ (n + 2 - 2 * k) * motzkinCoeff (n + 2) k

/-- Motzkin charge density $P_n(\pi \phi', \pi + \phi')$ (`\eqref{MotzkinI}`). -/
noncomputable def motzkinChargeDensity (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  motzkinPoly n (p.1 * p.2) (p.1 + p.2)

/-- Definitional unfolding of `motzkinChargeDensity`. -/
theorem motzkinChargeDensity_def (n : ℕ) :
    motzkinChargeDensity n = fun p : ℝ × ℝ ↦ motzkinPoly n (p.1 * p.2) (p.1 + p.2) := rfl

/-- Pointwise evaluation of `motzkinChargeDensity`. -/
@[simp]
theorem motzkinChargeDensity_apply (n : ℕ) (u v : ℝ) :
    motzkinChargeDensity n (u, v) = motzkinPoly n (u * v) (u + v) := rfl

/-- $P_0(\alpha, \beta) = 0$. -/
@[simp]
theorem motzkinPoly_zero (α β : ℝ) : motzkinPoly 0 α β = 0 := rfl

/-- $P_1(\alpha, \beta) = \beta$. -/
@[simp]
theorem motzkinPoly_one (α β : ℝ) : motzkinPoly 1 α β = β := rfl

/-- Unfolding of `motzkinPoly n α β` for $n \ge 2$. -/
theorem motzkinPoly_of_two_le {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) :
    motzkinPoly n α β =
      ∑ k ∈ Finset.Icc 1 (n / 2), α ^ k * β ^ (n - 2 * k) * motzkinCoeff n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  rfl

/-- $P_2(\alpha, \beta) = \alpha$. -/
theorem motzkinPoly_two (α β : ℝ) : motzkinPoly 2 α β = α := by
  rw [motzkinPoly_of_two_le le_rfl]
  simp [motzkinCoeff_def]

/-- $P_3(\alpha, \beta) = \alpha \beta$. -/
theorem motzkinPoly_three (α β : ℝ) : motzkinPoly 3 α β = α * β := by
  rw [motzkinPoly_of_two_le (by decide)]
  simp [motzkinCoeff_def]

/-- $P_4(\alpha, \beta) = \alpha \beta^2 + \alpha^2$. -/
theorem motzkinPoly_four (α β : ℝ) : motzkinPoly 4 α β = α * β ^ 2 + α ^ 2 := by
  rw [motzkinPoly_of_two_le (by decide)]
  have hIcc : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [motzkinCoeff_def, Nat.factorial]

/-- $P_5(\alpha, \beta) = \alpha \beta^3 + 3 \alpha^2 \beta$. -/
theorem motzkinPoly_five (α β : ℝ) : motzkinPoly 5 α β = α * β ^ 3 + 3 * α ^ 2 * β := by
  rw [motzkinPoly_of_two_le (by decide)]
  have hIcc : Finset.Icc 1 (5 / 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [motzkinCoeff_def, Nat.factorial]
  ring

/-- $P_6(\alpha, \beta) = \alpha \beta^4 + 6 \alpha^2 \beta^2 + 2 \alpha^3$. -/
theorem motzkinPoly_six (α β : ℝ) :
    motzkinPoly 6 α β = α * β ^ 4 + 6 * α ^ 2 * β ^ 2 + 2 * α ^ 3 := by
  rw [motzkinPoly_of_two_le (by decide)]
  have hIcc : Finset.Icc 1 (6 / 2) = {1, 2, 3} := by decide
  rw [hIcc]
  norm_num [Finset.sum_insert, Finset.sum_singleton, motzkinCoeff_def, Nat.factorial]
  ring

/-- The third Motzkin polynomial evaluated at $(\pi\phi', \pi+\phi')$ equals the Motzkin
Hamiltonian density: $P_3(\pi\phi', \pi+\phi') = \pi^2\phi' + \pi\phi'^2$. -/
theorem motzkinPoly_three_pair (u v : ℝ) :
    motzkinPoly 3 (u * v) (u + v) = motzkinHamiltonianDensity (u, v) := by
  rw [motzkinPoly_three, motzkinHamiltonianDensity_apply]
  ring

/-- The Motzkin Hamiltonian equals the third conserved charge $H = \int_0^L P_3\,dx$. -/
theorem motzkinHamiltonian_eq_chargeFunctional_three (L : ℝ) (φ π : ℝ → ℝ) :
    chargeFunctional L motzkinHamiltonianDensity φ π =
      chargeFunctional L (motzkinChargeDensity 3) φ π := by
  rw [chargeFunctional_def, chargeFunctional_def]
  congr 1 with x
  exact (motzkinPoly_three_pair _ _).symm

private lemma catalan_mul_factorial (j : ℕ) :
    catalan j * ((j + 1).factorial * j.factorial) = (2 * j).factorial := by
  have hcat_nat : (j + 1) * catalan j = (2 * j).choose j :=
    succ_mul_catalan_eq_centralBinom j
  have h1 := Nat.choose_mul_factorial_mul_factorial
    (Nat.le_mul_of_pos_left j (by decide : 0 < 2))
  have h2 : 2 * j - j = j := by omega
  rw [h2, ← hcat_nat] at h1
  calc
    catalan j * ((j + 1).factorial * j.factorial)
      = (j + 1).factorial * catalan j * j.factorial := by ring
    _ = ((j + 1) * j.factorial) * catalan j * j.factorial := by rw [Nat.factorial_succ]
    _ = ((j + 1) * catalan j) * j.factorial * j.factorial := by ring
    _ = (2 * j).factorial := h1

/-- Identity $t_{m+2, j+1} = \binom{m}{2j} C_j$ linking Motzkin polynomial coefficients to
binomial coefficients and Catalan numbers. -/
theorem motzkinCoeff_eq_choose_mul_catalan {m j : ℕ} (hj : 2 * j ≤ m) :
    motzkinCoeff (m + 2) (j + 1) = (((m.choose (2 * j)) * catalan j : ℕ) : ℝ) := by
  rw [motzkinCoeff_def]
  have hsub1 : m + 2 - 2 = m := Nat.add_sub_cancel m 2
  have hsub2 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
  have hsub3 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
  rw [hsub1, hsub2, hsub3]
  have hchoose_fac : m.choose (2 * j) * (2 * j).factorial * (m - 2 * j).factorial =
      m.factorial := Nat.choose_mul_factorial_mul_factorial hj
  have hnat : (m.choose (2 * j) * catalan j) *
      ((m - 2 * j).factorial * (j + 1).factorial * j.factorial) = m.factorial := by
    calc
      (m.choose (2 * j) * catalan j) *
          ((m - 2 * j).factorial * (j + 1).factorial * j.factorial)
        = m.choose (2 * j) *
            (catalan j * ((j + 1).factorial * j.factorial)) * (m - 2 * j).factorial := by
          ring
      _ = m.choose (2 * j) * (2 * j).factorial * (m - 2 * j).factorial := by
          rw [catalan_mul_factorial]
      _ = m.factorial := hchoose_fac
  have hcast : (((m.choose (2 * j) * catalan j : ℕ) : ℝ)) *
      ((m - 2 * j).factorial * (j + 1).factorial * j.factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast hnat
  have hden : ((m - 2 * j).factorial : ℝ) * ((j + 1).factorial : ℝ) * (j.factorial : ℝ) ≠ 0 := by
    positivity
  exact ((eq_div_iff hden).mpr hcast).symm

/-- Evaluation $P_n(1, 1) = M_{n-2}$ for all $n \ge 2$, connecting the Motzkin polynomials to
OEIS sequence A001006 (`Nat.motzkin`). -/
theorem motzkinPoly_one_one {n : ℕ} (hn : 2 ≤ n) :
    motzkinPoly n 1 1 = (Nat.motzkin (n - 2) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, Nat.add_sub_cancel m 2]
  rw [motzkinPoly_of_two_le (by omega), Nat.motzkin_eq_sum_choose_mul_catalan m]
  rw [Nat.cast_sum]
  have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
  rw [hdiv]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : 2 * j ≤ m := by omega
    simp only [one_pow, one_mul, Nat.add_sub_cancel]
    exact motzkinCoeff_eq_choose_mul_catalan hj

/-! ### 3. Narayana Expansion and Cross-Hessian Symmetry -/

/-- Narayana number $N(m, j) = \frac{1}{m}\binom{m}{j}\binom{m}{j-1}$ as a real number. -/
noncomputable def narayanaReal (m j : ℕ) : ℝ :=
  ((m.choose j * m.choose (j - 1) : ℕ) : ℝ) / (m : ℝ)

private lemma touchard_narayana_sum (m r : ℕ) (hr : r ≤ m) :
    (∑ i ∈ Finset.range (r + 1),
      ((m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i) : ℕ) : ℝ)) =
      narayanaReal (m + 1) (r + 1) := by
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (m + 1) * (m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i)) =
        (m + 1).choose (r + 1) * ((r + 1).choose (i + 1) * (m - r).choose i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi2 : i ≤ m - r
    · have h2i : 2 * i ≤ m := by omega
      have hri : r - i ≤ m - 2 * i := by omega
      have hc1 := Nat.choose_mul_factorial_mul_factorial h2i
      have hc2 := Nat.choose_mul_factorial_mul_factorial hri
      have hsub_ri : m - 2 * i - (r - i) = m - r - i := by omega
      rw [hsub_ri] at hc2
      have hc3 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ m + 1 by omega)
      have hsub_mr : m + 1 - (r + 1) = m - r := by omega
      rw [hsub_mr] at hc3
      have hc4 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ r + 1 by omega)
      have hsub_ri2 : r + 1 - (i + 1) = r - i := by omega
      rw [hsub_ri2] at hc4
      have hc5 := Nat.choose_mul_factorial_mul_factorial hi2
      have hfac_m1 : (m + 1) * m.factorial = (m + 1).factorial := (Nat.factorial_succ m).symm
      have hpos :
          0 < (r - i).factorial * (m - r - i).factorial * (i + 1).factorial * i.factorial := by
        positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc
        (m + 1) * (m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i)) *
            ((r - i).factorial * (m - r - i).factorial * (i + 1).factorial * i.factorial)
          = (m + 1) * (m.choose (2 * i) *
              ((m - 2 * i).choose (r - i) * (r - i).factorial * (m - r - i).factorial) *
              (catalan i * ((i + 1).factorial * i.factorial))) := by ring
        _ = (m + 1) * (m.choose (2 * i) * (m - 2 * i).factorial * (2 * i).factorial) := by
            rw [hc2, catalan_mul_factorial]
        _ = (m + 1) * (m.choose (2 * i) * (2 * i).factorial * (m - 2 * i).factorial) := by ring
        _ = (m + 1) * m.factorial := by rw [hc1]
        _ = (m + 1).factorial := hfac_m1
        _ = (m + 1).choose (r + 1) * (r + 1).factorial * (m - r).factorial := hc3.symm
        _ = (m + 1).choose (r + 1) *
              (((r + 1).choose (i + 1) * (i + 1).factorial * (r - i).factorial) *
                ((m - r).choose i * i.factorial * (m - r - i).factorial)) := by
            rw [hc4, hc5]; ring
        _ = (m + 1).choose (r + 1) * ((r + 1).choose (i + 1) * (m - r).choose i) *
              ((r - i).factorial * (m - r - i).factorial * (i + 1).factorial * i.factorial) := by
            ring
    · have hgt : m - r < i := Nat.lt_of_not_ge hi2
      have hz2 : (m - r).choose i = 0 := Nat.choose_eq_zero_of_lt hgt
      by_cases h2i : 2 * i ≤ m
      · have hlt : m - 2 * i < r - i := by omega
        have hz1 : (m - 2 * i).choose (r - i) = 0 := Nat.choose_eq_zero_of_lt hlt
        simp [hz1, hz2]
      · have hz0 : m.choose (2 * i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz0, hz2]
  have hsum_nat : (m + 1) * (∑ i ∈ Finset.range (r + 1),
      m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i)) =
      (m + 1).choose (r + 1) * (m + 1).choose r := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hvand := Nat.add_choose_eq (r + 1) (m - r) r
    have hadd : r + 1 + (m - r) = m + 1 := by omega
    rw [hadd] at hvand
    rw [hvand, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_bij (fun k _ ↦ r - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      dsimp only
      have hsub1 : r - (r - k) = k := by omega
      have hsub2 : r + 1 - (k + 1) = r - k := by omega
      rw [hsub1, ← hsub2, Nat.choose_symm (by omega : k + 1 ≤ r + 1)]
  rw [narayanaReal, Nat.add_sub_cancel r 1]
  have hcast : ((m + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.range (r + 1),
      ((m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i) : ℕ) : ℝ)) =
      (((m + 1).choose (r + 1) * (m + 1).choose r : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos, mul_comm]
  exact hcast

/-- **Narayana expansion** of the Motzkin charge density $P_n(uv, u + v)$ for $n \ge 2$:
$P_n(uv, u + v) = \sum_{j=1}^{n-1} \frac{1}{n-1}\binom{n-1}{j}\binom{n-1}{j-1} u^{n-j} v^j$. -/
theorem motzkinChargeDensity_eq_narayana_sum {n : ℕ} (hn : 2 ≤ n) (u v : ℝ) :
    motzkinChargeDensity n (u, v) =
      ∑ j ∈ Finset.Icc 1 (n - 1), narayanaReal (n - 1) j * u ^ (n - j) * v ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  have hsub_m1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub_m1, motzkinChargeDensity_apply, motzkinPoly_of_two_le (by omega)]
  have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
  rw [hdiv]
  have h_lhs : (∑ k ∈ Finset.Icc 1 (m / 2 + 1),
      (u * v) ^ k * (u + v) ^ (m + 2 - 2 * k) * motzkinCoeff (m + 2) k) =
      ∑ i ∈ Finset.range (m + 1),
        (u * v) ^ (i + 1) * (u + v) ^ (m - 2 * i) *
          (((m.choose (2 * i) * catalan i : ℕ) : ℝ)) := by
    calc
      ∑ k ∈ Finset.Icc 1 (m / 2 + 1),
          (u * v) ^ k * (u + v) ^ (m + 2 - 2 * k) * motzkinCoeff (m + 2) k
        = ∑ i ∈ Finset.range (m / 2 + 1),
            (u * v) ^ (i + 1) * (u + v) ^ (m - 2 * i) *
              (((m.choose (2 * i) * catalan i : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk
            obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
            have hsub1 : i + 1 - 1 = i := Nat.add_sub_cancel i 1
            have hsub2 : m + 2 - 2 * (i + 1) = m - 2 * i := by omega
            rw [hsub1, hsub2, motzkinCoeff_eq_choose_mul_catalan (by omega)]
      _ = ∑ i ∈ Finset.range (m + 1),
            (u * v) ^ (i + 1) * (u + v) ^ (m - 2 * i) *
              (((m.choose (2 * i) * catalan i : ℕ) : ℝ)) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
  rw [h_lhs]
  have h_expand : ∀ i ∈ Finset.range (m + 1),
      (u * v) ^ (i + 1) * (u + v) ^ (m - 2 * i) * (((m.choose (2 * i) * catalan i : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range (m + 1),
          (if i ≤ r then
            ((m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i) : ℕ) : ℝ) *
              u ^ (m + 1 - r) * v ^ (r + 1)
          else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h2i : 2 * i ≤ m
    · rw [add_pow]
      have h_inner : ∑ s ∈ Finset.range (m - 2 * i + 1),
          u ^ s * v ^ (m - 2 * i - s) * ((m - 2 * i).choose s : ℝ) =
          ∑ r ∈ Finset.range (m + 1),
            (if i ≤ r ∧ r ≤ m - i then
              ((m - 2 * i).choose (r - i) : ℝ) * u ^ (m - i - r) * v ^ (r - i)
            else 0) := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ m - i - r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr
          rw [Finset.mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ h
          rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
        · intro s hs
          rw [Finset.mem_range] at hs
          exact ⟨m - i - s, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩, by omega⟩
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr
          have h2 : m - 2 * i - (m - i - r) = r - i := by omega
          have hcsymm : (m - 2 * i).choose (m - i - r) = (m - 2 * i).choose (r - i) :=
            Nat.choose_symm_of_eq_add (by omega)
          rw [h2, hcsymm]; ring
      rw [h_inner, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h1 : i ≤ r
      · by_cases h2 : r ≤ m - i
        · simp only [h1, h2, and_self, ↓reduceIte]
          push_cast
          have hpow_u : u ^ (i + 1) * u ^ (m - i - r) = u ^ (m + 1 - r) := by
            rw [← pow_add]; congr 1; omega
          have hpow_v : v ^ (i + 1) * v ^ (r - i) = v ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          calc
            (u * v) ^ (i + 1) *
                (((m - 2 * i).choose (r - i) : ℝ) * u ^ (m - i - r) * v ^ (r - i)) *
                ((m.choose (2 * i) : ℝ) * (catalan i : ℝ))
              = (m.choose (2 * i) : ℝ) * (catalan i : ℝ) * ((m - 2 * i).choose (r - i) : ℝ) *
                  (u ^ (i + 1) * u ^ (m - i - r)) * (v ^ (i + 1) * v ^ (r - i)) := by ring
            _ = (m.choose (2 * i) : ℝ) * (catalan i : ℝ) * ((m - 2 * i).choose (r - i) : ℝ) *
                  u ^ (m + 1 - r) * v ^ (r + 1) := by rw [hpow_u, hpow_v]
        · simp only [h1, h2, and_false, ↓reduceIte]
          have hlt : m - 2 * i < r - i := by omega
          have hz : (m - 2 * i).choose (r - i) = 0 := Nat.choose_eq_zero_of_lt hlt
          simp [hz]
      · simp [h1]
    · have hz : m.choose (2 * i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz]
  rw [Finset.sum_congr rfl h_expand, Finset.sum_comm]
  have h_rhs : ∑ j ∈ Finset.Icc 1 (m + 1), narayanaReal (m + 1) j * u ^ (m + 2 - j) * v ^ j =
      ∑ r ∈ Finset.range (m + 1),
        narayanaReal (m + 1) (r + 1) * u ^ (m + 1 - r) * v ^ (r + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
      have hsub : m + 2 - (r + 1) = m + 1 - r := by omega
      rw [Nat.add_sub_cancel, hsub]
  rw [h_rhs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have h_col : (∑ i ∈ Finset.range (m + 1),
      (if i ≤ r then
        ((m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i) : ℕ) : ℝ) *
          u ^ (m + 1 - r) * v ^ (r + 1)
      else 0)) =
      (∑ i ∈ Finset.range (r + 1),
        ((m.choose (2 * i) * catalan i * (m - 2 * i).choose (r - i) : ℕ) : ℝ)) *
        u ^ (m + 1 - r) * v ^ (r + 1) := by
    rw [← Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
    have hfilt : (Finset.range (m + 1)).filter (fun i ↦ i ≤ r) = Finset.range (r + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [h_col, touchard_narayana_sum m r (by omega)]

/-- Explicit first partial derivative $\partial_u (P_n(uv, u + v))$. -/
noncomputable def motzkinPartialU (n : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * v ^ j

/-- Explicit first partial derivative $\partial_v (P_n(uv, u + v))$. -/
noncomputable def motzkinPartialV (n : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      narayanaReal (n + 1) j * (j : ℝ) * u ^ (n + 2 - j) * v ^ (j - 1)

/-- Explicit second partial derivative $\partial_u^2 (P_n(uv, u + v))$. -/
noncomputable def motzkinPartialUU (n : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * ((n + 1 - j : ℕ) : ℝ) *
        u ^ (n - j) * v ^ j

/-- Explicit mixed second partial derivative $\partial_u \partial_v (P_n(uv, u + v))$. -/
noncomputable def motzkinPartialUV (n : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * (j : ℝ) *
        u ^ (n + 1 - j) * v ^ (j - 1)

/-- Explicit second partial derivative $\partial_v^2 (P_n(uv, u + v))$. -/
noncomputable def motzkinPartialVV (n : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
        u ^ (n + 2 - j) * v ^ (j - 2)

/-- Definitional unfolding of `motzkinPartialU`. -/
theorem motzkinPartialU_def (n : ℕ) (u v : ℝ) :
    motzkinPartialU n u v =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
        ∑ j ∈ Finset.Icc 1 (n + 1),
          narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * v ^ j := by
  unfold motzkinPartialU; rfl

/-- Definitional unfolding of `motzkinPartialUV`. -/
theorem motzkinPartialUV_def (n : ℕ) (u v : ℝ) :
    motzkinPartialUV n u v =
      match n with
      | 0 => 0
      | 1 => 0
      | n + 2 =>
        ∑ j ∈ Finset.Icc 1 (n + 1),
          narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * (j : ℝ) *
            u ^ (n + 1 - j) * v ^ (j - 1) := by
  unfold motzkinPartialUV; rfl

/-- Definitional unfolding of `motzkinPartialVV`. -/
theorem motzkinPartialVV_def (n : ℕ) (u v : ℝ) :
    motzkinPartialVV n u v =
      match n with
      | 0 => 0
      | 1 => 0
      | n + 2 =>
        ∑ j ∈ Finset.Icc 1 (n + 1),
          narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
            u ^ (n + 2 - j) * v ^ (j - 2) := by
  unfold motzkinPartialVV; rfl

/-- Smoothness of `motzkinChargeDensity n` for every $n \in \mathbb{N}$. -/
theorem contDiff_motzkinChargeDensity (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (motzkinChargeDensity n) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_fst.add contDiff_snd
    | succ n =>
      have heq : motzkinChargeDensity (n + 2) = fun p : ℝ × ℝ ↦
          ∑ j ∈ Finset.Icc 1 (n + 1),
            narayanaReal (n + 1) j * p.1 ^ (n + 2 - j) * p.2 ^ j := by
        ext ⟨u, v⟩
        simpa using motzkinChargeDensity_eq_narayana_sum (by omega : 2 ≤ n + 2) u v
      rw [heq]
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Smoothness of `motzkinPartialU n`. -/
theorem contDiff_motzkinPartialU (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ motzkinPartialU n p.1 p.2) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_const
    | succ n =>
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Smoothness of `motzkinPartialV n`. -/
theorem contDiff_motzkinPartialV (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ motzkinPartialV n p.1 p.2) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_const
    | succ n =>
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Smoothness of `motzkinPartialUU n`. -/
theorem contDiff_motzkinPartialUU (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ motzkinPartialUU n p.1 p.2) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_const
    | succ n =>
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Smoothness of `motzkinPartialUV n`. -/
theorem contDiff_motzkinPartialUV (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ motzkinPartialUV n p.1 p.2) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_const
    | succ n =>
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Smoothness of `motzkinPartialVV n`. -/
theorem contDiff_motzkinPartialVV (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ motzkinPartialVV n p.1 p.2) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact contDiff_const
    | succ n =>
      refine ContDiff.sum fun j _ ↦ ?_
      exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

/-- Power derivative helper valid for all $k \in \mathbb{N}$ (including $k = 0$). -/
theorem hasDerivAt_pow_sub_one (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k => simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) x

/-- Pointwise `HasDerivAt` for a finite sum of functions. -/
theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum hf using 1
  ext y
  simp

/-- First partial derivative $\partial_u (P_n(uv, u+v)) = \text{motzkinPartialU } n\,u\,v$. -/
theorem deriv_motzkinChargeDensity_fst (n : ℕ) (u v : ℝ) :
    deriv (fun a ↦ motzkinChargeDensity n (a, v)) u = motzkinPartialU n u v := by
  cases n with
  | zero => simp [motzkinPartialU]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialU]
    | succ n =>
      have heq : (fun a ↦ motzkinChargeDensity (n + 2) (a, v)) =
          fun a ↦ ∑ j ∈ Finset.Icc 1 (n + 1),
            narayanaReal (n + 1) j * a ^ (n + 2 - j) * v ^ j := by
        ext a; simpa using motzkinChargeDensity_eq_narayana_sum (by omega : 2 ≤ n + 2) a v
      rw [heq]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j a ↦ narayanaReal (n + 1) j * a ^ (n + 2 - j) * v ^ j)
        (fun j ↦ narayanaReal (n + 1) j * (((n + 2 - j : ℕ) : ℝ) * u ^ (n + 2 - j - 1)) * v ^ j) u
        fun j _ ↦ ((hasDerivAt_pow_sub_one (n + 2 - j) u).const_mul _).mul_const _
      rw [hd.deriv, motzkinPartialU]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : n + 2 - j - 1 = n + 1 - j := by omega
      rw [hsub]; ring

/-- Second partial derivative $\partial_v (P_n(uv, u+v)) = \text{motzkinPartialV } n\,u\,v$. -/
theorem deriv_motzkinChargeDensity_snd (n : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinChargeDensity n (u, b)) v = motzkinPartialV n u v := by
  cases n with
  | zero => simp [motzkinPartialV]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialV]
    | succ n =>
      have heq : (fun b ↦ motzkinChargeDensity (n + 2) (u, b)) =
          fun b ↦ ∑ j ∈ Finset.Icc 1 (n + 1),
            narayanaReal (n + 1) j * u ^ (n + 2 - j) * b ^ j := by
        ext b; simpa using motzkinChargeDensity_eq_narayana_sum (by omega : 2 ≤ n + 2) u b
      rw [heq]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j b ↦ narayanaReal (n + 1) j * u ^ (n + 2 - j) * b ^ j)
        (fun j ↦ (narayanaReal (n + 1) j * u ^ (n + 2 - j)) * ((j : ℝ) * v ^ (j - 1))) v
        fun j _ ↦ (hasDerivAt_pow_sub_one j v).const_mul _
      rw [hd.deriv, motzkinPartialV]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial derivative $\partial_u (\text{motzkinPartialU } n\,u\,v) =
\text{motzkinPartialUU } n\,u\,v$. -/
theorem deriv_motzkinPartialU_fst (n : ℕ) (u v : ℝ) :
    deriv (fun a ↦ motzkinPartialU n a v) u = motzkinPartialUU n u v := by
  cases n with
  | zero => simp [motzkinPartialU, motzkinPartialUU]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialU, motzkinPartialUU]
    | succ n =>
      dsimp only [motzkinPartialU, motzkinPartialUU]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j a ↦ narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * a ^ (n + 1 - j) * v ^ j)
        (fun j ↦ narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
          (((n + 1 - j : ℕ) : ℝ) * u ^ (n + 1 - j - 1)) * v ^ j) u
        fun j _ ↦ ((hasDerivAt_pow_sub_one (n + 1 - j) u).const_mul _).mul_const _
      rw [hd.deriv]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : n + 1 - j - 1 = n - j := by omega
      rw [hsub]; ring

/-- Partial derivative $\partial_v (\text{motzkinPartialU } n\,u\,v) =
\text{motzkinPartialUV } n\,u\,v$. -/
theorem deriv_motzkinPartialU_snd (n : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinPartialU n u b) v = motzkinPartialUV n u v := by
  cases n with
  | zero => simp [motzkinPartialU, motzkinPartialUV]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialU, motzkinPartialUV]
    | succ n =>
      dsimp only [motzkinPartialU, motzkinPartialUV]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j b ↦ narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * b ^ j)
        (fun j ↦ narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * u ^ (n + 1 - j) *
          ((j : ℝ) * v ^ (j - 1))) v
        fun j _ ↦ (hasDerivAt_pow_sub_one j v).const_mul _
      rw [hd.deriv]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial derivative $\partial_u (\text{motzkinPartialV } n\,u\,v) =
\text{motzkinPartialUV } n\,u\,v$. -/
theorem deriv_motzkinPartialV_fst (n : ℕ) (u v : ℝ) :
    deriv (fun a ↦ motzkinPartialV n a v) u = motzkinPartialUV n u v := by
  cases n with
  | zero => simp [motzkinPartialV, motzkinPartialUV]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialV, motzkinPartialUV]
    | succ n =>
      dsimp only [motzkinPartialV, motzkinPartialUV]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j a ↦ narayanaReal (n + 1) j * (j : ℝ) * a ^ (n + 2 - j) * v ^ (j - 1))
        (fun j ↦ narayanaReal (n + 1) j * (j : ℝ) *
          (((n + 2 - j : ℕ) : ℝ) * u ^ (n + 2 - j - 1)) * v ^ (j - 1)) u
        fun j _ ↦ ((hasDerivAt_pow_sub_one (n + 2 - j) u).const_mul _).mul_const _
      rw [hd.deriv]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : n + 2 - j - 1 = n + 1 - j := by omega
      rw [hsub]; ring

/-- Partial derivative $\partial_v (\text{motzkinPartialV } n\,u\,v) =
\text{motzkinPartialVV } n\,u\,v$. -/
theorem deriv_motzkinPartialV_snd (n : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinPartialV n u b) v = motzkinPartialVV n u v := by
  cases n with
  | zero => simp [motzkinPartialV, motzkinPartialVV]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialV, motzkinPartialVV]
    | succ n =>
      dsimp only [motzkinPartialV, motzkinPartialVV]
      have hd := hasDerivAt_finset_sum (Finset.Icc 1 (n + 1))
        (fun j b ↦ narayanaReal (n + 1) j * (j : ℝ) * u ^ (n + 2 - j) * b ^ (j - 1))
        (fun j ↦ narayanaReal (n + 1) j * (j : ℝ) * u ^ (n + 2 - j) *
          (((j - 1 : ℕ) : ℝ) * v ^ (j - 1 - 1))) v
        fun j _ ↦ (hasDerivAt_pow_sub_one (j - 1) v).const_mul _
      rw [hd.deriv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : j - 1 - 1 = j - 2 := by omega
      rw [hsub]; ring

/-- Equality of third mixed partial derivatives $\partial_v F_{uv} = \partial_u F_{vv}$. -/
theorem deriv_motzkinPartialUV_snd_eq_VV_fst (k : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinPartialUV k u b) v = deriv (fun a ↦ motzkinPartialVV k a v) u := by
  cases k with
  | zero => simp [motzkinPartialUV, motzkinPartialVV]
  | succ k =>
    cases k with
    | zero => simp [motzkinPartialUV, motzkinPartialVV]
    | succ k =>
      dsimp only [motzkinPartialUV, motzkinPartialVV]
      have hdb := hasDerivAt_finset_sum (Finset.Icc 1 (k + 1))
        (fun j b ↦ narayanaReal (k + 1) j * ((k + 2 - j : ℕ) : ℝ) * (j : ℝ) *
          u ^ (k + 1 - j) * b ^ (j - 1))
        (fun j ↦ narayanaReal (k + 1) j * ((k + 2 - j : ℕ) : ℝ) * (j : ℝ) *
          u ^ (k + 1 - j) * (((j - 1 : ℕ) : ℝ) * v ^ (j - 1 - 1))) v
        fun j _ ↦ (hasDerivAt_pow_sub_one (j - 1) v).const_mul _
      have hda := hasDerivAt_finset_sum (Finset.Icc 1 (k + 1))
        (fun j a ↦ narayanaReal (k + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
          a ^ (k + 2 - j) * v ^ (j - 2))
        (fun j ↦ narayanaReal (k + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
          (((k + 2 - j : ℕ) : ℝ) * u ^ (k + 2 - j - 1)) * v ^ (j - 2)) u
        fun j _ ↦ ((hasDerivAt_pow_sub_one (k + 2 - j) u).const_mul _).mul_const _
      rw [hdb.deriv, hda.deriv]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h1 : j - 1 - 1 = j - 2 := by omega
      have h2 : k + 2 - j - 1 = k + 1 - j := by omega
      rw [h1, h2]; ring

private lemma narayana_cross_coeff {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    narayanaReal m j * ((m + 1 - j : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) =
      narayanaReal m (j + 1) * ((j + 1 : ℕ) : ℝ) * (j : ℝ) := by
  have hm : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [narayanaReal, narayanaReal, Nat.add_sub_cancel j 1,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  have hnat : m.choose j * m.choose (j - 1) * (m + 1 - j) * (m - j) =
      m.choose (j + 1) * m.choose j * (j + 1) * j := by
    have hc1 := Nat.choose_succ_right_eq m j
    have hc2 := Nat.choose_succ_right_eq m (j - 1)
    have hsub1 : j - 1 + 1 = j := by omega
    have hsub2 : m - (j - 1) = m + 1 - j := by omega
    rw [hsub1, hsub2] at hc2
    calc
      m.choose j * m.choose (j - 1) * (m + 1 - j) * (m - j)
        = (m.choose (j - 1) * (m + 1 - j)) * (m.choose j * (m - j)) := by ring
      _ = (m.choose j * j) * (m.choose (j + 1) * (j + 1)) := by rw [hc2, hc1]
      _ = m.choose (j + 1) * m.choose j * (j + 1) * j := by ring
  exact_mod_cast hnat

/-- **Cross-Hessian symmetry** $u \, \partial_u^2(P_n(uv, u+v)) = v \, \partial_v^2(P_n(uv, u+v))$
for all $n \in \mathbb{N}$ and $u, v \in \mathbb{R}$. -/
theorem motzkin_cross_hessian (n : ℕ) (u v : ℝ) :
    u * motzkinPartialUU n u v = v * motzkinPartialVV n u v := by
  cases n with
  | zero => simp [motzkinPartialUU, motzkinPartialVV]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialUU, motzkinPartialVV]
    | succ n =>
      simp only [motzkinPartialUU, motzkinPartialVV, Finset.mul_sum]
      have h_lhs : ∑ j ∈ Finset.Icc 1 (n + 1),
          u * (narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
            ((n + 1 - j : ℕ) : ℝ) * u ^ (n - j) * v ^ j) =
          ∑ j ∈ Finset.Icc 1 n,
            narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
              ((n + 1 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * v ^ j := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hpow : u * u ^ (n - j) = u ^ (n + 1 - j) := by
            have heq : n + 1 - j = (n - j) + 1 := by omega
            rw [heq, pow_succ']
          calc
            u * (narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
                ((n + 1 - j : ℕ) : ℝ) * u ^ (n - j) * v ^ j)
              = narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
                  ((n + 1 - j : ℕ) : ℝ) * (u * u ^ (n - j)) * v ^ j := by ring
            _ = narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
                  ((n + 1 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * v ^ j := by rw [hpow]
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hj_eq : j = n + 1 := by omega
          subst hj_eq; simp
      have h_rhs : ∑ j ∈ Finset.Icc 1 (n + 1),
          v * (narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
            u ^ (n + 2 - j) * v ^ (j - 2)) =
          ∑ j ∈ Finset.Icc 2 (n + 1),
            narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
              u ^ (n + 2 - j) * v ^ (j - 1) := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (show 1 ≤ 2 by decide))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hpow : v * v ^ (j - 2) = v ^ (j - 1) := by
            have heq : j - 1 = (j - 2) + 1 := by omega
            rw [heq, pow_succ']
          calc
            v * (narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
                u ^ (n + 2 - j) * v ^ (j - 2))
              = narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
                  u ^ (n + 2 - j) * (v * v ^ (j - 2)) := by ring
            _ = narayanaReal (n + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
                  u ^ (n + 2 - j) * v ^ (j - 1) := by rw [hpow]
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hj_eq : j = 1 := by omega
          subst hj_eq; simp
      rw [h_lhs, h_rhs]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hsub : n + 2 - (j + 1) = n + 1 - j := by omega
        rw [hsub, Nat.add_sub_cancel j 1]
        have hc := narayana_cross_coeff (m := n + 1) (j := j) hj.1 (by omega)
        calc
          narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) *
              ((n + 1 - j : ℕ) : ℝ) * u ^ (n + 1 - j) * v ^ j
            = (narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ) * ((n + 1 - j : ℕ) : ℝ)) *
                u ^ (n + 1 - j) * v ^ j := by ring
          _ = (narayanaReal (n + 1) (j + 1) * ((j + 1 : ℕ) : ℝ) * (j : ℝ)) *
                u ^ (n + 1 - j) * v ^ j := by rw [hc]
          _ = narayanaReal (n + 1) (j + 1) * ((j + 1 : ℕ) : ℝ) * (j : ℝ) *
                u ^ (n + 1 - j) * v ^ j := by ring

end Papers.arxiv_2608_11179
