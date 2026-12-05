module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import Papers.arxiv_2606_23887.TypeDCarterEigenspace
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SquaredLength

import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.LacingNumber

/-!
# Type-$D_{2n}$ Eigenvectors $\Lambda_1, \Lambda_2$ and Orbit Pairings

This module constructs the canonical basis eigenvectors `typeDLambda1` ($\mathbf{v}_1$) and
`typeDLambda2` ($2\mathbf{v}_2$) of the $e^{i\pi / n}$-eigenspace of `typeDSigma n hn` in $D_{2n}$
($n \ge 2$) for an arbitrary invariant bilinear form `B : (typeDRootSystem n hn).InvariantForm`,
proves that `B` assigns a constant nonzero squared length to every root of $D_{2n}$, and computes
the exact complex pairings and Weyl-orbit values of `typeDLambda1` on every orbit representative
(`\alpha_j`, `\beta`, `\eta_i`, `\nu_i`) of Lemma `\ref{orbit-lemma}`.

## Main declarations

* `Papers.arxiv_2606_23887.typeDRootSqLen`,
  `Papers.arxiv_2606_23887.typeDRootSystem_invariantForm_apply_eq`: constancy of `B.form α α`
  across all roots of $D_{2n}$ for any `B : (typeDRootSystem n hn).InvariantForm`.
* `Papers.arxiv_2606_23887.typeDLambda1`, `Papers.arxiv_2606_23887.typeDLambda2`:
  normalized eigenvectors corresponding to $\mathbf{v}_1$ and $2\mathbf{v}_2$.
* `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_simple_lt`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_simple_n_sub_one`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_beta`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_simple_gt`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_eta`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_nu_zero`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda1_nu`: Weyl-orbit values of `typeDLambda1`
  across all $4n - 2$ orbits (`JPA-Toda-mathematics-revised.tex:482-558`).

## Source correspondence

* `JPA-Toda-mathematics-revised.tex:482-558`: explicit pairings $\Lambda \cdot \eta_k$,
  $\Lambda \cdot \nu_k$, and Weyl-orbit values for $\mathbf{v}_1$.

## Formalization Notes

None in this module (the $\mathbf{v}_2$ pairing analysis appears in `TypeDLambda2Pairings.lean` and
`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix RootPairing TauCeti TauCeti.DynkinType
open scoped Matrix

/-! ### 1. Constant Squared Root Length and Basis Eigenvectors $\Lambda_1, \Lambda_2$ -/

section SetupAndEigenvectors

/-- Irreducibility of the complex pinned type-$D_{2n}$ root system for $n \ge 2$. -/
scoped instance instIsIrreducibleTypeDRootSystem (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).IsIrreducible :=
  ((DynkinType.D (2 * n)).hasCartanType_baseChange (typeDValid hn) ℂ).isIrreducible
    (typeDValid hn)

/-- The canonical nonzero squared root length of an invariant form `B` on `typeDRootSystem n hn`,
evaluated at `typeDBeta n hn`. -/
noncomputable def typeDRootSqLen (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) : ℂ :=
  B.form ((typeDRootSystem n hn).root (typeDBeta n hn))
    ((typeDRootSystem n hn).root (typeDBeta n hn))

theorem typeDRootSqLen_ne_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) : typeDRootSqLen n hn B ≠ 0 :=
  B.ne_zero (typeDBeta n hn)

/-- Because $D_{2n}$ ($n \ge 2$) is simply laced and irreducible, every root has the same nonzero
squared length `typeDRootSqLen n hn B` under any `B : (typeDRootSystem n hn).InvariantForm`. -/
theorem typeDRootSystem_invariantForm_apply_eq (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (r : Fin (DynkinType.D (2 * n)).numRoots) :
    B.form ((typeDRootSystem n hn).root r) ((typeDRootSystem n hn).root r) =
      typeDRootSqLen n hn B := by
  have hct := (DynkinType.D (2 * n)).hasCartanType_baseChange (typeDValid hn) ℂ
  obtain ⟨s, _, hs⟩ := B.exists_range_apply_root_root_eq hct (typeDValid hn)
  rw [DynkinType.lacingNumber_D] at hs
  simp only [Int.cast_one, one_mul, Set.pair_eq_singleton] at hs
  have hr : B.form ((typeDRootSystem n hn).root r) ((typeDRootSystem n hn).root r) = s := by
    have hm : B.form ((typeDRootSystem n hn).root r) ((typeDRootSystem n hn).root r) ∈
        ({s} : Set ℂ) := by
      rw [← hs]; exact ⟨r, rfl⟩
    exact Set.mem_singleton_iff.mp hm
  have hb : typeDRootSqLen n hn B = s := by
    have hm : typeDRootSqLen n hn B ∈ ({s} : Set ℂ) := by
      rw [← hs]; exact ⟨typeDBeta n hn, rfl⟩
    exact Set.mem_singleton_iff.mp hm
  exact hr.trans hb.symm

/-- Canonical positive-definite invariant form on `typeDRootSystem n hn`. -/
noncomputable def typeDDefaultInvariantForm (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).InvariantForm :=
  (typeDRootSystem n hn).toInvariantForm

/-- Scaled eigenvector $\Lambda_1$ corresponding to $\mathbf{v}_1$ (`typeDV1`). -/
noncomputable def typeDLambda1 (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    Fin (DynkinType.D (2 * n)).rank → ℂ :=
  (typeDRootSqLen n hn B)⁻¹ •
    ((Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ •
      (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
        (fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k)))

/-- Scaled eigenvector $\Lambda_2$ corresponding to $2\mathbf{v}_2$ (`2 • typeDV2`). -/
noncomputable def typeDLambda2 (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    Fin (DynkinType.D (2 * n)).rank → ℂ :=
  (typeDRootSqLen n hn B)⁻¹ •
    ((Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ •
      (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
        (fun k ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) k)))

theorem typeDLambda1_def (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDLambda1 n hn B = (typeDRootSqLen n hn B)⁻¹ •
      ((Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ •
        (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
          (fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k))) := rfl

theorem typeDLambda2_def (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDLambda2 n hn B = (typeDRootSqLen n hn B)⁻¹ •
      ((Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ •
        (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
          (fun k ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) k))) := rfl

theorem sin_pi_div_two_mul_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.sin (Real.pi / (2 * n)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have h1 : (1 : ℝ) < 2 * n := by exact_mod_cast (by omega : 1 < 2 * n)
  exact div_lt_self Real.pi_pos h1

theorem sin_pi_div_two_mul_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    Real.sin (Real.pi / (2 * n)) ≠ 0 :=
  (sin_pi_div_two_mul_pos hn).ne'

theorem typeDLambda1_mem_eigenspace (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDLambda1 n hn B ∈
      Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)) := by
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  rw [(typeDCarterRoots n hn).carterWeylFun_mem_eigenspace_iff
    ((typeDSigma_weylReflectionLength n hn).trans (typeDRank_eq n).symm)]
  rw [show (Real.pi / n : ℝ) / 2 = Real.pi / (2 * n) by ring]
  exact typeDV1_vecMul n hn

theorem typeDLambda2_mem_eigenspace (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDLambda2 n hn B ∈
      Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)) := by
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  rw [(typeDCarterRoots n hn).carterWeylFun_mem_eigenspace_iff
    ((typeDSigma_weylReflectionLength n hn).trans (typeDRank_eq n).symm)]
  rw [show (Real.pi / n : ℝ) / 2 = Real.pi / (2 * n) by ring]
  have hv2 := typeDV2_vecMul n hn
  have hmul : (fun k ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) k)) =
      (2 : ℂ) • (fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k)) := rfl
  rw [hmul, Matrix.smul_vecMul, hv2, smul_comm]

theorem typeDLambda1_smul_eq (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn) (typeDLambda1 n hn B) =
      Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) • typeDLambda1 n hn B :=
  Module.End.mem_eigenspace_iff.mp (typeDLambda1_mem_eigenspace n hn B)

theorem typeDLambda2_smul_eq (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn) (typeDLambda2 n hn B) =
      Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) • typeDLambda2 n hn B :=
  Module.End.mem_eigenspace_iff.mp (typeDLambda2_mem_eigenspace n hn B)

end SetupAndEigenvectors

/-! ### 2. Cyclotomic Roots-of-Unity Helpers $t = e^{i\pi/(4n)}$ -/

section CyclotomicHelpers

/-- Root of unity $t^z = e^{z i \pi / (4n)}$ used in the type-$D_{2n}$ pairing calculations. -/
noncomputable def tpow (n : ℕ) (z : ℤ) : ℂ :=
  Complex.exp ((z : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I)

theorem tpow_def (n : ℕ) (z : ℤ) :
    tpow n z = Complex.exp ((z : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I) := rfl

theorem tpow_zero (n : ℕ) : tpow n 0 = 1 := by simp [tpow]

theorem tpow_add (n : ℕ) (a b : ℤ) : tpow n (a + b) = tpow n a * tpow n b := by
  simp only [tpow, Int.cast_add, add_mul, Complex.exp_add]

theorem tpow_neg (n : ℕ) (a : ℤ) : tpow n (-a) = (tpow n a)⁻¹ := by
  simp only [tpow, Int.cast_neg, neg_mul, Complex.exp_neg]

theorem norm_tpow (n : ℕ) (z : ℤ) : ‖tpow n z‖ = 1 := by
  have h : (z : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I =
      (((z : ℝ) * (Real.pi / (4 * n)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [tpow, h, Complex.norm_exp_ofReal_mul_I]

theorem tpow_two_mul_n (n : ℕ) (hn : 2 ≤ n) : tpow n (2 * n) = Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((2 * n : ℤ) : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp; ring
  rw [tpow, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem tpow_neg_two_mul_n (n : ℕ) (hn : 2 ≤ n) :
    tpow n (-(2 * n : ℤ)) = -Complex.I := by
  rw [tpow_neg, tpow_two_mul_n n hn, inv_I]

theorem sin_mul_pi_div_eq_tpow (n : ℕ) (k : ℤ) :
    (Real.sin ((k : ℝ) * Real.pi / (2 * n)) : ℂ) =
      (tpow n (2 * k) - tpow n (-(2 * k))) / (2 * Complex.I) := by
  have ha : ((2 * k : ℤ) : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I =
      ((((k : ℝ) * Real.pi / (2 * n)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hb : ((-(2 * k) : ℤ) : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I =
      -((((k : ℝ) * Real.pi / (2 * n)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [tpow, tpow, ha, hb, neg_mul, Complex.exp_mul_I, CarterRoots.exp_neg_mul_I_eq,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hne]
  ring

theorem norm_tpow_sub_tpow_div (n : ℕ) (a b : ℤ) :
    ‖(tpow n a - tpow n b) / (2 * Complex.I)‖ =
      |Real.sin (((a - b : ℤ) : ℝ) * Real.pi / (8 * n))| := by
  let α : ℝ := Real.pi / (4 * n)
  let u : ℝ := ((a + b : ℤ) : ℝ) * α / 2
  let v : ℝ := ((a - b : ℤ) : ℝ) * Real.pi / (8 * n)
  have hv_eq : v = ((a - b : ℤ) : ℝ) * α / 2 := by dsimp [v, α]; ring
  have ha : ((a : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I) =
      (u : ℂ) * Complex.I + (v : ℂ) * Complex.I := by
    rw [hv_eq]; dsimp [u, α]; push_cast; ring
  have hb : ((b : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I) =
      (u : ℂ) * Complex.I - (v : ℂ) * Complex.I := by
    rw [hv_eq]; dsimp [u, α]; push_cast; ring
  have hfact : (tpow n a - tpow n b) / (2 * Complex.I) =
      Complex.exp ((u : ℂ) * Complex.I) * (Real.sin v : ℂ) := by
    rw [tpow, tpow, ha, hb, sub_eq_add_neg ((u : ℂ) * Complex.I),
      Complex.exp_add, Complex.exp_add]
    have hsin : (Complex.exp ((v : ℂ) * Complex.I) -
        Complex.exp (-((v : ℂ) * Complex.I))) / (2 * Complex.I) = (Real.sin v : ℂ) := by
      rw [Complex.exp_mul_I, CarterRoots.exp_neg_mul_I_eq, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
      field_simp [hne]
      ring
    rw [← hsin]
    ring
  rw [hfact, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

theorem norm_tpow_add_tpow_div (n : ℕ) (a b : ℤ) :
    ‖(tpow n a + tpow n b) / (2 * Complex.I)‖ =
      |Real.cos (((a - b : ℤ) : ℝ) * Real.pi / (8 * n))| := by
  let α : ℝ := Real.pi / (4 * n)
  let u : ℝ := ((a + b : ℤ) : ℝ) * α / 2
  let v : ℝ := ((a - b : ℤ) : ℝ) * Real.pi / (8 * n)
  have hv_eq : v = ((a - b : ℤ) : ℝ) * α / 2 := by dsimp [v, α]; ring
  have ha : ((a : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I) =
      (u : ℂ) * Complex.I + (v : ℂ) * Complex.I := by
    rw [hv_eq]; dsimp [u, α]; push_cast; ring
  have hb : ((b : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I) =
      (u : ℂ) * Complex.I - (v : ℂ) * Complex.I := by
    rw [hv_eq]; dsimp [u, α]; push_cast; ring
  have hfact : (tpow n a + tpow n b) / (2 * Complex.I) =
      (-Complex.I) * Complex.exp ((u : ℂ) * Complex.I) * (Real.cos v : ℂ) := by
    rw [tpow, tpow, ha, hb, sub_eq_add_neg ((u : ℂ) * Complex.I),
      Complex.exp_add, Complex.exp_add]
    have hcos : (Complex.exp ((v : ℂ) * Complex.I) +
        Complex.exp (-((v : ℂ) * Complex.I))) / (2 * Complex.I) =
        (-Complex.I) * (Real.cos v : ℂ) := by
      rw [Complex.exp_mul_I, CarterRoots.exp_neg_mul_I_eq, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      have h2 : (Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I +
          ((Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I) =
          (-Complex.I) * (Real.cos v : ℂ) * (2 * Complex.I) := by
        calc (Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I +
              ((Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I)
            = 2 * (Real.cos v : ℂ) := by ring
          _ = -2 * (-1 : ℂ) * (Real.cos v : ℂ) := by ring
          _ = -2 * (Complex.I * Complex.I) * (Real.cos v : ℂ) := by rw [Complex.I_mul_I]
          _ = (-Complex.I) * (Real.cos v : ℂ) * (2 * Complex.I) := by ring
      rw [h2, mul_div_cancel_right₀ _ (by simp : (2 * Complex.I : ℂ) ≠ 0)]
    calc (Complex.exp ((u : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) +
            Complex.exp ((u : ℂ) * Complex.I) * Complex.exp (-((v : ℂ) * Complex.I))) /
          (2 * Complex.I)
        = Complex.exp ((u : ℂ) * Complex.I) *
            ((Complex.exp ((v : ℂ) * Complex.I) +
              Complex.exp (-((v : ℂ) * Complex.I))) / (2 * Complex.I)) := by ring
      _ = Complex.exp ((u : ℂ) * Complex.I) * ((-Complex.I) * (Real.cos v : ℂ)) := by rw [hcos]
      _ = (-Complex.I) * Complex.exp ((u : ℂ) * Complex.I) * (Real.cos v : ℂ) := by ring
  rw [hfact, Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem tpow_sub_exp_mul (n : ℕ) (s0 : ℤ) (hs0 : s0 = 1 ∨ s0 = -1) (M : ℤ) :
    (s0 : ℂ) * tpow n (-s0) * (tpow n M - tpow n (-M)) =
      tpow n (s0 * M - s0) - tpow n (-s0 * M - s0) := by
  rcases hs0 with rfl | rfl
  · simp only [Int.cast_one, one_mul, neg_mul, sub_eq_add_neg, tpow_add]
    ring
  · have h1 : (-(1 : ℤ) * M - -(1 : ℤ)) = -M + 1 := by ring
    have h2 : (-(-(1 : ℤ)) * M - -(1 : ℤ)) = M + 1 := by ring
    have h3 : -(-(1 : ℤ)) = (1 : ℤ) := rfl
    rw [h1, h2, h3]
    simp only [Int.cast_neg, Int.cast_one, tpow_add]
    ring

/-- Parity sign `(-1)^k` as an integer. -/
def altSign (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

theorem altSign_eq_one_or_neg_one (k : ℕ) : altSign k = 1 ∨ altSign k = -1 := by
  dsimp [altSign]; split_ifs <;> simp

theorem altSign_succ (k : ℕ) : altSign (k + 1) = -altSign k := by
  dsimp [altSign]; split_ifs with h1 h2 <;> omega

theorem carterSign_cast_eq (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n)) :
    (typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) =
      if k.val < n then (altSign k.val : ℂ)
      else if k.val = n then (-altSign n : ℂ)
      else (-altSign k.val : ℂ) := by
  rw [CarterRoots.sign_def, typeDCarterRoots_isPlus, typeDCarterIsPlus_def]
  dsimp only [altSign]
  by_cases h1 : k.val < n
  · simp only [h1, ↓reduceIte, decide_eq_true_eq]
    by_cases hp : k.val % 2 = 0 <;> simp [hp]
  · by_cases h2 : k.val = n
    · simp only [h2, lt_irrefl, ↓reduceIte, decide_eq_true_eq]
      by_cases hp : n % 2 = 0
      · simp [hp]
      · simp [show n % 2 = 1 by omega]
    · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
      by_cases hp : k.val % 2 = 0
      · simp [hp]
      · simp [show k.val % 2 = 1 by omega]

end CyclotomicHelpers

/-! ### 3. Explicit Orbit Pairings and Values for $\Lambda_1$ and $\Lambda_2$ -/

section OrbitPairings

theorem typeDLambda1_pairing_carter (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (k : Fin (2 * n)) :
    B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDCarterIdx n hn k)) =
      (typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
        Complex.exp (-((typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
          (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) *
        typeDV1 n k := by
  have hpi : (Real.pi / n : ℝ) / 2 = Real.pi / (2 * n) := by ring
  have hsin : Real.sin ((Real.pi / n) / 2) ≠ 0 := by
    rw [hpi]; exact sin_pi_div_two_mul_ne_zero hn
  have hv1 : (fun m ↦ typeDV1 n (Fin.cast (typeDRank_eq n) m)) ᵥ*
        (typeDCarterRoots n hn).carterMatrix =
      (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ)) •
        (fun m ↦ typeDV1 n (Fin.cast (typeDRank_eq n) m)) := by
    rw [hpi]; exact typeDV1_vecMul n hn
  have hp := (typeDCarterRoots n hn).carterWeyl_pairing_scaled B hsin hv1
    (Fin.cast (typeDRank_eq n).symm k)
  rw [typeDCarterRoots_idx, typeDRootSystem_invariantForm_apply_eq n hn B] at hp
  have hs0 := typeDRootSqLen_ne_zero n hn B
  rw [typeDLambda1, B.form.map_smul, LinearMap.smul_apply, smul_eq_mul, ← hpi, hp]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  field_simp [hs0]

theorem typeDLambda2_pairing_carter (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (k : Fin (2 * n)) :
    B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDCarterIdx n hn k)) =
      (typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
        Complex.exp (-((typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
          (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) *
        (2 * typeDV2 n k) := by
  have hpi : (Real.pi / n : ℝ) / 2 = Real.pi / (2 * n) := by ring
  have hsin : Real.sin ((Real.pi / n) / 2) ≠ 0 := by
    rw [hpi]; exact sin_pi_div_two_mul_ne_zero hn
  have hv2 : (fun m ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) m)) ᵥ*
        (typeDCarterRoots n hn).carterMatrix =
      (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ)) •
        (fun m ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) m)) := by
    rw [hpi]
    have hmul : (fun m ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) m)) =
        (2 : ℂ) • (fun m ↦ typeDV2 n (Fin.cast (typeDRank_eq n) m)) := rfl
    rw [hmul, Matrix.smul_vecMul, typeDV2_vecMul n hn, smul_comm]
  have hp := (typeDCarterRoots n hn).carterWeyl_pairing_scaled B hsin hv2
    (Fin.cast (typeDRank_eq n).symm k)
  rw [typeDCarterRoots_idx, typeDRootSystem_invariantForm_apply_eq n hn B] at hp
  have hs0 := typeDRootSqLen_ne_zero n hn B
  rw [typeDLambda2, B.form.map_smul, LinearMap.smul_apply, smul_eq_mul, ← hpi, hp]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  field_simp [hs0]

theorem norm_exp_neg_carterSign (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n)) :
    ‖(typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
        Complex.exp (-((typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
          (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I))‖ = 1 := by
  rw [Complex.norm_mul]
  have hs : ‖(typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k)‖ = 1 := by
    rw [CarterRoots.sign_def]; split_ifs <;> norm_num
  have he : ‖Complex.exp (-((typeDCarterRoots n hn).sign (Fin.cast (typeDRank_eq n).symm k) *
      (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I))‖ = 1 := by
    rw [CarterRoots.sign_def]
    split_ifs
    · have h : -((1 : ℂ) * (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I) =
          ((-(Real.pi / n / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    · have h : -((-1 : ℂ) * (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I) =
          (((Real.pi / n / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hs, he, mul_one]

theorem typeDLambda1_pairing_simple_lt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk : k < n) :
    B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨k, by omega⟩)) =
      (tpow n (altSign k * (2 * (k + 1 : ℤ)) - altSign k) -
          tpow n (-altSign k * (2 * (k + 1 : ℤ)) - altSign k)) /
        (2 * Complex.I) := by
  have hidx := typeDCarterIdx_lt n hn hk
  have hp := typeDLambda1_pairing_carter n hn B ⟨k, by omega⟩
  rw [hidx, carterSign_cast_eq n hn ⟨k, by omega⟩] at hp
  simp only [hk, ↓reduceIte] at hp
  have hexp : Complex.exp (-((altSign k : ℂ) * (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) =
      tpow n (-altSign k) := by
    rw [tpow]; congr 1; push_cast; ring
  have hv : typeDV1 n ⟨k, by omega⟩ =
      (tpow n (2 * (k + 1 : ℤ)) - tpow n (-(2 * (k + 1 : ℤ)))) / (2 * Complex.I) := by
    have hs : typeDV1 n ⟨k, by omega⟩ =
        (Real.sin (((k + 1 : ℤ) : ℝ) * Real.pi / (2 * n)) : ℂ) := by
      by_cases hk1 : k < n - 1
      · rw [typeDV1_lt n hk1]; push_cast; rfl
      · have hkn : k = n - 1 := by omega
        subst hkn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hsin_one : Real.sin ((n : ℝ) * Real.pi / (2 * n)) = 1 := by
          rw [show (n : ℝ) * Real.pi / (2 * n) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
        rw [typeDV1_n_sub_one n hn, ← Complex.ofReal_one, ← hsin_one]
        congr 2; rw [Int.cast_add, Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]
        push_cast; ring
    rw [hs, sin_mul_pi_div_eq_tpow n (k + 1 : ℤ)]
  rw [hp, hexp, hv, mul_div_assoc', tpow_sub_exp_mul n (altSign k) (altSign_eq_one_or_neg_one k)]

theorem weylOrbitValue_typeDLambda1_simple_lt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk : k < n - 1) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDSimpleIdx n hn ⟨k, by omega⟩) =
      Real.sin ((k + 1 : ℝ) * Real.pi / (2 * n)) := by
  have hidx := typeDCarterIdx_lt n hn (show k < n by omega)
  rw [weylOrbitValue_def, ← hidx, typeDLambda1_pairing_carter, Complex.norm_mul,
    norm_exp_neg_carterSign, one_mul, typeDV1_lt n hk, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have hlt : (k + 1 : ℝ) < 2 * n := by exact_mod_cast (by omega : k + 1 < 2 * n)
  calc
    (k + 1 : ℝ) * Real.pi / (2 * n) = ((k + 1 : ℝ) / (2 * n)) * Real.pi := by ring
    _ < 1 * Real.pi := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt) Real.pi_pos
    _ = Real.pi := one_mul _

theorem weylOrbitValue_typeDLambda1_simple_n_sub_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDSimpleIdx n hn ⟨n - 1, by omega⟩) = 1 := by
  have hidx := typeDCarterIdx_lt n hn (show n - 1 < n by omega)
  rw [weylOrbitValue_def, ← hidx, typeDLambda1_pairing_carter, Complex.norm_mul,
    norm_exp_neg_carterSign, one_mul, typeDV1_n_sub_one n hn, norm_one]

theorem weylOrbitValue_typeDLambda1_beta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDBeta n hn) = 0 := by
  have hidx := typeDCarterIdx_n n hn
  rw [weylOrbitValue_def, ← hidx, typeDLambda1_pairing_carter, typeDV1_n n hn, mul_zero, norm_zero]

theorem weylOrbitValue_typeDLambda1_simple_gt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk1 : n ≤ k) (hk2 : k < 2 * n - 1) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDSimpleIdx n hn ⟨k, by omega⟩) =
      Real.sin ((2 * n - 1 - k : ℝ) * Real.pi / (2 * n)) := by
  have hidx : typeDCarterIdx n hn ⟨k + 1, by omega⟩ = typeDSimpleIdx n hn ⟨k, by omega⟩ := by
    simpa using typeDCarterIdx_gt n hn (by omega : n < k + 1) (by omega : k + 1 < 2 * n)
  rw [weylOrbitValue_def, ← hidx, typeDLambda1_pairing_carter, Complex.norm_mul,
    norm_exp_neg_carterSign, one_mul]
  have hv : typeDV1 n ⟨k + 1, by omega⟩ =
      (Real.sin ((2 * n - 1 - k : ℝ) * Real.pi / (2 * n)) : ℂ) := by
    rw [typeDV1_gt n (by omega : n < k + 1) (by omega : k + 1 < 2 * n)]
    congr 2; push_cast; ring
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have hk_lt : (k : ℝ) + 1 < 2 * n := by exact_mod_cast (by omega : k + 1 < 2 * n)
    have hpos : (0 : ℝ) < 2 * n - 1 - k := by linarith
    positivity
  · have hlt : (2 * (n : ℝ) - 1 - k) < 2 * n := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc
      (2 * (n : ℝ) - 1 - k) * Real.pi / (2 * n) =
          ((2 * (n : ℝ) - 1 - k) / (2 * n)) * Real.pi := by ring
      _ < 1 * Real.pi := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt) Real.pi_pos
      _ = Real.pi := one_mul _

theorem typeDLambda1_pairing_eta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDEta n hn i hi1 hi2)) =
      (tpow n (altSign (n - 1 - i) * (2 * ((n - i : ℕ) : ℤ)) - altSign (n - 1 - i)) -
          tpow n (altSign n * (2 * (n : ℤ) + 1))) /
        (2 * Complex.I) := by
  rw [typeDEta_root_eq_sum n hn i hi1 hi2, map_sum]
  have hIcc : Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
      (Finset.range (i + 1)).image (fun d ↦ ⟨n - 1 - d, by omega⟩) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Fin.le_def, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n - 1 - x.val, by omega, by omega⟩
    · rintro ⟨d, hd, hdx⟩; omega
  rw [hIcc, Finset.sum_image (by
    intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
    have hval := congrArg Fin.val h
    dsimp at hval; omega)]
  have hsum : ∀ m ≤ n - 1,
      (∑ d ∈ Finset.range (m + 1),
        B.form (typeDLambda1 n hn B)
          ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1 - d, by omega⟩))) =
        (tpow n (altSign (n - 1 - m) * (2 * ((n - m : ℕ) : ℤ)) - altSign (n - 1 - m)) -
            tpow n (altSign n * (2 * (n : ℤ) + 1))) /
          (2 * Complex.I) := by
    intro m hm
    induction m with
    | zero =>
      have hidx : (⟨n - 1 - 0, by omega⟩ : Fin (2 * n)) = ⟨n - 1, by omega⟩ :=
        Fin.ext (Nat.sub_zero _)
      rw [zero_add, Finset.range_one, Finset.sum_singleton, hidx,
        typeDLambda1_pairing_simple_lt n hn B (k := n - 1) (by omega)]
      have h1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      have h2 : altSign n = -altSign (n - 1) := by
        have := altSign_succ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at this
      rw [h1, h2]
      simp only [Nat.sub_zero]
      congr 3; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        typeDLambda1_pairing_simple_lt n hn B (k := n - 1 - (m + 1)) (by omega)]
      have h1 : ((n - 1 - (m + 1) : ℕ) : ℤ) + 1 = ((n - (m + 1) : ℕ) : ℤ) := by omega
      have h2 : -altSign (n - 1 - (m + 1)) = altSign (n - 1 - m) := by
        have := altSign_succ (n - 1 - (m + 1))
        rw [show n - 1 - (m + 1) + 1 = n - 1 - m by omega] at this
        linarith
      have h3 : (-altSign (n - 1 - (m + 1))) * (2 * ((n - (m + 1) : ℕ) : ℤ)) -
          altSign (n - 1 - (m + 1)) =
          altSign (n - 1 - m) * (2 * ((n - m : ℕ) : ℤ)) - altSign (n - 1 - m) := by
        have hnm : ((n - (m + 1) : ℕ) : ℤ) = ((n - m : ℕ) : ℤ) - 1 := by omega
        have ha : altSign (n - 1 - (m + 1)) = -altSign (n - 1 - m) := by linarith
        rw [ha, hnm]
        ring
      rw [h1, h3, ← add_div]
      congr 1; ring
  exact hsum i hi2

/-- Parity-dependent angle index $m \in \{1, \dots, n - 1\}$ matching
$|\Lambda_1 \cdot \eta_{n-k}| = \sin(m\pi / (2n))$ for $1 \le k \le n - 1$
(`JPA-Toda-mathematics-revised.tex:510-521`). -/
def etaAngleIdx (n k : ℕ) : ℕ :=
  if n % 2 = 0 then
    if k % 2 = 0 then (n + k) / 2 else (n - k + 1) / 2
  else
    if k % 2 = 0 then (n - k + 1) / 2 else (n + k) / 2

theorem etaAngleIdx_def (n k : ℕ) :
    etaAngleIdx n k =
      if n % 2 = 0 then
        if k % 2 = 0 then (n + k) / 2 else (n - k + 1) / 2
      else
        if k % 2 = 0 then (n - k + 1) / 2 else (n + k) / 2 := rfl

theorem weylOrbitValue_typeDLambda1_eta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDEta n hn i hi1 hi2) =
      Real.sin ((etaAngleIdx n (n - i) : ℝ) * Real.pi / (2 * n)) := by
  rw [weylOrbitValue_def, typeDLambda1_pairing_eta n hn B i hi1 hi2, norm_tpow_sub_tpow_div]
  let k : ℕ := n - i
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ n - 1 := by omega
  have hsub : n - 1 - i = k - 1 := by omega
  have hni : n - i = k := rfl
  rw [hsub, hni]
  have hdiff : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (((altSign (k - 1) * (2 * (k : ℤ)) - altSign (k - 1) -
          altSign n * (2 * (n : ℤ) + 1) : ℤ) : ℝ) * Real.pi / (8 * n)) =
        sgn * ((etaAngleIdx n k : ℝ) * Real.pi / (2 * n)) := by
    dsimp only [altSign, etaAngleIdx]
    by_cases hnp : n % 2 = 0 <;> by_cases hkp : k % 2 = 0
    · have hk1p : ¬ (k - 1) % 2 = 0 := by omega
      have hdiv : (n + k) % 2 = 0 := by omega
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n + k) / 2 : ℕ) * (2 : ℝ) = n + k := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have heq : ((-1 : ℤ) * (2 * (k : ℤ)) - (-1) - (1 : ℤ) * (2 * (n : ℤ) + 1) : ℤ) =
          -(2 * ((n : ℤ) + k)) := by ring
      rw [heq]; push_cast; rw [← hcast]; ring
    · have hk1p : (k - 1) % 2 = 0 := by omega
      have hdiv : (n - k + 1) % 2 = 0 := by omega
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n - k + 1) / 2 : ℕ) * (2 : ℝ) = (n - k + 1 : ℕ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have hle : k ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at hcast
      have heq : ((1 : ℤ) * (2 * (k : ℤ)) - 1 - (1 : ℤ) * (2 * (n : ℤ) + 1) : ℤ) =
          -(2 * ((n : ℤ) - k + 1)) := by ring
      rw [heq]; push_cast; rw [← hcast]; ring
    · have hk1p : ¬ (k - 1) % 2 = 0 := by omega
      have hdiv : (n - k + 1) % 2 = 0 := by omega
      refine ⟨1, Or.inl rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n - k + 1) / 2 : ℕ) * (2 : ℝ) = (n - k + 1 : ℕ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have hle : k ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at hcast
      have heq : ((-1 : ℤ) * (2 * (k : ℤ)) - (-1) - (-1) * (2 * (n : ℤ) + 1) : ℤ) =
          2 * ((n : ℤ) - k + 1) := by ring
      rw [heq]; push_cast; rw [← hcast]; ring
    · have hk1p : (k - 1) % 2 = 0 := by omega
      have hdiv : (n + k) % 2 = 0 := by omega
      refine ⟨1, Or.inl rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n + k) / 2 : ℕ) * (2 : ℝ) = n + k := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have heq : ((1 : ℤ) * (2 * (k : ℤ)) - 1 - (-1) * (2 * (n : ℤ) + 1) : ℤ) =
          2 * ((n : ℤ) + k) := by ring
      rw [heq]; push_cast; rw [← hcast]; ring
  obtain ⟨sgn, hsgn, harg⟩ := hdiff
  rw [harg]
  have hpos : 0 ≤ Real.sin ((etaAngleIdx n k : ℝ) * Real.pi / (2 * n)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hbd : etaAngleIdx n k ≤ n := by dsimp [etaAngleIdx]; split_ifs <;> omega
    have hbdR : (etaAngleIdx n k : ℝ) ≤ 2 * n := by
      exact_mod_cast (by omega : etaAngleIdx n k ≤ 2 * n)
    calc
      (etaAngleIdx n k : ℝ) * Real.pi / (2 * n) = ((etaAngleIdx n k : ℝ) / (2 * n)) * Real.pi := by
        ring
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hbdR)
          Real.pi_pos.le
      _ = Real.pi := one_mul _
  rcases hsgn with rfl | rfl
  · rw [one_mul, abs_of_nonneg hpos]
  · rw [neg_one_mul, Real.sin_neg, abs_neg, abs_of_nonneg hpos]

private lemma typeDLambda1_pairing_simple_n (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n, by omega⟩)) =
      (tpow n (altSign n * (2 * ((n - 1 : ℕ) : ℤ)) - altSign n) -
          tpow n (-altSign n * (2 * ((n - 1 : ℕ) : ℤ)) - altSign n)) /
        (2 * Complex.I) := by
  have hidx : typeDCarterIdx n hn ⟨n + 1, by omega⟩ = typeDSimpleIdx n hn ⟨n, by omega⟩ := by
    simpa using typeDCarterIdx_gt n hn (by omega : n < n + 1) (by omega : n + 1 < 2 * n)
  have hp := typeDLambda1_pairing_carter n hn B ⟨n + 1, by omega⟩
  rw [hidx, carterSign_cast_eq n hn ⟨n + 1, by omega⟩] at hp
  simp only [show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega, ↓reduceIte] at hp
  have hsgn : -altSign (n + 1) = altSign n := by rw [altSign_succ]; ring
  have hexp : Complex.exp (-((-altSign (n + 1) : ℂ) * (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) =
      tpow n (-altSign n) := by
    rw [tpow]; congr 1
    have hsc : ((-altSign (n + 1) : ℤ) : ℂ) = (altSign n : ℂ) := by exact_mod_cast hsgn
    rw [show -(altSign (n + 1) : ℂ) = ((-altSign (n + 1) : ℤ) : ℂ) by push_cast; rfl, hsc]
    push_cast; ring
  have hv : typeDV1 n ⟨n + 1, by omega⟩ =
      (tpow n (2 * ((n - 1 : ℕ) : ℤ)) - tpow n (-(2 * ((n - 1 : ℕ) : ℤ)))) / (2 * Complex.I) := by
    have hs : typeDV1 n ⟨n + 1, by omega⟩ =
        (Real.sin ((((n - 1 : ℕ) : ℤ) : ℝ) * Real.pi / (2 * n)) : ℂ) := by
      rw [typeDV1_gt n (by omega : n < n + 1) (by omega : n + 1 < 2 * n)]
      congr 2; rw [Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
    rw [hs, sin_mul_pi_div_eq_tpow n ((n - 1 : ℕ) : ℤ)]
  have hcast_sgn : -(altSign (n + 1) : ℂ) = (altSign n : ℂ) := by exact_mod_cast hsgn
  rw [hp, hexp, hcast_sgn, hv, mul_div_assoc',
    tpow_sub_exp_mul n (altSign n) (altSign_eq_one_or_neg_one n)]

theorem weylOrbitValue_typeDLambda1_nu_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDNu n hn 0 (Or.inl rfl)) =
      Real.sin (Real.pi / (2 * n)) := by
  have hnu : B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDNu n hn 0 (Or.inl rfl))) =
      B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDEta n hn 1 (by omega) (by omega))) := by
    rw [typeDNu_root_eq_sum, typeDEta_root_eq_sum]
    have hIcc0 : Finset.Icc (⟨n - 1 - 0, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
        {⟨n - 1, by omega⟩} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    have hIcc1 : Finset.Icc (⟨n - 1 - 1, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
        {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have hne : (⟨n - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [hIcc0, Finset.sum_singleton, hIcc1, Finset.sum_pair hne, map_add, map_add]
    have hpair_eq :
        B.form (typeDLambda1 n hn B)
            ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n, by omega⟩)) =
          B.form (typeDLambda1 n hn B)
            ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 2, by omega⟩)) := by
      rw [typeDLambda1_pairing_simple_n n hn B, typeDLambda1_pairing_simple_lt n hn B (by omega)]
      have hpar : altSign (n - 2) = altSign n := by
        dsimp [altSign]; split_ifs with h1 h2 <;> first | rfl | omega
      have hcast : ((n - 2 : ℕ) : ℤ) + 1 = ((n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
      rw [hpar, hcast]
    rw [hpair_eq, add_comm]
  rw [weylOrbitValue_def, hnu, ← weylOrbitValue_def,
    weylOrbitValue_typeDLambda1_eta n hn B 1 (by omega) (by omega)]
  have heta1 : etaAngleIdx n (n - 1) = 1 := by
    dsimp [etaAngleIdx]; split_ifs with h1 h2 h3 <;> omega
  rw [heta1, Nat.cast_one, one_mul]

/-- Parity-dependent angle index $m \in \{2, \dots, n - 1\}$ matching
$|\Lambda_1 \cdot \nu_{n-k}| = \sin(m\pi / (2n))$ for $1 \le k \le n - 2$
(`JPA-Toda-mathematics-revised.tex:538-550`). -/
def nuAngleIdx (n k : ℕ) : ℕ :=
  if n % 2 = 0 then
    if k % 2 = 0 then (n - k + 2) / 2 else (n + k + 1) / 2
  else
    if k % 2 = 0 then (n + k + 1) / 2 else (n - k + 2) / 2

theorem nuAngleIdx_def (n k : ℕ) :
    nuAngleIdx n k =
      if n % 2 = 0 then
        if k % 2 = 0 then (n - k + 2) / 2 else (n + k + 1) / 2
      else
        if k % 2 = 0 then (n + k + 1) / 2 else (n - k + 2) / 2 := rfl

private lemma tpow_four_mul_n (n : ℕ) (hn : 2 ≤ n) : tpow n (4 * n) = -1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((4 * n : ℤ) : ℂ) * ((Real.pi : ℂ) / (4 * n)) * Complex.I =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [tpow, h, Complex.exp_pi_mul_I]

theorem typeDLambda1_pairing_nu (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ n - 1) :
    tpow n (-altSign n * (2 * (n : ℤ))) *
        B.form (typeDLambda1 n hn B)
          ((typeDRootSystem n hn).root (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩))) =
      (tpow n (altSign (n - i - 1) * (2 * ((n - i : ℕ) : ℤ)) -
            altSign (n - i - 1) - altSign n * (2 * (n : ℤ))) +
          tpow n (-3 * altSign n)) /
        (2 * Complex.I) := by
  rw [typeDNu_root_eq_sum, ← typeDEta_root_eq_sum n hn i (by omega) hi2, map_add,
    typeDLambda1_pairing_eta n hn B i (by omega) hi2, typeDLambda1_pairing_simple_n n hn B]
  have hsub1 : n - 1 - i = n - i - 1 := by omega
  rw [hsub1, ← add_div, mul_div_assoc']
  congr 1
  have h4n_neg : tpow n (-4 * (n : ℤ)) = -1 := by
    rw [show (-4 * (n : ℤ)) = -(4 * (n : ℤ)) by ring, tpow_neg, tpow_four_mul_n n hn, inv_neg,
      inv_one]
  have h4n_pos : tpow n (4 * (n : ℤ)) = -1 := tpow_four_mul_n n hn
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases altSign_eq_one_or_neg_one n with hs | hs
  · rw [hs, hcast]
    simp only [neg_mul, one_mul, mul_one]
    rw [mul_add, mul_sub, mul_sub, ← tpow_add, ← tpow_add, ← tpow_add, ← tpow_add]
    have e0 : -(2 * (n : ℤ)) + (altSign (n - i - 1) * (2 * ((n - i : ℕ) : ℤ)) -
          altSign (n - i - 1)) =
        altSign (n - i - 1) * (2 * ((n - i : ℕ) : ℤ)) - altSign (n - i - 1) - 2 * (n : ℤ) := by
      ring
    have e1 : -(2 * (n : ℤ)) + (2 * (n : ℤ) + 1) = 1 := by ring
    have e2 : -(2 * (n : ℤ)) + (2 * ((n : ℤ) - 1) - 1) = -3 := by ring
    have e3 : -(2 * (n : ℤ)) + (-(2 * ((n : ℤ) - 1)) - 1) = -4 * (n : ℤ) + 1 := by ring
    rw [e0, e1, e2, e3, tpow_add n (-4 * (n : ℤ)) 1, h4n_neg]
    ring
  · rw [hs, hcast]
    simp only [neg_mul, neg_neg, one_mul, sub_neg_eq_add]
    have hmul3 : -(3 * (-1 : ℤ)) = 3 := by ring
    rw [hmul3, mul_add, mul_sub, mul_sub, ← tpow_add, ← tpow_add, ← tpow_add, ← tpow_add]
    have e0 : 2 * (n : ℤ) + (altSign (n - i - 1) * (2 * ((n - i : ℕ) : ℤ)) -
          altSign (n - i - 1)) =
        altSign (n - i - 1) * (2 * ((n - i : ℕ) : ℤ)) - altSign (n - i - 1) + 2 * (n : ℤ) := by
      ring
    have e1 : 2 * (n : ℤ) + -(2 * (n : ℤ) + 1) = -1 := by ring
    have e2 : 2 * (n : ℤ) + (-(2 * ((n : ℤ) - 1)) + 1) = 3 := by ring
    have e3 : 2 * (n : ℤ) + (2 * ((n : ℤ) - 1) + 1) = 4 * (n : ℤ) + (-1) := by ring
    rw [e0, e1, e2, e3, tpow_add n (4 * (n : ℤ)) (-1), h4n_pos]
    ring

theorem weylOrbitValue_typeDLambda1_nu (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ n - 1) :
    weylOrbitValue B (typeDLambda1 n hn B) (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩)) =
      Real.sin ((nuAngleIdx n (n - i) : ℝ) * Real.pi / (2 * n)) := by
  rw [weylOrbitValue_def]
  have hn_eq : ‖B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩)))‖ =
      ‖tpow n (-altSign n * (2 * (n : ℤ))) *
        B.form (typeDLambda1 n hn B)
          ((typeDRootSystem n hn).root (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩)))‖ := by
    rw [Complex.norm_mul, norm_tpow, one_mul]
  rw [hn_eq, typeDLambda1_pairing_nu n hn B i hi1 hi2, norm_tpow_add_tpow_div]
  let k : ℕ := n - i
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ n - 2 := by omega
  have hni : n - i = k := rfl
  rw [hni]
  have hdiff : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (((altSign (k - 1) * (2 * (k : ℤ)) - altSign (k - 1) -
          altSign n * (2 * (n : ℤ)) - (-3 * altSign n) : ℤ) : ℝ) * Real.pi / (8 * n)) =
        sgn * (Real.pi / 2 - (nuAngleIdx n k : ℝ) * Real.pi / (2 * n)) := by
    dsimp only [altSign, nuAngleIdx]
    by_cases hnp : n % 2 = 0 <;> by_cases hkp : k % 2 = 0
    · have hk1p : ¬ (k - 1) % 2 = 0 := by omega
      have hdiv : (n - k + 2) % 2 = 0 := by omega
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n - k + 2) / 2 : ℕ) * (2 : ℝ) = (n - k + 2 : ℕ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have hle : k ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_ofNat] at hcast
      have heq : ((-1 : ℤ) * (2 * (k : ℤ)) - (-1) - (1 : ℤ) * (2 * (n : ℤ)) - (-3 * 1) : ℤ) =
          -(4 * (n : ℤ) - 2 * ((n : ℤ) - k + 2)) := by ring
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [heq]; push_cast; rw [← hcast]; field_simp; ring
    · have hk1p : (k - 1) % 2 = 0 := by omega
      have hdiv : (n + k + 1) % 2 = 0 := by omega
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n + k + 1) / 2 : ℕ) * (2 : ℝ) = n + k + 1 := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have heq : ((1 : ℤ) * (2 * (k : ℤ)) - 1 - (1 : ℤ) * (2 * (n : ℤ)) - (-3 * 1) : ℤ) =
          -(4 * (n : ℤ) - 2 * ((n : ℤ) + k + 1)) := by ring
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [heq]; push_cast; rw [← hcast]; field_simp; ring
    · have hk1p : ¬ (k - 1) % 2 = 0 := by omega
      have hdiv : (n + k + 1) % 2 = 0 := by omega
      refine ⟨1, Or.inl rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n + k + 1) / 2 : ℕ) * (2 : ℝ) = n + k + 1 := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have heq : ((-1 : ℤ) * (2 * (k : ℤ)) - (-1) - (-1 : ℤ) * (2 * (n : ℤ)) - (-3 * -1) : ℤ) =
          4 * (n : ℤ) - 2 * ((n : ℤ) + k + 1) := by ring
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [heq]; push_cast; rw [← hcast]; field_simp; ring
    · have hk1p : (k - 1) % 2 = 0 := by omega
      have hdiv : (n - k + 2) % 2 = 0 := by omega
      refine ⟨1, Or.inl rfl, ?_⟩
      simp only [hnp, hkp, hk1p, ↓reduceIte]
      have hcast : ((n - k + 2) / 2 : ℕ) * (2 : ℝ) = (n - k + 2 : ℕ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      have hle : k ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_ofNat] at hcast
      have heq : ((1 : ℤ) * (2 * (k : ℤ)) - 1 - (-1 : ℤ) * (2 * (n : ℤ)) - (-3 * -1) : ℤ) =
          4 * (n : ℤ) - 2 * ((n : ℤ) - k + 2) := by ring
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [heq]; push_cast; rw [← hcast]; field_simp; ring
  obtain ⟨sgn, hsgn, harg⟩ := hdiff
  rw [harg]
  have hpos : 0 ≤ Real.sin ((nuAngleIdx n k : ℝ) * Real.pi / (2 * n)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hbd : nuAngleIdx n k ≤ n := by dsimp [nuAngleIdx]; split_ifs <;> omega
    have hbdR : (nuAngleIdx n k : ℝ) ≤ 2 * n := by
      exact_mod_cast (by omega : nuAngleIdx n k ≤ 2 * n)
    calc
      (nuAngleIdx n k : ℝ) * Real.pi / (2 * n) = ((nuAngleIdx n k : ℝ) / (2 * n)) * Real.pi := by
        ring
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hbdR)
          Real.pi_pos.le
      _ = Real.pi := one_mul _
  rcases hsgn with rfl | rfl
  · rw [one_mul, Real.cos_pi_div_two_sub, abs_of_nonneg hpos]
  · rw [neg_one_mul, Real.cos_neg, Real.cos_pi_div_two_sub, abs_of_nonneg hpos]

end OrbitPairings

end Papers.arxiv_2606_23887

