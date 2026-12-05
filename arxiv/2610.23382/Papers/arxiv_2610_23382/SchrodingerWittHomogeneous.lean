module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev,
   Zarina Shermatova, "Quasi-derivations of the (extended) Schrödinger--Witt algebras",
   arXiv:2610.23382, https://arxiv.org/abs/2610.23382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_23382/README.md.
-/

public import Papers.arxiv_2610_23382.Algebras
public import Papers.arxiv_2610_23382.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Derivations of the Schrödinger--Witt Algebras: Families and Homogeneous Pieces

This module constructs the three non-derivation quasi-derivation families on
$\mathrm{SV}(\varepsilon)$ over $\mathbb{C}$ ($\varepsilon \in \{0, \tfrac{1}{2}\}$) and
classifies all even and odd homogeneous quasi-derivations under standard Lean axioms:

1. **Three families of non-derivation quasi-derivations**: the even maps $\Omega_t, \Psi_t$
   ($t \in \mathbb{Z}$) and odd maps $\Theta_s$ ($s \in \varepsilon + \mathbb{Z}$) together with
   their associated maps $\Omega'_t, \Psi'_t, \Theta'_s$, their homogeneity degrees, and proofs
   that $\Omega_t$, $\Theta_s$, and $\Psi_t$ ($t \neq 0$) are quasi-derivations that are not
   derivations.
2. **Homogeneous quasi-derivations**: complete classification of even homogeneous quasi-derivations
   of degree $j \neq 0$ and degree $0$, and of odd homogeneous quasi-derivations of degree
   $s \in \varepsilon + \mathbb{Z}$, modulo central maps supported on single opposite-degree basis
   elements.

## Main declarations

* `Papers.arxiv_2610_23382.svOmega`, `Papers.arxiv_2610_23382.svOmegaPrime`,
  `Papers.arxiv_2610_23382.svPsi`, `Papers.arxiv_2610_23382.svPsiPrime`,
  `Papers.arxiv_2610_23382.svTheta`, `Papers.arxiv_2610_23382.svThetaPrime`.
* `Papers.arxiv_2610_23382.isQuasiDerivationWith_svOmega`,
  `Papers.arxiv_2610_23382.isQuasiDerivationWith_svPsi`,
  `Papers.arxiv_2610_23382.isQuasiDerivationWith_svTheta`,
  `Papers.arxiv_2610_23382.not_isDeltaDerivation_one_svOmega`,
  `Papers.arxiv_2610_23382.not_isDeltaDerivation_one_svTheta`,
  `Papers.arxiv_2610_23382.not_isDeltaDerivation_one_svPsi`.
* `Papers.arxiv_2610_23382.sv_even_quasiDerivation_of_ne_zero`,
  `Papers.arxiv_2610_23382.sv_even_quasiDerivation_zero`,
  `Papers.arxiv_2610_23382.sv_odd_quasiDerivation`.

## Source correspondence

* Subsection 2.2:
  - Definition & Lemma — `svOmega`, `svOmegaPrime`,
    `svPsi`, `svPsiPrime`, `svTheta`, `svThetaPrime`, `svOmega_zero_eq`, `svPsi_zero_eq`,
    `isHomogeneousLinearMap_svOmega`, `isHomogeneousLinearMap_svPsi`,
    `isHomogeneousLinearMap_svTheta`, `isQuasiDerivationWith_svOmega`,
    `isQuasiDerivationWith_svPsi`, `isQuasiDerivationWith_svTheta`,
    `not_isDeltaDerivation_one_svOmega`, `not_isDeltaDerivation_one_svTheta`,
    `not_isDeltaDerivation_one_svPsi`.
  - Proposition — `sv_even_quasiDerivation_of_ne_zero`,
    `sv_even_quasiDerivation_zero`.
  - Proposition — `sv_odd_quasiDerivation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_23382

/-! ### 1. Basis, Grading, and Adjoint Helpers -/

/-- The canonical basis vector of $\mathrm{SV}(\varepsilon)$ at index `.L m` is $L_m$. -/
lemma svBasis_L {ε : ShiftParam} (m : ℤ) : svBasis ε (.L m) = svL m :=
  (svBasis ε).repr.injective (by simp)

/-- The canonical basis vector of $\mathrm{SV}(\varepsilon)$ at index `.Y n` is $Y_n$. -/
lemma svBasis_Y {ε : ShiftParam} (n : ShiftedInt ε) : svBasis ε (.Y n) = svY n :=
  (svBasis ε).repr.injective (by simp)

/-- The canonical basis vector of $\mathrm{SV}(\varepsilon)$ at index `.M m` is $M_m$. -/
lemma svBasis_M {ε : ShiftParam} (m : ℤ) : svBasis ε (.M m) = svM m :=
  (svBasis ε).repr.injective (by simp)

/-- Two $\mathbb{C}$-linear maps out of $\mathrm{SV}(\varepsilon)$ are equal whenever they agree on
all basis elements $L_m$, $Y_n$, and $M_m$. -/
lemma svLinearMap_ext {ε : ShiftParam} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : SchrodingerWitt ε →ₗ[ℂ] M}
    (hL : ∀ m : ℤ, f (svL m) = g (svL m))
    (hY : ∀ n : ShiftedInt ε, f (svY n) = g (svY n))
    (hM : ∀ m : ℤ, f (svM m) = g (svM m)) : f = g := by
  refine (svBasis ε).ext fun idx ↦ ?_
  rcases idx with m | n | m
  · rw [svBasis_L]; exact hL m
  · rw [svBasis_Y]; exact hY n
  · rw [svBasis_M]; exact hM m

/-- The basis element $L_m$ belongs to the even graded component of degree $m$ in
$\mathrm{SV}(\varepsilon)$. -/
lemma svL_mem_grading' {ε : ShiftParam} (m : ℤ) :
    svL (ε := ε) m ∈ svGrading ε (evenDeg m) :=
  (mem_svGrading_evenDeg m _).mpr ⟨1, 0, by simp⟩

/-- The basis element $M_m$ belongs to the even graded component of degree $m$ in
$\mathrm{SV}(\varepsilon)$. -/
lemma svM_mem_grading' {ε : ShiftParam} (m : ℤ) :
    svM (ε := ε) m ∈ svGrading ε (evenDeg m) :=
  (mem_svGrading_evenDeg m _).mpr ⟨0, 1, by simp⟩

/-- The basis element $Y_n$ belongs to the odd graded component of degree $n$ in
$\mathrm{SV}(\varepsilon)$. -/
lemma svY_mem_grading' {ε : ShiftParam} (n : ShiftedInt ε) :
    svY n ∈ svGrading ε (oddDeg n) :=
  (mem_svGrading_oddDeg n _).mpr ⟨1, by simp⟩

private lemma isHomogeneousLinearMap_sv_of_basis {ε : ShiftParam} {g : GradingGroup}
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hL : ∀ m : ℤ, D (svL m) ∈ svGrading ε (evenDeg m + g))
    (hY : ∀ n : ShiftedInt ε, D (svY n) ∈ svGrading ε (oddDeg n + g))
    (hM : ∀ m : ℤ, D (svM m) ∈ svGrading ε (evenDeg m + g)) :
    IsHomogeneousLinearMap (svGrading ε) g D := by
  rw [isHomogeneousLinearMap_iff]
  intro h x hx
  by_cases hj : ∃ j : ℤ, h = evenDeg j
  · rcases hj with ⟨j, rfl⟩
    rcases (mem_svGrading_evenDeg j x).mp hx with ⟨a, b, rfl⟩
    rw [map_add, map_smul, map_smul]
    exact add_mem (Submodule.smul_mem _ a (hL j)) (Submodule.smul_mem _ b (hM j))
  · by_cases hs : ∃ s : ShiftedInt ε, h = oddDeg s
    · rcases hs with ⟨s, rfl⟩
      rcases (mem_svGrading_oddDeg s x).mp hx with ⟨c, rfl⟩
      rw [map_smul]
      exact Submodule.smul_mem _ c (hY s)
    · push Not at hj hs
      have hx0 : x = 0 :=
        (Submodule.mem_bot ℂ).mp (by rwa [svGrading_eq_bot_of_ne ε h hj hs] at hx)
      rw [hx0, map_zero]
      exact zero_mem _

private lemma mkIsQuasiDerivationWith {ε : ShiftParam}
    {D D' : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hLL : ∀ m n : ℤ,
      ⁅D (svL m), svL (ε := ε) n⁆ + ⁅svL (ε := ε) m, D (svL n)⁆ =
        D' ⁅svL (ε := ε) m, svL (ε := ε) n⁆)
    (hLY : ∀ (m : ℤ) (n : ShiftedInt ε),
      ⁅D (svL m), svY n⁆ + ⁅svL (ε := ε) m, D (svY n)⁆ = D' ⁅svL (ε := ε) m, svY n⁆)
    (hLM : ∀ m n : ℤ,
      ⁅D (svL m), svM (ε := ε) n⁆ + ⁅svL (ε := ε) m, D (svM n)⁆ =
        D' ⁅svL (ε := ε) m, svM (ε := ε) n⁆)
    (hYY : ∀ m n : ShiftedInt ε,
      ⁅D (svY m), svY n⁆ + ⁅svY m, D (svY n)⁆ = D' ⁅svY m, svY n⁆)
    (hYM : ∀ (m : ShiftedInt ε) (n : ℤ),
      ⁅D (svY m), svM (ε := ε) n⁆ + ⁅svY m, D (svM n)⁆ = D' ⁅svY m, svM (ε := ε) n⁆)
    (hMM : ∀ m n : ℤ,
      ⁅D (svM m), svM (ε := ε) n⁆ + ⁅svM (ε := ε) m, D (svM n)⁆ =
        D' ⁅svM (ε := ε) m, svM (ε := ε) n⁆) :
    IsQuasiDerivationWith D D' := by
  rw [isQuasiDerivationWith_iff]
  have hskew {u v : SchrodingerWitt ε}
      (huv : ⁅D u, v⁆ + ⁅u, D v⁆ = D' ⁅u, v⁆) : ⁅D v, u⁆ + ⁅v, D u⁆ = D' ⁅v, u⁆ := by
    rw [← lie_skew (D v) u, ← lie_skew v (D u), ← lie_skew v u, map_neg, ← huv]
    abel
  let B : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LinearMap.mk₂ ℂ (fun x y ↦ ⁅x, y⁆) add_lie (fun c x y ↦ smul_lie c x y)
      lie_add (fun c x y ↦ lie_smul c x y)
  let lhs : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    B.comp D + (B.flip.comp D).flip
  let rhs : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    (LinearMap.compl₂ B LinearMap.id).compr₂ D'
  have heq : lhs = rhs := by
    refine svLinearMap_ext ?_ ?_ ?_
    · intro m; exact svLinearMap_ext (hLL m) (hLY m) (hLM m)
    · intro m; exact svLinearMap_ext (fun n ↦ hskew (hLY n m)) (hYY m) (hYM m)
    · intro m; exact svLinearMap_ext (fun n ↦ hskew (hLM n m)) (fun n ↦ hskew (hYM n m)) (hMM m)
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

private lemma isCentralMap_of_basis {ε : ShiftParam}
    {ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (h : ∀ i : SVBasisIdx ε, ∃ c : ℂ, ζ (svBasis ε i) = c • svM 0) :
    IsCentralMap ζ := by
  rw [isCentralMap_iff]
  have hrange : LinearMap.range ζ ≤ (LieAlgebra.center ℂ (SchrodingerWitt ε)).toSubmodule := by
    rw [← Submodule.map_top, ← (svBasis ε).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change ζ (svBasis ε i) ∈ LieAlgebra.center ℂ (SchrodingerWitt ε)
    exact (mem_sv_center_iff _).mpr (h i)
  intro x
  exact hrange (LinearMap.mem_range_self ζ x)

/-! ### 2. Three New Quasi-Derivation Families -/

/-- The even linear map $\Omega_t$ ($t \in \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$ sending
$L_m \mapsto L_{m+t}$, $Y_n \mapsto \tfrac{1}{2} Y_{n+t}$, and $M_m \mapsto 0$. -/
noncomputable def svOmega {ε : ShiftParam} (t : ℤ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => svL (m + t)
    | .Y n => (1 / 2 : ℂ) • svY (shiftByInt t n)
    | .M _ => 0

/-- The linear map $\Omega'_t$ ($t \in \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$ associated with
$\Omega_t$, sending $L_m \mapsto 2 L_{m+t}$, $Y_n \mapsto \tfrac{3}{2} Y_{n+t}$, and
$M_m \mapsto M_{m+t}$. -/
noncomputable def svOmegaPrime {ε : ShiftParam} (t : ℤ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => (2 : ℂ) • svL (m + t)
    | .Y n => (3 / 2 : ℂ) • svY (shiftByInt t n)
    | .M m => svM (m + t)

/-- The even linear map $\Psi_t$ ($t \in \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$ sending
$L_m \mapsto m M_{m+t}$, $Y_n \mapsto 0$, and $M_m \mapsto 0$. -/
noncomputable def svPsi {ε : ShiftParam} (t : ℤ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => (m : ℂ) • svM (m + t)
    | .Y _ => 0
    | .M _ => 0

/-- The linear map $\Psi'_t$ ($t \in \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$ associated with
$\Psi_t$, sending $L_m \mapsto (m + t) M_{m+t}$, $Y_n \mapsto 0$, and $M_m \mapsto 0$. -/
noncomputable def svPsiPrime {ε : ShiftParam} (t : ℤ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => ((m + t : ℤ) : ℂ) • svM (m + t)
    | .Y _ => 0
    | .M _ => 0

/-- The odd linear map $\Theta_s$ ($s \in \varepsilon + \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$
sending $L_m \mapsto Y_{m+s}$, $Y_n \mapsto M_{n+s}$, and $M_m \mapsto 0$. -/
noncomputable def svTheta {ε : ShiftParam} (s : ShiftedInt ε) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => svY (shiftByInt m s)
    | .Y n => svM (addShiftedInt n s)
    | .M _ => 0

/-- The linear map $\Theta'_s$ ($s \in \varepsilon + \mathbb{Z}$) on $\mathrm{SV}(\varepsilon)$
associated with $\Theta_s$, sending $L_m \mapsto \tfrac{3}{2} Y_{m+s}$,
$Y_n \mapsto 2 M_{n+s}$, and $M_m \mapsto 0$. -/
noncomputable def svThetaPrime {ε : ShiftParam} (s : ShiftedInt ε) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => (3 / 2 : ℂ) • svY (shiftByInt m s)
    | .Y n => (2 : ℂ) • svM (addShiftedInt n s)
    | .M _ => 0

/-- Evaluation of `svOmega t` on `svL m`. -/
@[simp, grind =] theorem svOmega_svL {ε : ShiftParam} (t m : ℤ) :
    svOmega (ε := ε) t (svL m) = svL (m + t) := by
  rw [← svBasis_L, svOmega, Module.Basis.constr_basis]

/-- Evaluation of `svOmega t` on `svY n`. -/
@[simp, grind =] theorem svOmega_svY {ε : ShiftParam} (t : ℤ) (n : ShiftedInt ε) :
    svOmega t (svY n) = (1 / 2 : ℂ) • svY (shiftByInt t n) := by
  rw [← svBasis_Y, svOmega, Module.Basis.constr_basis]

/-- Evaluation of `svOmega t` on `svM m`. -/
@[simp, grind =] theorem svOmega_svM {ε : ShiftParam} (t m : ℤ) :
    svOmega (ε := ε) t (svM m) = 0 := by
  rw [← svBasis_M, svOmega, Module.Basis.constr_basis]

/-- Evaluation of `svOmegaPrime t` on `svL m`. -/
@[simp, grind =] theorem svOmegaPrime_svL {ε : ShiftParam} (t m : ℤ) :
    svOmegaPrime (ε := ε) t (svL m) = (2 : ℂ) • svL (m + t) := by
  rw [← svBasis_L, svOmegaPrime, Module.Basis.constr_basis]

/-- Evaluation of `svOmegaPrime t` on `svY n`. -/
@[simp, grind =] theorem svOmegaPrime_svY {ε : ShiftParam} (t : ℤ) (n : ShiftedInt ε) :
    svOmegaPrime t (svY n) = (3 / 2 : ℂ) • svY (shiftByInt t n) := by
  rw [← svBasis_Y, svOmegaPrime, Module.Basis.constr_basis]

/-- Evaluation of `svOmegaPrime t` on `svM m`. -/
@[simp, grind =] theorem svOmegaPrime_svM {ε : ShiftParam} (t m : ℤ) :
    svOmegaPrime (ε := ε) t (svM m) = svM (m + t) := by
  rw [← svBasis_M, svOmegaPrime, Module.Basis.constr_basis]

/-- Evaluation of `svPsi t` on `svL m`. -/
@[simp, grind =] theorem svPsi_svL {ε : ShiftParam} (t m : ℤ) :
    svPsi (ε := ε) t (svL m) = (m : ℂ) • svM (m + t) := by
  rw [← svBasis_L, svPsi, Module.Basis.constr_basis]

/-- Evaluation of `svPsi t` on `svY n`. -/
@[simp, grind =] theorem svPsi_svY {ε : ShiftParam} (t : ℤ) (n : ShiftedInt ε) :
    svPsi t (svY n) = 0 := by
  rw [← svBasis_Y, svPsi, Module.Basis.constr_basis]

/-- Evaluation of `svPsi t` on `svM m`. -/
@[simp, grind =] theorem svPsi_svM {ε : ShiftParam} (t m : ℤ) :
    svPsi (ε := ε) t (svM m) = 0 := by
  rw [← svBasis_M, svPsi, Module.Basis.constr_basis]

/-- Evaluation of `svPsiPrime t` on `svL m`. -/
@[simp, grind =] theorem svPsiPrime_svL {ε : ShiftParam} (t m : ℤ) :
    svPsiPrime (ε := ε) t (svL m) = ((m + t : ℤ) : ℂ) • svM (m + t) := by
  rw [← svBasis_L, svPsiPrime, Module.Basis.constr_basis]

/-- Evaluation of `svPsiPrime t` on `svY n`. -/
@[simp, grind =] theorem svPsiPrime_svY {ε : ShiftParam} (t : ℤ) (n : ShiftedInt ε) :
    svPsiPrime t (svY n) = 0 := by
  rw [← svBasis_Y, svPsiPrime, Module.Basis.constr_basis]

/-- Evaluation of `svPsiPrime t` on `svM m`. -/
@[simp, grind =] theorem svPsiPrime_svM {ε : ShiftParam} (t m : ℤ) :
    svPsiPrime (ε := ε) t (svM m) = 0 := by
  rw [← svBasis_M, svPsiPrime, Module.Basis.constr_basis]

/-- Evaluation of `svTheta s` on `svL m`. -/
@[simp, grind =] theorem svTheta_svL {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    svTheta s (svL m) = svY (shiftByInt m s) := by
  rw [← svBasis_L, svTheta, Module.Basis.constr_basis]

/-- Evaluation of `svTheta s` on `svY n`. -/
@[simp, grind =] theorem svTheta_svY {ε : ShiftParam} (s n : ShiftedInt ε) :
    svTheta s (svY n) = svM (addShiftedInt n s) := by
  rw [← svBasis_Y, svTheta, Module.Basis.constr_basis]

/-- Evaluation of `svTheta s` on `svM m`. -/
@[simp, grind =] theorem svTheta_svM {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    svTheta s (svM m) = 0 := by
  rw [← svBasis_M, svTheta, Module.Basis.constr_basis]

/-- Evaluation of `svThetaPrime s` on `svL m`. -/
@[simp, grind =] theorem svThetaPrime_svL {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    svThetaPrime s (svL m) = (3 / 2 : ℂ) • svY (shiftByInt m s) := by
  rw [← svBasis_L, svThetaPrime, Module.Basis.constr_basis]

/-- Evaluation of `svThetaPrime s` on `svY n`. -/
@[simp, grind =] theorem svThetaPrime_svY {ε : ShiftParam} (s n : ShiftedInt ε) :
    svThetaPrime s (svY n) = (2 : ℂ) • svM (addShiftedInt n s) := by
  rw [← svBasis_Y, svThetaPrime, Module.Basis.constr_basis]

/-- Evaluation of `svThetaPrime s` on `svM m`. -/
@[simp, grind =] theorem svThetaPrime_svM {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    svThetaPrime s (svM m) = 0 := by
  rw [← svBasis_M, svThetaPrime, Module.Basis.constr_basis]

/-- At degree $0$, $\Omega_0 = \mathrm{Id} - \tfrac{1}{2} D_3$. -/
theorem svOmega_zero_eq {ε : ShiftParam} :
    svOmega (ε := ε) 0 =
      LinearMap.id - (1 / 2 : ℂ) • (svD3 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) := by
  refine svLinearMap_ext (fun m ↦ by simp) (fun n ↦ ?_) (fun m ↦ ?_)
  · change svOmega 0 (svY n) = svY n - (1 / 2 : ℂ) • svD3 ε (svY n)
    rw [svOmega_svY, shiftByInt_zero, svD3_svY]
    refine eq_sub_of_add_eq ?_
    rw [← add_smul]; norm_num
  · change svOmega 0 (svM m) = svM m - (1 / 2 : ℂ) • svD3 ε (svM m)
    rw [svOmega_svM, svD3_svM, smul_smul]
    norm_num

/-- At degree $0$, $\Psi_0 = D_2$. -/
theorem svPsi_zero_eq {ε : ShiftParam} :
    svPsi (ε := ε) 0 = (svD2 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
  svLinearMap_ext (fun m ↦ by simp) (fun n ↦ by simp) (fun m ↦ by simp)

/-- The map $\Omega_t$ is homogeneous of even degree $t$. -/
theorem isHomogeneousLinearMap_svOmega {ε : ShiftParam} (t : ℤ) :
    IsHomogeneousLinearMap (svGrading ε) (evenDeg t) (svOmega t) := by
  refine isHomogeneousLinearMap_sv_of_basis (fun m ↦ ?_) (fun n ↦ ?_) (fun m ↦ ?_)
  · rw [svOmega_svL, evenDeg_add_evenDeg]; exact svL_mem_grading' (m + t)
  · rw [svOmega_svY, oddDeg_add_evenDeg]
    exact Submodule.smul_mem _ _ (svY_mem_grading' _)
  · rw [svOmega_svM]; exact zero_mem _

/-- The map $\Psi_t$ is homogeneous of even degree $t$. -/
theorem isHomogeneousLinearMap_svPsi {ε : ShiftParam} (t : ℤ) :
    IsHomogeneousLinearMap (svGrading ε) (evenDeg t) (svPsi t) := by
  refine isHomogeneousLinearMap_sv_of_basis (fun m ↦ ?_) (fun n ↦ ?_) (fun m ↦ ?_)
  · rw [svPsi_svL, evenDeg_add_evenDeg]
    exact Submodule.smul_mem _ _ (svM_mem_grading' (m + t))
  · rw [svPsi_svY]; exact zero_mem _
  · rw [svPsi_svM]; exact zero_mem _

/-- The map $\Theta_s$ is homogeneous of odd degree $s$. -/
theorem isHomogeneousLinearMap_svTheta {ε : ShiftParam} (s : ShiftedInt ε) :
    IsHomogeneousLinearMap (svGrading ε) (oddDeg s) (svTheta s) := by
  refine isHomogeneousLinearMap_sv_of_basis (fun m ↦ ?_) (fun n ↦ ?_) (fun m ↦ ?_)
  · rw [svTheta_svL, evenDeg_add_oddDeg]; exact svY_mem_grading' _
  · rw [svTheta_svY, oddDeg_add_oddDeg]; exact svM_mem_grading' _
  · rw [svTheta_svM]; exact zero_mem _

/-- For every $t \in \mathbb{Z}$, $\Omega_t$ is a quasi-derivation of $\mathrm{SV}(\varepsilon)$
with associated map $\Omega'_t$. -/
theorem isQuasiDerivationWith_svOmega {ε : ShiftParam} (t : ℤ) :
    IsQuasiDerivationWith (svOmega (ε := ε) t) (svOmegaPrime (ε := ε) t) := by
  refine mkIsQuasiDerivationWith (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_)
    (fun m n ↦ ?_) (fun m n ↦ by simp) (fun m n ↦ by simp)
  · simp only [svOmega_svL, sv_lie_L_L, map_smul, svOmegaPrime_svL, smul_smul]
    rw [show m + t + n = m + n + t by omega, show m + (n + t) = m + n + t by omega, ← add_smul]
    congr 1; push_cast; ring
  · simp only [svOmega_svL, svOmega_svY, sv_lie_L_Y, lie_smul, map_smul, svOmegaPrime_svY,
      shiftByInt_shiftByInt, val_shiftByInt, smul_smul]
    rw [show m + t = t + m by omega, ← add_smul]
    congr 1; push_cast; ring
  · simp only [svOmega_svL, svOmega_svM, sv_lie_L_M, lie_zero, add_zero, map_smul,
      svOmegaPrime_svM]
    rw [show m + t + n = m + n + t by omega]
  · simp only [svOmega_svY, smul_lie, lie_smul, sv_lie_Y_Y, map_smul, svOmegaPrime_svM,
      addShiftedInt_shiftByInt_left, addShiftedInt_shiftByInt_right, val_shiftByInt, smul_smul]
    rw [show t + addShiftedInt m n = addShiftedInt m n + t by omega, ← add_smul]
    congr 1; ring

/-- For every $t \in \mathbb{Z}$, $\Psi_t$ is a quasi-derivation of $\mathrm{SV}(\varepsilon)$
with associated map $\Psi'_t$. -/
theorem isQuasiDerivationWith_svPsi {ε : ShiftParam} (t : ℤ) :
    IsQuasiDerivationWith (svPsi (ε := ε) t) (svPsiPrime (ε := ε) t) := by
  refine mkIsQuasiDerivationWith (fun m n ↦ ?_) (fun m n ↦ by simp) (fun m n ↦ by simp)
    (fun m n ↦ by simp) (fun m n ↦ by simp) (fun m n ↦ by simp)
  simp only [svPsi_svL, smul_lie, lie_smul, sv_lie_M_L, sv_lie_L_M, sv_lie_L_L, map_smul,
    svPsiPrime_svL, smul_smul]
  rw [show m + t + n = m + n + t by omega, show m + (n + t) = m + n + t by omega, ← add_smul]
  congr 1; push_cast; ring

/-- For every $s \in \varepsilon + \mathbb{Z}$, $\Theta_s$ is a quasi-derivation of
$\mathrm{SV}(\varepsilon)$ with associated map $\Theta'_s$. -/
theorem isQuasiDerivationWith_svTheta {ε : ShiftParam} (s : ShiftedInt ε) :
    IsQuasiDerivationWith (svTheta s) (svThetaPrime s) := by
  refine mkIsQuasiDerivationWith (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ by simp)
    (fun m n ↦ by simp) (fun m n ↦ by simp) (fun m n ↦ by simp)
  · simp only [svTheta_svL, sv_lie_Y_L, sv_lie_L_Y, sv_lie_L_L, map_smul, svThetaPrime_svL,
      shiftByInt_shiftByInt, val_shiftByInt, smul_smul]
    rw [show n + m = m + n by omega, ← add_smul]
    congr 1; ring
  · simp only [svTheta_svL, svTheta_svY, sv_lie_Y_Y, sv_lie_L_M, sv_lie_L_Y, map_smul,
      svThetaPrime_svY, addShiftedInt_shiftByInt_left, val_shiftByInt, smul_smul]
    rw [addShiftedInt_comm s n, ← add_smul]
    congr 1; rw [cast_addShiftedInt]; ring

/-- For every $t \in \mathbb{Z}$, $\Omega_t$ is not a derivation of $\mathrm{SV}(\varepsilon)$. -/
theorem not_isDeltaDerivation_one_svOmega {ε : ShiftParam} (t : ℤ) :
    ¬ LieAlgebra.IsDeltaDerivation (1 : ℂ) (svOmega (ε := ε) t) := by
  rw [(isQuasiDerivationWith_svOmega (ε := ε) t).isDeltaDerivation_one_iff_eq
    (sv_derivedSeries_one_eq_top ε)]
  intro h
  have hm := LinearMap.congr_fun h (svM 0)
  simp only [svOmegaPrime_svM, svOmega_svM, zero_add] at hm
  exact svM_ne_zero t hm

/-- For every $s \in \varepsilon + \mathbb{Z}$, $\Theta_s$ is not a derivation of
$\mathrm{SV}(\varepsilon)$. -/
theorem not_isDeltaDerivation_one_svTheta {ε : ShiftParam} (s : ShiftedInt ε) :
    ¬ LieAlgebra.IsDeltaDerivation (1 : ℂ) (svTheta s) := by
  rw [(isQuasiDerivationWith_svTheta s).isDeltaDerivation_one_iff_eq
    (sv_derivedSeries_one_eq_top ε)]
  intro h
  have hl := LinearMap.congr_fun h (svL 0)
  simp only [svThetaPrime_svL, svTheta_svL, shiftByInt_zero] at hl
  have hsub : ((3 / 2 : ℂ) - 1) • svY s = 0 := by
    rw [sub_smul, one_smul, hl, sub_self]
  exact svY_ne_zero s ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- For every nonzero $t \in \mathbb{Z}$, $\Psi_t$ is not a derivation of
$\mathrm{SV}(\varepsilon)$. -/
theorem not_isDeltaDerivation_one_svPsi {ε : ShiftParam} {t : ℤ} (ht : t ≠ 0) :
    ¬ LieAlgebra.IsDeltaDerivation (1 : ℂ) (svPsi (ε := ε) t) := by
  rw [(isQuasiDerivationWith_svPsi (ε := ε) t).isDeltaDerivation_one_iff_eq
    (sv_derivedSeries_one_eq_top ε)]
  intro h
  have hl := LinearMap.congr_fun h (svL 0)
  simp only [svPsiPrime_svL, svPsi_svL, zero_add, Int.cast_zero, zero_smul] at hl
  exact svM_ne_zero t ((smul_eq_zero.mp hl).resolve_left (Int.cast_ne_zero.mpr ht))

/-! ### 3. Even Homogeneous Quasi-Derivations -/

/-- Linear independence of $L_k$ and $M_k$ in $\mathrm{SV}(\varepsilon)$: equality of two linear
combinations $a_1 L_k + b_1 M_k = a_2 L_k + b_2 M_k$ forces $a_1 = a_2$ and $b_1 = b_2$. -/
lemma eq_of_svL_svM_eq {ε : ShiftParam} {k : ℤ} {a₁ b₁ a₂ b₂ : ℂ}
    (h : a₁ • svL (ε := ε) k + b₁ • svM k = a₂ • svL k + b₂ • svM k) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · simpa using congrArg (fun u ↦ (svBasis ε).repr u (.L k)) h
  · simpa using congrArg (fun u ↦ (svBasis ε).repr u (.M k)) h

private lemma eq_of_svM_eq_svL_svM {ε : ShiftParam} {k : ℤ} {b₁ a₂ b₂ : ℂ}
    (h : b₁ • svM (ε := ε) k = a₂ • svL k + b₂ • svM k) :
    0 = a₂ ∧ b₁ = b₂ :=
  eq_of_svL_svM_eq (a₁ := 0) (by rw [zero_smul, zero_add]; exact h)

private lemma eq_of_svM_eq {ε : ShiftParam} {k : ℤ} {b₁ b₂ : ℂ}
    (h : b₁ • svM (ε := ε) k = b₂ • svM k) : b₁ = b₂ := by
  simpa using congrArg (fun u ↦ (svBasis ε).repr u (.M k)) h

/-- Scalar multiples of a single odd basis vector $Y_s$ in $\mathrm{SV}(\varepsilon)$ have equal
coefficients whenever they are equal. -/
lemma eq_of_svY_eq {ε : ShiftParam} {s : ShiftedInt ε} {c₁ c₂ : ℂ}
    (h : c₁ • svY s = c₂ • svY s) : c₁ = c₂ := by
  simpa using congrArg (fun u ↦ (svBasis ε).repr u (.Y s)) h

private lemma even_hom_svL {ε : ShiftParam} {j : ℤ}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) F) (m : ℤ) :
    F (svL m) =
      (svBasis ε).repr (F (svL m)) (.L (m + j)) • svL (m + j) +
        (svBasis ε).repr (F (svL m)) (.M (m + j)) • svM (m + j) := by
  have hm : F (svL m) ∈ svGrading ε (evenDeg (m + j)) := by
    rw [← evenDeg_add_evenDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svL_mem_grading' m)
  rcases (mem_svGrading_evenDeg (m + j) _).mp hm with ⟨u, v, huv⟩
  have hu : (svBasis ε).repr (F (svL m)) (.L (m + j)) = u := by simp [huv]
  have hv : (svBasis ε).repr (F (svL m)) (.M (m + j)) = v := by simp [huv]
  rw [hu, hv, huv]

private lemma even_hom_svM {ε : ShiftParam} {j : ℤ}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) F) (m : ℤ) :
    F (svM m) =
      (svBasis ε).repr (F (svM m)) (.L (m + j)) • svL (m + j) +
        (svBasis ε).repr (F (svM m)) (.M (m + j)) • svM (m + j) := by
  have hm : F (svM m) ∈ svGrading ε (evenDeg (m + j)) := by
    rw [← evenDeg_add_evenDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svM_mem_grading' m)
  rcases (mem_svGrading_evenDeg (m + j) _).mp hm with ⟨u, v, huv⟩
  have hu : (svBasis ε).repr (F (svM m)) (.L (m + j)) = u := by simp [huv]
  have hv : (svBasis ε).repr (F (svM m)) (.M (m + j)) = v := by simp [huv]
  rw [hu, hv, huv]

private lemma even_hom_svY {ε : ShiftParam} {j : ℤ}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) F) (n : ShiftedInt ε) :
    F (svY n) =
      (svBasis ε).repr (F (svY n)) (.Y (shiftByInt j n)) • svY (shiftByInt j n) := by
  have hn : F (svY n) ∈ svGrading ε (oddDeg (shiftByInt j n)) := by
    rw [← oddDeg_add_evenDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svY_mem_grading' n)
  rcases (mem_svGrading_oddDeg (shiftByInt j n) _).mp hn with ⟨u, hu⟩
  have hu' : (svBasis ε).repr (F (svY n)) (.Y (shiftByInt j n)) = u := by simp [hu]
  rw [hu', hu]

private lemma sv_even_quasiDerivation_params {ε : ShiftParam} (j : ℤ)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) D) :
    ∃ α β β₁ β₂ ρ : ℂ,
      (j : ℂ) * ρ = 0 ∧
      (∀ m : ℤ, ∃ b₀ : ℂ, D (svL m) = (α + β * (m : ℂ)) • svL (m + j) + b₀ • svM (m + j) ∧
        (m ≠ -j → b₀ = β₁ + β₂ * (m : ℂ))) ∧
      (∀ n : ShiftedInt ε, D (svY n) = (α / 2 + β * (n : ℂ) + ρ) • svY (shiftByInt j n)) ∧
      (∀ m : ℤ, ∃ e₀ : ℂ, D (svM m) = e₀ • svM (m + j) ∧
        (m ≠ -j → e₀ = β * (m : ℂ) + 2 * ρ)) := by
  obtain ⟨D', hDD'⟩ := isQuasiDerivation_iff.mp hD
  have hhom' : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) D' :=
    hDD'.isHomogeneousLinearMap_right (svGrading ε) (sv_derivedSeries_one_eq_top ε) hhom
  let a : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svL m)) (.L (m + j))
  let b : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svL m)) (.M (m + j))
  let c : ShiftedInt ε → ℂ := fun n ↦ (svBasis ε).repr (D (svY n)) (.Y (shiftByInt j n))
  let d : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svM m)) (.L (m + j))
  let e : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svM m)) (.M (m + j))
  let a' : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D' (svL m)) (.L (m + j))
  let b' : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D' (svL m)) (.M (m + j))
  let d' : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D' (svM m)) (.L (m + j))
  let e' : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D' (svM m)) (.M (m + j))
  have hDL : ∀ m : ℤ, D (svL m) = a m • svL (m + j) + b m • svM (m + j) := even_hom_svL hhom
  have hDM : ∀ m : ℤ, D (svM m) = d m • svL (m + j) + e m • svM (m + j) := even_hom_svM hhom
  have hDY : ∀ n : ShiftedInt ε, D (svY n) = c n • svY (shiftByInt j n) := even_hom_svY hhom
  have hD'L : ∀ m : ℤ, D' (svL m) = a' m • svL (m + j) + b' m • svM (m + j) := even_hom_svL hhom'
  have hD'M : ∀ m : ℤ, D' (svM m) = d' m • svL (m + j) + e' m • svM (m + j) := even_hom_svM hhom'
  have hd_zero : ∀ n : ℤ, d n = 0 := fun n ↦ by
    obtain ⟨m, hm⟩ := exists_shiftedInt_ne ε (((n + j : ℤ) : ℂ) / 2)
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svY m) (svM n)
    rw [hDY m, hDM n, sv_lie_Y_M, map_zero, smul_lie, sv_lie_Y_M, smul_zero, zero_add,
      lie_add, lie_smul, lie_smul, sv_lie_Y_L, sv_lie_Y_M, smul_zero, add_zero,
      smul_smul] at hrel
    have hmul : d n * ((m : ℂ) - ((n + j : ℤ) : ℂ) / 2) = 0 :=
      eq_of_svY_eq (by simpa using hrel)
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hm)
  have hDM0 : ∀ n : ℤ, D (svM n) = e n • svM (n + j) := fun n ↦ by simp [hDM n, hd_zero n]
  have hLM_rel : ∀ m n : ℤ, (n : ℂ) * d' (m + n) = 0 ∧
      ((n + j : ℤ) : ℂ) * e n + (n : ℂ) * a m = (n : ℂ) * e' (m + n) := fun m n ↦ by
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svL m) (svM n)
    rw [hDL m, hDM0 n, sv_lie_L_M, map_smul, hD'M (m + n)] at hrel
    simp only [add_lie, smul_lie, lie_smul, sv_lie_L_M, sv_lie_M_M, smul_zero, add_zero,
      smul_add, smul_smul] at hrel
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega,
      ← add_smul] at hrel
    have hpair := eq_of_svM_eq_svL_svM hrel
    exact ⟨by linear_combination hpair.1, by linear_combination -hpair.2⟩
  have hd'_zero : ∀ k : ℤ, d' k = 0 := fun k ↦ by
    have h1 := (hLM_rel (k - 1) 1).1
    rw [show k - 1 + 1 = k by omega] at h1
    simpa using h1
  have hD'M0 : ∀ k : ℤ, D' (svM k) = e' k • svM (k + j) := fun k ↦ by simp [hD'M k, hd'_zero k]
  have hLL_rel : ∀ m n : ℤ,
      (((m : ℂ) - (n : ℂ) + (j : ℂ)) * a m + ((m : ℂ) - (n : ℂ) - (j : ℂ)) * a n =
        ((m : ℂ) - (n : ℂ)) * a' (m + n)) ∧
      (((m + j : ℤ) : ℂ) * b m - ((n + j : ℤ) : ℂ) * b n =
        ((m : ℂ) - (n : ℂ)) * b' (m + n)) := fun m n ↦ by
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svL m) (svL n)
    rw [hDL m, hDL n, sv_lie_L_L, map_smul, hD'L (m + n)] at hrel
    simp only [add_lie, lie_add, smul_lie, lie_smul, sv_lie_L_L, sv_lie_M_L, sv_lie_L_M,
      smul_add, smul_smul] at hrel
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hrel
    have hrew :
        (a m * (((m + j : ℤ) : ℂ) - (n : ℂ)) + a n * ((m : ℂ) - ((n + j : ℤ) : ℂ))) •
            svL (ε := ε) (m + n + j) +
          (b m * ((m + j : ℤ) : ℂ) + b n * -((n + j : ℤ) : ℂ)) • svM (m + n + j) =
        (((m : ℂ) - (n : ℂ)) * a' (m + n)) • svL (m + n + j) +
          (((m : ℂ) - (n : ℂ)) * b' (m + n)) • svM (m + n + j) := by
      rw [add_smul, add_smul, ← hrel]
      abel
    obtain ⟨h1, h2⟩ := eq_of_svL_svM_eq hrew
    push_cast at h1
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  obtain ⟨α, β, ha, _⟩ := witt_functional_eq (j : ℂ) a a' (fun m n ↦ (hLL_rel m n).1)
  obtain ⟨β₁, β₂, hb, _⟩ := zero_functional_eq j b b' (fun m n ↦ (hLL_rel m n).2)
  let ρ : ℂ := ((1 + j : ℤ) : ℂ) * (e 1 - β) / 2
  have he' : ∀ k : ℤ, e' k = α + β * ((k + j : ℤ) : ℂ) + 2 * ρ := fun k ↦ by
    have h1 := (hLM_rel (k - 1) 1).2
    rw [show k - 1 + 1 = k by omega, ha (k - 1)] at h1
    dsimp only [ρ]
    push_cast at h1 ⊢
    linear_combination -h1
  have hjρ : (j : ℂ) * ρ = 0 := by
    have hnj := (hLM_rel 0 (-j)).2
    rw [zero_add, ha 0, he' (-j)] at hnj
    push_cast at hnj
    linear_combination hnj / 2
  have he : ∀ n : ℤ, n ≠ -j → e n = β * (n : ℂ) + 2 * ρ := fun n hn ↦ by
    have hm0 := (hLM_rel 0 n).2
    rw [zero_add, ha 0, he' n] at hm0
    push_cast at hm0
    have hmul : ((n + j : ℤ) : ℂ) * (e n - (β * (n : ℂ) + 2 * ρ)) = 0 := by
      push_cast
      linear_combination hm0 - 2 * hjρ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr (by omega)))
  have hYY_rel : ∀ m n : ShiftedInt ε,
      ((m : ℂ) - (n : ℂ) + (j : ℂ)) * c m + ((m : ℂ) - (n : ℂ) - (j : ℂ)) * c n =
        ((m : ℂ) - (n : ℂ)) * e' (addShiftedInt m n) := fun m n ↦ by
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svY m) (svY n)
    rw [hDY m, hDY n, sv_lie_Y_Y, map_smul, hD'M0 (addShiftedInt m n), smul_lie, lie_smul,
      sv_lie_Y_Y, sv_lie_Y_Y, addShiftedInt_shiftByInt_left, addShiftedInt_shiftByInt_right,
      val_shiftByInt, val_shiftByInt, smul_smul, smul_smul, smul_smul] at hrel
    rw [show j + addShiftedInt m n = addShiftedInt m n + j by omega, ← add_smul] at hrel
    have hm_eq := eq_of_svM_eq hrel
    linear_combination hm_eq
  let cTilde : ℤ → ℂ := fun p ↦
    c (mkShiftedInt ε p) - α / 2 - β * (mkShiftedInt ε p : ℂ)
  have hcTilde_eq : ∀ p q : ℤ,
      ((p : ℂ) - (q : ℂ) + (j : ℂ)) * cTilde p + ((p : ℂ) - (q : ℂ) - (j : ℂ)) * cTilde q =
        ((p : ℂ) - (q : ℂ)) * (2 * ρ) := fun p q ↦ by
    have hpq := hYY_rel (mkShiftedInt ε p) (mkShiftedInt ε q)
    rw [he' (addShiftedInt (mkShiftedInt ε p) (mkShiftedInt ε q))] at hpq
    push_cast at hpq
    rw [cast_addShiftedInt] at hpq
    dsimp only [cTilde]
    simp only [val_mkShiftedInt] at hpq ⊢
    linear_combination hpq
  obtain ⟨α₀, β₀, hcT, hcT'⟩ :=
    witt_functional_eq (j : ℂ) cTilde (fun _ ↦ 2 * ρ) hcTilde_eq
  have hβ₀ : β₀ = 0 := by
    have h0 := hcT' 0
    have h1 := hcT' 1
    push_cast at h0 h1
    linear_combination h0 - h1
  have hα₀ : α₀ = ρ := by
    have h0 := hcT' 0
    rw [hβ₀] at h0
    linear_combination -h0 / 2
  have hc : ∀ n : ShiftedInt ε, c n = α / 2 + β * (n : ℂ) + ρ := fun n ↦ by
    let p : ℤ := (shiftedIntEquiv ε).symm n
    have hnp : mkShiftedInt ε p = n := (shiftedIntEquiv ε).apply_symm_apply n
    have hp := hcT p
    rw [hα₀, hβ₀, zero_mul, add_zero] at hp
    dsimp only [cTilde] at hp
    rw [hnp] at hp
    linear_combination hp
  refine ⟨α, β, β₁, β₂, ρ, hjρ, ?_, ?_, ?_⟩
  · intro m; exact ⟨b m, hDL m ▸ by rw [ha m], hb m⟩
  · intro n; rw [hDY n, hc n]
  · intro m; exact ⟨e m, hDM0 m, he m⟩

/-- First part of the even homogeneous quasi-derivation classification: for $j \neq 0$, every even
quasi-derivation $D$ of degree $j$ of $\mathrm{SV}(\varepsilon)$ decomposes as
$u\,\mathrm{ad}_{L_j} + v\,\mathrm{ad}_{M_j} + \mu\,\Omega_j + \nu\,\Psi_j + \zeta$ where $\zeta$
is central and vanishes on all canonical basis elements outside $\{L_{-j}, M_{-j}\}$. -/
theorem sv_even_quasiDerivation_of_ne_zero {ε : ShiftParam} {j : ℤ} (hj : j ≠ 0)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) D) :
    ∃ (u v μ ν : ℂ) (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
      IsCentralMap ζ ∧
      (∀ i : SVBasisIdx ε, i ≠ .L (-j) → i ≠ .M (-j) → ζ (svBasis ε i) = 0) ∧
      D = u • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL j) +
        v • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svM j) +
        μ • svOmega j + ν • svPsi j + ζ := by
  obtain ⟨α, β, β₁, β₂, ρ, hjρ, hL, hY, hM⟩ := sv_even_quasiDerivation_params j hD hhom
  have hjc : (j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have hρ : ρ = 0 := (mul_eq_zero.mp hjρ).resolve_left hjc
  let u : ℂ := -β
  let v : ℂ := β₁ / (j : ℂ)
  let μ : ℂ := α + β * (j : ℂ)
  let ν : ℂ := β₂
  let adL : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL j)
  let adM : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LieAlgebra.ad ℂ (SchrodingerWitt ε) (svM j)
  let Dhat : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    u • adL + v • adM + μ • svOmega j + ν • svPsi j
  let ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε := D - Dhat
  have hζL : ∀ m : ℤ, ∃ c : ℂ, ζ (svL m) = c • svM (m + j) ∧ (m ≠ -j → c = 0) := fun m ↦ by
    obtain ⟨b₀, hbL, hb₀⟩ := hL m
    refine ⟨b₀ - (β₁ + β₂ * (m : ℂ)), ?_, fun hm ↦ sub_eq_zero.mpr (hb₀ hm)⟩
    dsimp only [ζ, Dhat, adL, adM]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, hbL, sv_lie_L_L, sv_lie_M_L, svOmega_svL, svPsi_svL, smul_smul]
    rw [show j + m = m + j by omega]
    have hcoefL : u * ((j : ℂ) - (m : ℂ)) + μ = α + β * (m : ℂ) := by dsimp [u, μ]; ring
    have hcoefM : v * (j : ℂ) + ν * (m : ℂ) = β₁ + β₂ * (m : ℂ) := by
      dsimp [v, ν]; field_simp [hjc]
    have hsum : (u * ((j : ℂ) - (m : ℂ))) • svL (ε := ε) (m + j) + (v * (j : ℂ)) • svM (m + j) +
        μ • svL (m + j) + (ν * (m : ℂ)) • svM (m + j) =
        (u * ((j : ℂ) - (m : ℂ)) + μ) • svL (m + j) +
          (v * (j : ℂ) + ν * (m : ℂ)) • svM (m + j) := by
      calc (u * ((j : ℂ) - (m : ℂ))) • svL (ε := ε) (m + j) + (v * (j : ℂ)) • svM (m + j) +
            μ • svL (m + j) + (ν * (m : ℂ)) • svM (m + j)
          = ((u * ((j : ℂ) - (m : ℂ))) • svL (ε := ε) (m + j) + μ • svL (m + j)) +
              ((v * (j : ℂ)) • svM (m + j) + (ν * (m : ℂ)) • svM (m + j)) := by abel
        _ = (u * ((j : ℂ) - (m : ℂ)) + μ) • svL (m + j) +
              (v * (j : ℂ) + ν * (m : ℂ)) • svM (m + j) := by rw [← add_smul, ← add_smul]
    rw [hsum, hcoefL, hcoefM, sub_smul]
    abel
  have hζY : ∀ n : ShiftedInt ε, ζ (svY n) = 0 := fun n ↦ by
    dsimp only [ζ, Dhat, adL, adM]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, hY n, hρ, add_zero, sv_lie_L_Y, sv_lie_M_Y, svOmega_svY, svPsi_svY,
      smul_zero, add_zero, smul_smul]
    have hcoef : u * ((j : ℂ) / 2 - (n : ℂ)) + μ * (1 / 2 : ℂ) = α / 2 + β * (n : ℂ) := by
      dsimp [u, μ]; ring
    rw [← add_smul, hcoef, sub_self]
  have hζM : ∀ m : ℤ, ∃ c : ℂ, ζ (svM m) = c • svM (m + j) ∧ (m ≠ -j → c = 0) := fun m ↦ by
    obtain ⟨e₀, heM, he₀⟩ := hM m
    rw [hρ, mul_zero, add_zero] at he₀
    refine ⟨e₀ - β * (m : ℂ), ?_, fun hm ↦ sub_eq_zero.mpr (he₀ hm)⟩
    dsimp only [ζ, Dhat, adL, adM]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, heM, sv_lie_L_M, sv_lie_M_M, svOmega_svM, svPsi_svM, smul_zero,
      add_zero, smul_smul]
    rw [show j + m = m + j by omega]
    have hcoef : u * -(m : ℂ) = β * (m : ℂ) := by dsimp [u]; ring
    rw [hcoef, sub_smul]
  have hsupp : ∀ i : SVBasisIdx ε, i ≠ .L (-j) → i ≠ .M (-j) → ζ (svBasis ε i) = 0 := by
    intro i hiL hiM
    rcases i with m | n | m
    · rw [svBasis_L]
      obtain ⟨c, hc, hc0⟩ := hζL m
      rw [hc, hc0 (fun hm ↦ hiL (congrArg SVBasisIdx.L hm)), zero_smul]
    · rw [svBasis_Y, hζY n]
    · rw [svBasis_M]
      obtain ⟨c, hc, hc0⟩ := hζM m
      rw [hc, hc0 (fun hm ↦ hiM (congrArg SVBasisIdx.M hm)), zero_smul]
  have hcent : IsCentralMap ζ := by
    refine isCentralMap_of_basis fun i ↦ ?_
    by_cases hiL : i = .L (-j)
    · subst hiL
      obtain ⟨c, hc, _⟩ := hζL (-j)
      exact ⟨c, by rw [svBasis_L, hc, neg_add_cancel]⟩
    · by_cases hiM : i = .M (-j)
      · subst hiM
        obtain ⟨c, hc, _⟩ := hζM (-j)
        exact ⟨c, by rw [svBasis_M, hc, neg_add_cancel]⟩
      · exact ⟨0, by rw [hsupp i hiL hiM, zero_smul]⟩
  exact ⟨u, v, μ, ν, ζ, hcent, hsupp, (add_sub_cancel Dhat D).symm⟩

/-- Coercing a `LieDerivation` of $\mathrm{SV}(\varepsilon)$ to a linear endomorphism evaluates
pointwise by `rfl`. -/
lemma coe_lieDerivation_apply {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (x : SchrodingerWitt ε) :
    (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) x = d x := rfl

/-- Second part of the even homogeneous quasi-derivation classification: every even
quasi-derivation $D$ of degree $0$ of $\mathrm{SV}(\varepsilon)$ decomposes as
$u\,\mathrm{ad}_{L_0} + \lambda_1 D_1 + \lambda_2 D_2 + \lambda_3 D_3 + \lambda\,\mathrm{Id} +
\zeta$ where $\zeta$ is central and vanishes on all canonical basis elements outside
$\{L_0, M_0\}$. -/
theorem sv_even_quasiDerivation_zero {ε : ShiftParam}
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg 0) D) :
    ∃ (u lam₁ lam₂ lam₃ lam : ℂ) (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
      IsCentralMap ζ ∧
      (∀ i : SVBasisIdx ε, i ≠ .L 0 → i ≠ .M 0 → ζ (svBasis ε i) = 0) ∧
      D = u • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL 0) +
        lam₁ • (svD1 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
        lam₂ • (svD2 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
        lam₃ • (svD3 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
        lam • LinearMap.id + ζ := by
  obtain ⟨α, β, β₁, β₂, ρ, _, hL, hY, hM⟩ := sv_even_quasiDerivation_params 0 hD hhom
  let u : ℂ := -β
  let lam₁ : ℂ := β₁
  let lam₂ : ℂ := β₂
  let lam₃ : ℂ := ρ - α / 2
  let lam : ℂ := α
  let adL0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL 0)
  let Dhat : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    u • adL0 +
      lam₁ • (svD1 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      lam₂ • (svD2 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      lam₃ • (svD3 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      lam • LinearMap.id
  let ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε := D - Dhat
  have hζL : ∀ m : ℤ, ∃ c : ℂ, ζ (svL m) = c • svM m ∧ (m ≠ 0 → c = 0) := fun m ↦ by
    obtain ⟨b₀, hbL, hb₀⟩ := hL m
    rw [add_zero] at hbL
    rw [neg_zero] at hb₀
    refine ⟨b₀ - (β₁ + β₂ * (m : ℂ)), ?_, fun hm ↦ sub_eq_zero.mpr (hb₀ hm)⟩
    dsimp only [ζ, Dhat, adL0]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, coe_lieDerivation_apply, LinearMap.id_apply, hbL, sv_lie_L_L,
      zero_add, Int.cast_zero, zero_sub, svD1_svL, svD2_svL, svD3_svL, smul_zero, add_zero,
      smul_smul]
    have hcoefL : u * -(m : ℂ) + lam = α + β * (m : ℂ) := by dsimp [u, lam]; ring
    have hcoefM : lam₁ + lam₂ * (m : ℂ) = β₁ + β₂ * (m : ℂ) := rfl
    rw [← hcoefL, ← hcoefM, add_smul, sub_smul, add_smul]
    abel
  have hζY : ∀ n : ShiftedInt ε, ζ (svY n) = 0 := fun n ↦ by
    dsimp only [ζ, Dhat, adL0]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, coe_lieDerivation_apply, LinearMap.id_apply, hY n, shiftByInt_zero,
      sv_lie_L_Y, Int.cast_zero, zero_div, zero_sub, svD1_svY, svD2_svY, svD3_svY,
      smul_zero, add_zero, smul_smul]
    have hcoef : u * -(n : ℂ) + lam₃ + lam = α / 2 + β * (n : ℂ) + ρ := by
      dsimp [u, lam₃, lam]; ring
    rw [← add_smul, ← add_smul, hcoef, sub_self]
  have hζM : ∀ m : ℤ, ∃ c : ℂ, ζ (svM m) = c • svM m ∧ (m ≠ 0 → c = 0) := fun m ↦ by
    obtain ⟨e₀, heM, he₀⟩ := hM m
    rw [add_zero] at heM
    rw [neg_zero] at he₀
    refine ⟨e₀ - (β * (m : ℂ) + 2 * ρ), ?_, fun hm ↦ sub_eq_zero.mpr (he₀ hm)⟩
    dsimp only [ζ, Dhat, adL0]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LieAlgebra.ad_apply, coe_lieDerivation_apply, LinearMap.id_apply, heM, sv_lie_L_M,
      zero_add, svD1_svM, svD2_svM, svD3_svM, smul_zero, add_zero, smul_smul]
    have hcoef : u * -(m : ℂ) + lam₃ * 2 + lam = β * (m : ℂ) + 2 * ρ := by
      dsimp [u, lam₃, lam]; ring
    rw [← add_smul, ← add_smul, hcoef, sub_smul]
  have hsupp : ∀ i : SVBasisIdx ε, i ≠ .L 0 → i ≠ .M 0 → ζ (svBasis ε i) = 0 := by
    intro i hiL hiM
    rcases i with m | n | m
    · rw [svBasis_L]
      obtain ⟨c, hc, hc0⟩ := hζL m
      rw [hc, hc0 (fun hm ↦ hiL (congrArg SVBasisIdx.L hm)), zero_smul]
    · rw [svBasis_Y, hζY n]
    · rw [svBasis_M]
      obtain ⟨c, hc, hc0⟩ := hζM m
      rw [hc, hc0 (fun hm ↦ hiM (congrArg SVBasisIdx.M hm)), zero_smul]
  have hcent : IsCentralMap ζ := by
    refine isCentralMap_of_basis fun i ↦ ?_
    by_cases hiL : i = .L 0
    · subst hiL
      obtain ⟨c, hc, _⟩ := hζL 0
      exact ⟨c, by rw [svBasis_L, hc]⟩
    · by_cases hiM : i = .M 0
      · subst hiM
        obtain ⟨c, hc, _⟩ := hζM 0
        exact ⟨c, by rw [svBasis_M, hc]⟩
      · exact ⟨0, by rw [hsupp i hiL hiM, zero_smul]⟩
  exact ⟨u, lam₁, lam₂, lam₃, lam, ζ, hcent, hsupp, (add_sub_cancel Dhat D).symm⟩

/-! ### 4. Odd Homogeneous Quasi-Derivations -/

private lemma odd_hom_svL {ε : ShiftParam} {s : ShiftedInt ε}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) F) (m : ℤ) :
    F (svL m) =
      (svBasis ε).repr (F (svL m)) (.Y (shiftByInt m s)) • svY (shiftByInt m s) := by
  have hm : F (svL m) ∈ svGrading ε (oddDeg (shiftByInt m s)) := by
    rw [← evenDeg_add_oddDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svL_mem_grading' m)
  rcases (mem_svGrading_oddDeg (shiftByInt m s) _).mp hm with ⟨u, hu⟩
  have hu' : (svBasis ε).repr (F (svL m)) (.Y (shiftByInt m s)) = u := by simp [hu]
  rw [hu', hu]

private lemma odd_hom_svM {ε : ShiftParam} {s : ShiftedInt ε}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) F) (m : ℤ) :
    F (svM m) =
      (svBasis ε).repr (F (svM m)) (.Y (shiftByInt m s)) • svY (shiftByInt m s) := by
  have hm : F (svM m) ∈ svGrading ε (oddDeg (shiftByInt m s)) := by
    rw [← evenDeg_add_oddDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svM_mem_grading' m)
  rcases (mem_svGrading_oddDeg (shiftByInt m s) _).mp hm with ⟨u, hu⟩
  have hu' : (svBasis ε).repr (F (svM m)) (.Y (shiftByInt m s)) = u := by simp [hu]
  rw [hu', hu]

private lemma odd_hom_svY {ε : ShiftParam} {s : ShiftedInt ε}
    {F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hhom : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) F) (n : ShiftedInt ε) :
    F (svY n) =
      (svBasis ε).repr (F (svY n)) (.L (addShiftedInt n s)) • svL (addShiftedInt n s) +
        (svBasis ε).repr (F (svY n)) (.M (addShiftedInt n s)) • svM (addShiftedInt n s) := by
  have hn : F (svY n) ∈ svGrading ε (evenDeg (addShiftedInt n s)) := by
    rw [← oddDeg_add_oddDeg]
    exact isHomogeneousLinearMap_iff.mp hhom (svY_mem_grading' n)
  rcases (mem_svGrading_evenDeg (addShiftedInt n s) _).mp hn with ⟨u, v, huv⟩
  have hu : (svBasis ε).repr (F (svY n)) (.L (addShiftedInt n s)) = u := by simp [huv]
  have hv : (svBasis ε).repr (F (svY n)) (.M (addShiftedInt n s)) = v := by simp [huv]
  rw [hu, hv, huv]

/-- Classification of odd homogeneous quasi-derivations: every odd quasi-derivation $D$ of degree
$s \in \varepsilon + \mathbb{Z}$ of $\mathrm{SV}(\varepsilon)$ decomposes as
$w\,\mathrm{ad}_{Y_s} + \gamma\,\Theta_s + \zeta$ where $\zeta$ is central and vanishes on all
canonical basis elements except possibly $Y_{-s}$. -/
theorem sv_odd_quasiDerivation {ε : ShiftParam} (s : ShiftedInt ε)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) D) :
    ∃ (w γ : ℂ) (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
      IsCentralMap ζ ∧
      (∀ i : SVBasisIdx ε, i ≠ .Y (-s) → ζ (svBasis ε i) = 0) ∧
      D = w • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svY s) + γ • svTheta s + ζ := by
  obtain ⟨D', hDD'⟩ := isQuasiDerivation_iff.mp hD
  have hhom' : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) D' :=
    hDD'.isHomogeneousLinearMap_right (svGrading ε) (sv_derivedSeries_one_eq_top ε) hhom
  let f : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svL m)) (.Y (shiftByInt m s))
  let g : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D (svM m)) (.Y (shiftByInt m s))
  let h : ShiftedInt ε → ℂ := fun n ↦ (svBasis ε).repr (D (svY n)) (.L (addShiftedInt n s))
  let k : ShiftedInt ε → ℂ := fun n ↦ (svBasis ε).repr (D (svY n)) (.M (addShiftedInt n s))
  let f' : ℤ → ℂ := fun m ↦ (svBasis ε).repr (D' (svL m)) (.Y (shiftByInt m s))
  have hDL : ∀ m : ℤ, D (svL m) = f m • svY (shiftByInt m s) := odd_hom_svL hhom
  have hDM : ∀ m : ℤ, D (svM m) = g m • svY (shiftByInt m s) := odd_hom_svM hhom
  have hDY : ∀ n : ShiftedInt ε,
      D (svY n) = h n • svL (addShiftedInt n s) + k n • svM (addShiftedInt n s) := odd_hom_svY hhom
  have hD'L : ∀ m : ℤ, D' (svL m) = f' m • svY (shiftByInt m s) := odd_hom_svL hhom'
  have ho6 : ∀ (m : ShiftedInt ε) (n : ℤ),
      ((m : ℂ) - (n : ℂ) - (s : ℂ)) * g n - (n : ℂ) * h m = 0 := fun m n ↦ by
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svY m) (svM n)
    rw [hDY m, hDM n, sv_lie_Y_M, map_zero, add_lie, smul_lie, smul_lie, lie_smul,
      sv_lie_L_M, sv_lie_M_M, sv_lie_Y_Y, smul_zero, add_zero, smul_smul, smul_smul,
      addShiftedInt_shiftByInt_right, val_shiftByInt] at hrel
    rw [show n + addShiftedInt m s = addShiftedInt m s + n by omega, ← add_smul] at hrel
    have hm_eq := (smul_eq_zero.mp hrel).resolve_right (svM_ne_zero _)
    linear_combination hm_eq
  have hh1 : ∀ m : ShiftedInt ε, h m = ((m : ℂ) - 1 - (s : ℂ)) * g 1 := fun m ↦ by
    have h1 := ho6 m 1; push_cast at h1; linear_combination -h1
  have hpoly : ∀ m : ShiftedInt ε,
      2 * ((m : ℂ) - 1 - (s : ℂ)) * g 1 = ((m : ℂ) - 2 - (s : ℂ)) * g 2 := fun m ↦ by
    have h2 := ho6 m 2; rw [hh1 m] at h2; push_cast at h2; linear_combination -h2
  have hg1 : g 1 = 0 := by
    have hp0 := hpoly (mkShiftedInt ε 0)
    have hp1 := hpoly (mkShiftedInt ε 1)
    simp only [val_mkShiftedInt, Int.cast_zero, Int.cast_one, add_zero] at hp0 hp1
    have hg2 : g 2 = 2 * g 1 := by linear_combination hp0 - hp1
    rw [hg2] at hp0
    have htwo : (-2 : ℂ) * g 1 = 0 := by linear_combination -hp0
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hh_zero : ∀ n : ShiftedInt ε, h n = 0 := fun n ↦ by simp [hh1 n, hg1]
  have hg_zero : ∀ n : ℤ, g n = 0 := fun n ↦ by
    obtain ⟨m, hm⟩ := exists_shiftedInt_ne ε ((n : ℂ) + (s : ℂ))
    have hrel := ho6 m n
    rw [hh_zero m, mul_zero, sub_zero] at hrel
    have hne : (m : ℂ) - (n : ℂ) - (s : ℂ) ≠ 0 := by
      intro hc; apply hm; linear_combination hc
    exact (mul_eq_zero.mp hrel).resolve_left hne
  have hDM0 : ∀ m : ℤ, D (svM m) = 0 := fun m ↦ by simp [hDM m, hg_zero m]
  have hDY0 : ∀ n : ShiftedInt ε, D (svY n) = k n • svM (addShiftedInt n s) := fun n ↦ by
    simp [hDY n, hh_zero n]
  have ho1 : ∀ m n : ℤ,
      ((m : ℂ) + (s : ℂ) - (n : ℂ) / 2) * f m + ((m : ℂ) / 2 - (n : ℂ) - (s : ℂ)) * f n =
        ((m : ℂ) - (n : ℂ)) * f' (m + n) := fun m n ↦ by
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svL m) (svL n)
    rw [hDL m, hDL n, sv_lie_L_L, map_smul, hD'L (m + n), smul_lie, lie_smul,
      sv_lie_Y_L, sv_lie_L_Y, shiftByInt_shiftByInt, shiftByInt_shiftByInt, val_shiftByInt,
      val_shiftByInt, smul_smul, smul_smul, smul_smul] at hrel
    rw [show n + m = m + n by omega, ← add_smul] at hrel
    have hy_eq := eq_of_svY_eq hrel
    linear_combination hy_eq
  obtain ⟨φ, ψ, hf, _⟩ := half_functional_eq (s : ℂ) f f' ho1
  have hk : ∀ n : ShiftedInt ε, n ≠ -s → k n = φ + 2 * ψ * (n : ℂ) := fun n hn ↦ by
    let m : ℤ := twoMulShiftedInt n
    have hrel := isQuasiDerivationWith_iff.mp hDD' (svL m) (svY n)
    have hbr0 : ⁅svL (ε := ε) m, svY n⁆ = 0 := by
      rw [sv_lie_L_Y]
      have hc0 : (m : ℂ) / 2 - (n : ℂ) = 0 := by
        dsimp [m]; rw [cast_twoMulShiftedInt]; ring
      rw [hc0, zero_smul]
    rw [hbr0, map_zero, hDL m, hDY0 n, smul_lie, lie_smul, sv_lie_Y_Y, sv_lie_L_M,
      addShiftedInt_shiftByInt_left, addShiftedInt_comm s n, val_shiftByInt, smul_smul,
      smul_smul, ← add_smul] at hrel
    have hm_eq := (smul_eq_zero.mp hrel).resolve_right (svM_ne_zero _)
    rw [hf m, cast_addShiftedInt] at hm_eq
    dsimp [m] at hm_eq
    rw [cast_twoMulShiftedInt] at hm_eq
    have hmul : ((n : ℂ) + (s : ℂ)) * (k n - (φ + 2 * ψ * (n : ℂ))) = 0 := by
      linear_combination -hm_eq
    have hns_ne : (n : ℂ) + (s : ℂ) ≠ 0 := by
      intro hc
      apply hn
      apply Subtype.ext
      rw [val_neg_shiftedInt]
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hns_ne)
  let w : ℂ := -2 * ψ
  let γ : ℂ := φ + 2 * ψ * (s : ℂ)
  let Dhat : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    w • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svY s) + γ • svTheta s
  let ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε := D - Dhat
  have hζL : ∀ m : ℤ, ζ (svL m) = 0 := fun m ↦ by
    change D (svL m) - (w • ⁅svY s, svL m⁆ + γ • svTheta s (svL m)) = 0
    rw [hDL m, hf m, sv_lie_Y_L, svTheta_svL, smul_smul, ← add_smul]
    have hcoef : w * ((s : ℂ) - (m : ℂ) / 2) + γ = φ + ψ * (m : ℂ) := by dsimp [w, γ]; ring
    rw [hcoef, sub_self]
  have hζM : ∀ m : ℤ, ζ (svM m) = 0 := fun m ↦ by
    change D (svM m) - (w • ⁅svY s, svM m⁆ + γ • svTheta s (svM m)) = 0
    rw [hDM0 m, sv_lie_Y_M, svTheta_svM, smul_zero, smul_zero, add_zero, sub_zero]
  have hζY : ∀ n : ShiftedInt ε,
      ∃ c : ℂ, ζ (svY n) = c • svM (addShiftedInt n s) ∧ (n ≠ -s → c = 0) := fun n ↦ by
    refine ⟨k n - (φ + 2 * ψ * (n : ℂ)), ?_, fun hn ↦ sub_eq_zero.mpr (hk n hn)⟩
    change D (svY n) - (w • ⁅svY s, svY n⁆ + γ • svTheta s (svY n)) = _
    rw [hDY0 n, sv_lie_Y_Y, svTheta_svY, smul_smul, addShiftedInt_comm s n, ← add_smul]
    have hcoef : w * ((s : ℂ) - (n : ℂ)) + γ = φ + 2 * ψ * (n : ℂ) := by dsimp [w, γ]; ring
    rw [hcoef, sub_smul]
  have hsupp : ∀ i : SVBasisIdx ε, i ≠ .Y (-s) → ζ (svBasis ε i) = 0 := by
    intro i hi
    rcases i with m | n | m
    · rw [svBasis_L, hζL m]
    · rw [svBasis_Y]
      obtain ⟨c, hc, hc0⟩ := hζY n
      rw [hc, hc0 (fun hn ↦ hi (congrArg SVBasisIdx.Y hn)), zero_smul]
    · rw [svBasis_M, hζM m]
  have hcent : IsCentralMap ζ := by
    refine isCentralMap_of_basis fun i ↦ ?_
    by_cases hi : i = .Y (-s)
    · subst hi
      obtain ⟨c, hc, _⟩ := hζY (-s)
      have h0 : addShiftedInt (-s) s = 0 := by
        rw [addShiftedInt_comm, addShiftedInt_neg_self]
      exact ⟨c, by rw [svBasis_Y, hc, h0]⟩
    · exact ⟨0, by rw [hsupp i hi, zero_smul]⟩
  exact ⟨w, γ, ζ, hcent, hsupp, (add_sub_cancel Dhat D).symm⟩

end Papers.arxiv_2610_23382
