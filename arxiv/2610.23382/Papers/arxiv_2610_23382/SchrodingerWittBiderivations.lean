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

public import Papers.arxiv_2610_23382.SchrodingerWittCorollaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lie Biderivations and Transposed Poisson on `SV(ε)`

This module establishes the biderivation and transposed ($\delta$-)Poisson classification theorems
for the Schrödinger--Witt Lie algebras $\mathrm{SV}(\varepsilon)$
($\varepsilon \in \{0, \tfrac{1}{2}\}$) over $\mathbb{C}$ under standard Lean axioms,
building on `SchrodingerWittCorollaries`:

1. **Lie biderivations and $\delta$-biderivations**: construction of the symmetric central-valued
   biderivation family $\chi_\mu$ ($\mu \in \mathbb{Z} \to_0 \mathbb{C}$), complete proof that every
   Lie biderivation of $\mathrm{SV}(\varepsilon)$ has the form $\lambda[\cdot, \cdot] + \chi_\mu$,
   and vanishing of all $\delta$-biderivations for $\delta \neq 1$.
2. **Transposed $\delta$-Poisson and transposed Poisson structures**: triviality of all transposed
   $\delta$-Poisson multiplications on $\mathrm{SV}(\varepsilon)$ for $\delta \neq 1$ (including
   absence of nontrivial transposed Poisson algebra structures at $\delta = \tfrac{1}{2}$), exact
   parameterization of transposed $1$-Poisson multiplications by $\chi_\mu$, and concrete
   non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2610_23382.svChi`,
  `Papers.arxiv_2610_23382.svChi_comm`,
  `Papers.arxiv_2610_23382.isLieBiderivation_svChi`,
  `Papers.arxiv_2610_23382.sv_isLieBiderivation_iff`,
  `Papers.arxiv_2610_23382.sv_eq_zero_of_isDeltaBiderivation_of_ne_one`,
  `Papers.arxiv_2610_23382.sv_deltaBiderivationSubmodule_eq_bot_of_ne_one`,
  `Papers.arxiv_2610_23382.sv_isDeltaBiderivation_one_iff`,
  `Papers.arxiv_2610_23382.sv_eq_zero_of_isTransposedDeltaPoissonMul_of_ne_one`,
  `Papers.arxiv_2610_23382.sv_isTrivial_of_isTransposedDeltaPoissonMul_of_ne_one`,
  `Papers.arxiv_2610_23382.sv_isTransposedDeltaPoissonMul_one_iff`,
  `Papers.arxiv_2610_23382.sv_eq_zero_of_isTransposedPoissonMul`,
  `Papers.arxiv_2610_23382.sv_not_isTransposedPoissonAlgebra`,
  `Papers.arxiv_2610_23382.sv_nontrivial_transposedOnePoisson_witness`,
  `Papers.arxiv_2610_23382.sv_nontrivial_quasiDerivation_witness`.

## Source correspondence

* Section 2: absence of nontrivial transposed Poisson algebra structures on
  $\mathrm{SV}(\varepsilon)$ — `sv_eq_zero_of_isTransposedPoissonMul`,
  `sv_not_isTransposedPoissonAlgebra`.
* Subsection 2.3:
  - Theorem — `svChi`, `svChi_comm`, `isLieBiderivation_svChi`,
    `sv_isLieBiderivation_iff`.
  - Corollary — `sv_eq_zero_of_isDeltaBiderivation_of_ne_one`,
    `sv_deltaBiderivationSubmodule_eq_bot_of_ne_one`, `sv_isDeltaBiderivation_one_iff`.
  - Corollary — `sv_eq_zero_of_isTransposedDeltaPoissonMul_of_ne_one`,
    `sv_isTrivial_of_isTransposedDeltaPoissonMul_of_ne_one`,
    `sv_isTransposedDeltaPoissonMul_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The Central Symmetric Biderivation Family $\chi_\mu$ on `SV(ε)` -/

private lemma svBilin_ext {ε : ShiftParam}
    {f g : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hLL : ∀ m n : ℤ, f (svL m) (svL n) = g (svL m) (svL n))
    (hLY : ∀ (m : ℤ) (n : ShiftedInt ε), f (svL m) (svY n) = g (svL m) (svY n))
    (hLM : ∀ m n : ℤ, f (svL m) (svM n) = g (svL m) (svM n))
    (hYL : ∀ (m : ShiftedInt ε) (n : ℤ), f (svY m) (svL n) = g (svY m) (svL n))
    (hYY : ∀ m n : ShiftedInt ε, f (svY m) (svY n) = g (svY m) (svY n))
    (hYM : ∀ (m : ShiftedInt ε) (n : ℤ), f (svY m) (svM n) = g (svY m) (svM n))
    (hML : ∀ m n : ℤ, f (svM m) (svL n) = g (svM m) (svL n))
    (hMY : ∀ (m : ℤ) (n : ShiftedInt ε), f (svM m) (svY n) = g (svM m) (svY n))
    (hMM : ∀ m n : ℤ, f (svM m) (svM n) = g (svM m) (svM n)) : f = g :=
  svLinearMap_ext
    (fun m ↦ svLinearMap_ext (hLL m) (hLY m) (hLM m))
    (fun m ↦ svLinearMap_ext (hYL m) (hYY m) (hYM m))
    (fun m ↦ svLinearMap_ext (hML m) (hMY m) (hMM m))

/-- The symmetric bilinear map $\chi_\mu$ ($\mu \in \mathbb{Z} \to_0 \mathbb{C}$) on
$\mathrm{SV}(\varepsilon)$ sending $(L_m, L_n) \mapsto \sum_{i \in \mathbb{Z}} \mu_i M_{m+n+i}$ and
vanishing whenever either canonical basis argument belongs to $\{Y_n, M_m\}$. -/
noncomputable def svChi {ε : ShiftParam} (μ : ℤ →₀ ℂ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun
    | .L m => (svBasis ε).constr ℂ fun
        | .L n => μ.sum fun i c ↦ c • svM (m + n + i)
        | .Y _ => 0
        | .M _ => 0
    | .Y _ => 0
    | .M _ => 0

/-- Definitional unfolding of `svChi`. -/
theorem svChi_def {ε : ShiftParam} (μ : ℤ →₀ ℂ) :
    svChi (ε := ε) μ =
      (svBasis ε).constr ℂ fun
        | .L m => (svBasis ε).constr ℂ fun
            | .L n => μ.sum fun i c ↦ c • svM (m + n + i)
            | .Y _ => 0
            | .M _ => 0
        | .Y _ => 0
        | .M _ => 0 := rfl

private lemma svChi_svY_left {ε : ShiftParam} (μ : ℤ →₀ ℂ) (s : ShiftedInt ε) :
    svChi μ (svY s) = 0 := by
  rw [← svBasis_Y, svChi_def, Module.Basis.constr_basis]

private lemma svChi_svM_left {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m : ℤ) :
    svChi (ε := ε) μ (svM m) = 0 := by
  rw [← svBasis_M, svChi_def, Module.Basis.constr_basis]

/-- Evaluation of `svChi μ` on `(svL m, svL n)`. -/
@[simp, grind =] theorem svChi_svL_svL {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m n : ℤ) :
    svChi (ε := ε) μ (svL m) (svL n) = μ.sum fun i c ↦ c • svM (m + n + i) := by
  rw [← svBasis_L, ← svBasis_L n, svChi_def, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Evaluation of `svChi μ` on `(svL m, svY n)`. -/
@[simp, grind =] theorem svChi_svL_svY {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m : ℤ) (n : ShiftedInt ε) :
    svChi μ (svL m) (svY n) = 0 := by
  rw [← svBasis_L, ← svBasis_Y, svChi_def, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Evaluation of `svChi μ` on `(svL m, svM n)`. -/
@[simp, grind =] theorem svChi_svL_svM {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m n : ℤ) :
    svChi (ε := ε) μ (svL m) (svM n) = 0 := by
  rw [← svBasis_L, ← svBasis_M, svChi_def, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Evaluation of `svChi μ` on `(svY m, svL n)`. -/
@[simp, grind =] theorem svChi_svY_svL {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m : ShiftedInt ε) (n : ℤ) :
    svChi μ (svY m) (svL n) = 0 := by simp [svChi_svY_left]

/-- Evaluation of `svChi μ` on `(svY m, svY n)`. -/
@[simp, grind =] theorem svChi_svY_svY {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m n : ShiftedInt ε) :
    svChi μ (svY m) (svY n) = 0 := by simp [svChi_svY_left]

/-- Evaluation of `svChi μ` on `(svY m, svM n)`. -/
@[simp, grind =] theorem svChi_svY_svM {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m : ShiftedInt ε) (n : ℤ) :
    svChi μ (svY m) (svM n) = 0 := by simp [svChi_svY_left]

/-- Evaluation of `svChi μ` on `(svM m, svL n)`. -/
@[simp, grind =] theorem svChi_svM_svL {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m n : ℤ) :
    svChi (ε := ε) μ (svM m) (svL n) = 0 := by simp [svChi_svM_left]

/-- Evaluation of `svChi μ` on `(svM m, svY n)`. -/
@[simp, grind =] theorem svChi_svM_svY {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m : ℤ) (n : ShiftedInt ε) :
    svChi μ (svM m) (svY n) = 0 := by simp [svChi_svM_left]

/-- Evaluation of `svChi μ` on `(svM m, svM n)`. -/
@[simp, grind =] theorem svChi_svM_svM {ε : ShiftParam} (μ : ℤ →₀ ℂ) (m n : ℤ) :
    svChi (ε := ε) μ (svM m) (svM n) = 0 := by simp [svChi_svM_left]

/-- Symmetry of the bilinear map `svChi μ`. -/
theorem svChi_comm {ε : ShiftParam} (μ : ℤ →₀ ℂ) (x y : SchrodingerWitt ε) :
    svChi μ x y = svChi μ y x := by
  have heq : svChi (ε := ε) μ = (svChi μ).flip := by
    refine svBilin_ext (fun m n ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    simp only [LinearMap.flip_apply, svChi_svL_svL]
    rw [Int.add_comm m n]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

private lemma lie_svChi_svL_svY {ε : ShiftParam} (μ : ℤ →₀ ℂ) (k a : ℤ) (s : ShiftedInt ε) :
    ⁅svChi (ε := ε) μ (svL k) (svL a), svY s⁆ = 0 := by
  rw [svChi_svL_svL]
  change ⁅∑ i ∈ μ.support, μ i • svM (k + a + i), svY s⁆ = 0
  rw [sum_lie]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_lie, sv_lie_M_Y, smul_zero]

private lemma lie_svChi_svL_svM {ε : ShiftParam} (μ : ℤ →₀ ℂ) (k a b : ℤ) :
    ⁅svChi (ε := ε) μ (svL k) (svL a), svM (ε := ε) b⁆ = 0 := by
  rw [svChi_svL_svL]
  change ⁅∑ i ∈ μ.support, μ i • svM (k + a + i), svM (ε := ε) b⁆ = 0
  rw [sum_lie]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_lie, sv_lie_M_M, smul_zero]

/-- For every finitely supported sequence $\mu : \mathbb{Z} \to_0 \mathbb{C}$, `svChi μ` is a Lie
biderivation of $\mathrm{SV}(\varepsilon)$. -/
theorem isLieBiderivation_svChi {ε : ShiftParam} (μ : ℤ →₀ ℂ) :
    IsLieBiderivation (svChi (ε := ε) μ) := by
  have hright : ∀ z : SchrodingerWitt ε, LieAlgebra.IsDeltaDerivation (1 : ℂ) (svChi μ z) := by
    suffices hmem : ∀ z : SchrodingerWitt ε,
        svChi μ z ∈ LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) 1 from
      fun z ↦ LieAlgebra.mem_deltaDerivationSubmodule_iff.mp (hmem z)
    have htop : LinearMap.range (svChi (ε := ε) μ) ≤
        LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) 1 := by
      rw [← Submodule.map_top, ← (svBasis ε).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LieAlgebra.mem_deltaDerivationSubmodule_iff]
      rcases idx with k | s | m
      · rw [svBasis_L, LieAlgebra.isDeltaDerivation_iff]
        let B : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
          LinearMap.mk₂ ℂ (fun x y ↦ ⁅x, y⁆) add_lie (fun c x y ↦ smul_lie c x y)
            lie_add (fun c x y ↦ lie_smul c x y)
        let f := svChi (ε := ε) μ (svL k)
        let lhs := (LinearMap.compl₂ B LinearMap.id).compr₂ f
        let rhs := B.comp f + (B.flip.comp f).flip
        have heq : lhs = rhs := by
          refine svBilin_ext (fun m n ↦ ?_)
            (fun m s ↦ by
              simp only [lhs, rhs, f, B, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
                LinearMap.id_apply, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
                LinearMap.flip_apply, sv_lie_L_Y, map_smul, svChi_svL_svY, smul_zero,
                lie_svChi_svL_svY, lie_zero, add_zero])
            (fun m n ↦ by
              simp only [lhs, rhs, f, B, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
                LinearMap.id_apply, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
                LinearMap.flip_apply, sv_lie_L_M, map_smul, svChi_svL_svM, smul_zero,
                lie_svChi_svL_svM, lie_zero, add_zero])
            (fun s n ↦ by
              have hR : ⁅svY s, svChi (ε := ε) μ (svL k) (svL n)⁆ = 0 := by
                rw [← lie_skew, lie_svChi_svL_svY, neg_zero]
              simp only [lhs, rhs, f, B, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
                LinearMap.id_apply, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
                LinearMap.flip_apply, sv_lie_Y_L, map_smul, svChi_svL_svY, smul_zero,
                zero_lie, zero_add, hR])
            (fun s t ↦ by simp [lhs, rhs, f, B])
            (fun s n ↦ by simp [lhs, rhs, f, B])
            (fun m n ↦ by
              have hR : ⁅svM (ε := ε) m, svChi (ε := ε) μ (svL k) (svL n)⁆ = 0 := by
                rw [← lie_skew, lie_svChi_svL_svM, neg_zero]
              simp only [lhs, rhs, f, B, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
                LinearMap.id_apply, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
                LinearMap.flip_apply, sv_lie_M_L, map_smul, svChi_svL_svM, smul_zero,
                zero_lie, zero_add, hR])
            (fun m s ↦ by simp [lhs, rhs, f, B])
            (fun m n ↦ by simp [lhs, rhs, f, B])
          dsimp [lhs, rhs, f, B]
          rw [sv_lie_L_L, map_smul, svChi_svL_svL, svChi_svL_svL, svChi_svL_svL]
          change ((m : ℂ) - (n : ℂ)) • ∑ i ∈ μ.support, μ i • svM (k + (m + n) + i) =
            ⁅∑ i ∈ μ.support, μ i • svM (k + m + i), svL n⁆ +
              ⁅svL m, ∑ i ∈ μ.support, μ i • svM (k + n + i)⁆
          rw [Finset.smul_sum, sum_lie, lie_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_lie, lie_smul, sv_lie_M_L, sv_lie_L_M, smul_smul, smul_smul, smul_smul,
            show k + (m + n) + i = k + m + n + i by omega,
            show k + m + i + n = k + m + n + i by omega,
            show m + (k + n + i) = k + m + n + i by omega, ← add_smul]
          congr 1; push_cast; ring
        intro x y
        rw [one_smul]
        exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y
      · rw [svBasis_Y, svChi_svY_left]; exact LieAlgebra.isDeltaDerivation_zero 1
      · rw [svBasis_M, svChi_svM_left]; exact LieAlgebra.isDeltaDerivation_zero 1
    exact fun z ↦ htop (LinearMap.mem_range_self _ z)
  change IsDeltaBiderivation (1 : ℂ) (svChi μ)
  rw [isDeltaBiderivation_iff_isDeltaDerivation]
  refine ⟨fun z ↦ ?_, hright⟩
  have hflip : (svChi μ).flip z = svChi μ z := LinearMap.ext fun x ↦ svChi_comm μ x z
  rw [hflip]
  exact hright z

/-! ### 2. Classification of Lie Biderivations -/

private def isMSupported {ε : ShiftParam} (x : SchrodingerWitt ε) : Prop :=
  (∀ m : ℤ, (svBasis ε).repr x (.L m) = 0) ∧
    (∀ s : ShiftedInt ε, (svBasis ε).repr x (.Y s) = 0)

private lemma isMSupported_svM {ε : ShiftParam} (m : ℤ) :
    isMSupported (svM (ε := ε) m) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma isMSupported_add {ε : ShiftParam} {x y : SchrodingerWitt ε}
    (hx : isMSupported x) (hy : isMSupported y) : isMSupported (x + y) :=
  ⟨fun m ↦ by simp [hx.1 m, hy.1 m], fun s ↦ by simp [hx.2 s, hy.2 s]⟩

private lemma isMSupported_smul {ε : ShiftParam} (c : ℂ) {x : SchrodingerWitt ε}
    (hx : isMSupported x) : isMSupported (c • x) :=
  ⟨fun m ↦ by simp [hx.1 m], fun s ↦ by simp [hx.2 s]⟩

private lemma isMSupported_sub {ε : ShiftParam} {x y : SchrodingerWitt ε}
    (hx : isMSupported x) (hy : isMSupported y) : isMSupported (x - y) :=
  ⟨fun m ↦ by simp [hx.1 m, hy.1 m], fun s ↦ by simp [hx.2 s, hy.2 s]⟩

private noncomputable def svBilinBracket (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  LinearMap.mk₂ ℂ (fun u v ↦ ⁅u, v⁆) add_lie (fun c u v ↦ smul_lie c u v)
    lie_add (fun c u v ↦ lie_smul c u v)

private lemma sv_lie_svM_zero {ε : ShiftParam} (x : SchrodingerWitt ε) :
    ⁅x, svM (ε := ε) 0⁆ = 0 := by
  have heq : (svBilinBracket ε).flip (svM 0) = 0 :=
    svLinearMap_ext (fun _ ↦ by simp [svBilinBracket])
      (fun _ ↦ by simp [svBilinBracket]) (fun _ ↦ by simp [svBilinBracket])
  exact DFunLike.congr_fun heq x

private lemma isMSupported_lie_svM {ε : ShiftParam} (x : SchrodingerWitt ε) (m : ℤ) :
    isMSupported ⁅x, svM (ε := ε) m⁆ := by
  constructor
  · intro q
    let φ : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (.L q)).comp ((svBasis ε).repr.toLinearMap.comp
        ((svBilinBracket ε).flip (svM m)))
    have hφ : φ = 0 := svLinearMap_ext (fun _ ↦ by simp [φ, svBilinBracket])
      (fun _ ↦ by simp [φ, svBilinBracket]) (fun _ ↦ by simp [φ, svBilinBracket])
    exact DFunLike.congr_fun hφ x
  · intro s
    let φ : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (.Y s)).comp ((svBasis ε).repr.toLinearMap.comp
        ((svBilinBracket ε).flip (svM m)))
    have hφ : φ = 0 := svLinearMap_ext (fun _ ↦ by simp [φ, svBilinBracket])
      (fun _ ↦ by simp [φ, svBilinBracket]) (fun _ ↦ by simp [φ, svBilinBracket])
    exact DFunLike.congr_fun hφ x

private lemma repr_lie_svM_M {ε : ShiftParam} (x : SchrodingerWitt ε) (k m : ℤ) :
    (svBasis ε).repr ⁅x, svM (ε := ε) m⁆ (.M (k + m)) = -(m : ℂ) * (svBasis ε).repr x (.L k) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M (k + m))).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svM m)))
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    -(m : ℂ) • (Finsupp.lapply (.L k)).comp (svBasis ε).repr.toLinearMap
  have heq : lhs = rhs := by
    refine svLinearMap_ext (fun p ↦ ?_) (fun _ ↦ by simp [lhs, rhs, svBilinBracket])
      (fun _ ↦ by simp [lhs, rhs, svBilinBracket])
    dsimp [lhs, rhs, svBilinBracket]
    by_cases hpk : p = k
    · subst hpk; simp
    · have hne : p + m ≠ k + m := fun h ↦ hpk (by omega)
      simp [hpk, hne]
  exact DFunLike.congr_fun heq x

private lemma lie_svM_eq_zero_of_no_L {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hL : ∀ k : ℤ, (svBasis ε).repr x (.L k) = 0) (m : ℤ) :
    ⁅x, svM (ε := ε) m⁆ = 0 := by
  apply (svBasis ε).repr.injective
  rw [map_zero]
  ext idx
  rcases idx with q | s | q
  · exact (isMSupported_lie_svM x m).1 q
  · exact (isMSupported_lie_svM x m).2 s
  · have hqm : q = (q - m) + m := by omega
    rw [hqm, repr_lie_svM_M x (q - m) m, hL (q - m), mul_zero, Finsupp.zero_apply]

private lemma repr_lie_svY_Y {ε : ShiftParam} (x : SchrodingerWitt ε) (k : ℤ)
    (n : ShiftedInt ε) :
    (svBasis ε).repr ⁅x, svY n⁆ (.Y (shiftByInt k n)) =
      ((k : ℂ) / 2 - (n : ℂ)) * (svBasis ε).repr x (.L k) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.Y (shiftByInt k n))).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svY n)))
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    ((k : ℂ) / 2 - (n : ℂ)) • (Finsupp.lapply (.L k)).comp (svBasis ε).repr.toLinearMap
  have heq : lhs = rhs := by
    refine svLinearMap_ext (fun p ↦ ?_) (fun _ ↦ by simp [lhs, rhs, svBilinBracket])
      (fun _ ↦ by simp [lhs, rhs, svBilinBracket])
    dsimp [lhs, rhs, svBilinBracket]
    by_cases hpk : p = k
    · subst hpk; simp
    · have hne : shiftByInt p n ≠ shiftByInt k n := fun h ↦ hpk (shiftByInt_injective_left n h)
      simp [hpk, hne]
  exact DFunLike.congr_fun heq x

private lemma repr_lie_svY_L {ε : ShiftParam} (x : SchrodingerWitt ε) (q : ℤ)
    (n : ShiftedInt ε) :
    (svBasis ε).repr ⁅x, svY n⁆ (.L q) = 0 := by
  let φ : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.L q)).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svY n)))
  have hφ : φ = 0 := svLinearMap_ext (fun _ ↦ by simp [φ, svBilinBracket])
    (fun _ ↦ by simp [φ, svBilinBracket]) (fun _ ↦ by simp [φ, svBilinBracket])
  exact DFunLike.congr_fun hφ x

private lemma repr_lie_svY_M {ε : ShiftParam} (x : SchrodingerWitt ε) (s n : ShiftedInt ε) :
    (svBasis ε).repr ⁅x, svY n⁆ (.M (addShiftedInt s n)) =
      ((s : ℂ) - (n : ℂ)) * (svBasis ε).repr x (.Y s) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M (addShiftedInt s n))).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svY n)))
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    ((s : ℂ) - (n : ℂ)) • (Finsupp.lapply (.Y s)).comp (svBasis ε).repr.toLinearMap
  have heq : lhs = rhs := by
    refine svLinearMap_ext (fun _ ↦ by simp [lhs, rhs, svBilinBracket]) (fun r ↦ ?_)
      (fun _ ↦ by simp [lhs, rhs, svBilinBracket])
    dsimp [lhs, rhs, svBilinBracket]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : addShiftedInt r n ≠ addShiftedInt s n := fun h ↦ hrs <| Subtype.ext <| by
        have hc := congrArg (Int.cast (R := ℂ)) h
        rw [cast_addShiftedInt, cast_addShiftedInt] at hc
        exact add_right_cancel hc
      simp [hrs, hne]
  exact DFunLike.congr_fun heq x

private lemma lie_svY_eq_of_single_Y {ε : ShiftParam} {x : SchrodingerWitt ε} {t : ShiftedInt ε}
    (hL : ∀ k : ℤ, (svBasis ε).repr x (.L k) = 0)
    (hY : ∀ r : ShiftedInt ε, r ≠ t → (svBasis ε).repr x (.Y r) = 0) (s : ShiftedInt ε) :
    ⁅x, svY s⁆ = (-(svBasis ε).repr x (.Y t)) • ⁅svY s, svY t⁆ := by
  apply (svBasis ε).repr.injective
  ext idx
  rcases idx with q | r | q
  · rw [repr_lie_svY_L]; simp [sv_lie_Y_Y]
  · obtain ⟨k, rfl⟩ := exists_int_add_shiftedInt_eq r s
    rw [repr_lie_svY_Y, hL k, mul_zero]; simp [sv_lie_Y_Y]
  · let r₀ : ShiftedInt ε := shiftByInt q (-s)
    have hq : q = addShiftedInt r₀ s := by
      dsimp [r₀]
      rw [addShiftedInt_shiftByInt_left, addShiftedInt_comm (-s) s, addShiftedInt_neg_self,
        add_zero]
    rw [hq, repr_lie_svY_M, sv_lie_Y_Y, smul_smul]
    by_cases hrt : r₀ = t
    · subst hrt
      rw [addShiftedInt_comm s r₀]
      simp [Finsupp.single_eq_same]
      ring
    · rw [hY r₀ hrt, mul_zero]
      have hne : addShiftedInt s t ≠ addShiftedInt r₀ s := fun h ↦ hrt <| Subtype.ext <| by
        have hc := congrArg (Int.cast (R := ℂ)) h
        rw [cast_addShiftedInt, cast_addShiftedInt] at hc
        linear_combination -hc
      simp [hne]

private lemma lie_svY_eq_zero_of_isMSupported {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) (s : ShiftedInt ε) :
    ⁅x, svY s⁆ = 0 := by
  have h := lie_svY_eq_of_single_Y (t := s) hx.1 (fun r _ ↦ hx.2 r) s
  rw [hx.2 s, neg_zero, zero_smul] at h
  exact h

private lemma repr_lie_svL_Y_of_no_L {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hL : ∀ k : ℤ, (svBasis ε).repr x (.L k) = 0) (m : ℤ) (s : ShiftedInt ε) :
    (svBasis ε).repr ⁅x, svL m⁆ (.Y (shiftByInt m s)) =
      ((s : ℂ) - (m : ℂ) / 2) * (svBasis ε).repr x (.Y s) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.Y (shiftByInt m s))).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svL m)))
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    ((s : ℂ) - (m : ℂ) / 2) • (Finsupp.lapply (.Y s)).comp (svBasis ε).repr.toLinearMap
  let diff : SchrodingerWitt ε →ₗ[ℂ] ℂ := lhs - rhs
  have hdiff_YM : ∀ idx : SVBasisIdx ε,
      (∀ k : ℤ, idx ≠ .L k) → diff (svBasis ε idx) = 0 := fun idx hno ↦ by
    rcases idx with k | r | k
    · exact absurd rfl (hno k)
    · rw [svBasis_Y]; dsimp [diff, lhs, rhs, svBilinBracket]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : shiftByInt m r ≠ shiftByInt m s :=
          fun h ↦ hrs (shiftByInt_injective_right m h)
        simp [hrs, hne]
    · rw [svBasis_M]; simp [diff, lhs, rhs, svBilinBracket]
  have hdiff_eq : diff x = 0 := by
    rw [← (svBasis ε).linearCombination_repr x]
    change diff (((svBasis ε).repr x).sum fun idx c ↦ c • svBasis ε idx) = 0
    rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    dsimp only
    rw [map_smul]
    rcases idx with k | r | k
    · rw [hL k, zero_smul]
    · rw [hdiff_YM (.Y r) (by simp), smul_zero]
    · rw [hdiff_YM (.M k) (by simp), smul_zero]
  exact sub_eq_zero.mp hdiff_eq

private lemma repr_lie_svL_M_of_isMSupported {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) (j m : ℤ) :
    (svBasis ε).repr ⁅x, svL m⁆ (.M (j + m)) = (j : ℂ) * (svBasis ε).repr x (.M j) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M (j + m))).comp ((svBasis ε).repr.toLinearMap.comp
      ((svBilinBracket ε).flip (svL m)))
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (j : ℂ) • (Finsupp.lapply (.M j)).comp (svBasis ε).repr.toLinearMap
  let diff : SchrodingerWitt ε →ₗ[ℂ] ℂ := lhs - rhs
  have hM : ∀ k : ℤ, diff (svM k) = 0 := fun k ↦ by
    dsimp [diff, lhs, rhs, svBilinBracket]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : k + m ≠ j + m := fun h ↦ hkj (by omega)
      simp [hkj, hne]
  have hdiff_eq : diff x = 0 := by
    rw [← (svBasis ε).linearCombination_repr x]
    change diff (((svBasis ε).repr x).sum fun idx c ↦ c • svBasis ε idx) = 0
    rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    dsimp only
    rw [map_smul]
    rcases idx with k | r | k
    · rw [hx.1 k, zero_smul]
    · rw [hx.2 r, zero_smul]
    · rw [svBasis_M, hM k, smul_zero]
  exact sub_eq_zero.mp hdiff_eq

private lemma isMSupported_lie_svL {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) (m : ℤ) :
    isMSupported ⁅x, svL (ε := ε) m⁆ := by
  refine ⟨fun q ↦ ?_, fun r ↦ ?_⟩
  · let φ : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (.L q)).comp ((svBasis ε).repr.toLinearMap.comp
        ((svBilinBracket ε).flip (svL m)))
    change φ x = 0
    rw [← (svBasis ε).linearCombination_repr x]
    change φ (((svBasis ε).repr x).sum fun idx c ↦ c • svBasis ε idx) = 0
    rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    dsimp only
    rw [map_smul]
    rcases idx with k | s | k
    · rw [hx.1 k, zero_smul]
    · rw [hx.2 s, zero_smul]
    · rw [svBasis_M]; simp [φ, svBilinBracket]
  · obtain ⟨s, hs⟩ : ∃ s : ShiftedInt ε, shiftByInt m s = r :=
      ⟨shiftByInt (-m) r, by rw [shiftByInt_shiftByInt, add_neg_cancel, shiftByInt_zero]⟩
    rw [← hs, repr_lie_svL_Y_of_no_L hx.1 m s, hx.2 s, mul_zero]

private lemma mem_center_of_isMSupported_of_lie_svL_zero {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) (h0 : ⁅x, svL (ε := ε) 0⁆ = 0) :
    x ∈ LieAlgebra.center ℂ (SchrodingerWitt ε) := by
  rw [mem_sv_center_iff]
  refine ⟨(svBasis ε).repr x (.M 0), (svBasis ε).repr.injective ?_⟩
  ext idx
  rcases idx with k | s | k
  · simp [hx.1 k]
  · simp [hx.2 s]
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hm := repr_lie_svL_M_of_isMSupported hx k 0
      rw [add_zero, h0, map_zero, Finsupp.zero_apply] at hm
      have hxk : (svBasis ε).repr x (.M k) = 0 :=
        (mul_eq_zero.mp hm.symm).resolve_left (Int.cast_ne_zero.mpr hk0)
      simp [hxk, hk0]

private lemma no_L_of_isMSupported_lie_svY {ε : ShiftParam} {x : SchrodingerWitt ε}
    (h : ∀ n : ShiftedInt ε, isMSupported ⁅x, svY n⁆) (k : ℤ) :
    (svBasis ε).repr x (.L k) = 0 := by
  obtain ⟨n, hn⟩ := exists_shiftedInt_ne ε ((k : ℂ) / 2)
  have hy := (h n).2 (shiftByInt k n)
  rw [repr_lie_svY_Y] at hy
  exact (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hn.symm)

private lemma isMSupported_of_no_L_of_isMSupported_lie_svL {ε : ShiftParam}
    {x : SchrodingerWitt ε} (hL : ∀ k : ℤ, (svBasis ε).repr x (.L k) = 0)
    (hY : ∀ m : ℤ, isMSupported ⁅x, svL (ε := ε) m⁆) :
    isMSupported x := by
  refine ⟨hL, fun s ↦ ?_⟩
  have h0 := (hY 0).2 (shiftByInt 0 s)
  have h2 := (hY 2).2 (shiftByInt 2 s)
  rw [repr_lie_svL_Y_of_no_L hL 0 s] at h0
  rw [repr_lie_svL_Y_of_no_L hL 2 s] at h2
  push_cast at h0 h2
  linear_combination h0 - h2

private lemma isLieBiderivation_flip {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : IsLieBiderivation φ) : IsLieBiderivation φ.flip := by
  obtain ⟨h1, h2⟩ := isDeltaBiderivation_iff_isDeltaDerivation.mp hφ
  exact isDeltaBiderivation_iff_isDeltaDerivation.mpr ⟨h2, h1⟩

private lemma biderivation_slice_decomp {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : IsLieBiderivation φ) :
    (∀ y : SchrodingerWitt ε, ∃ (a : SchrodingerWitt ε) (c₁ c₂ : ℂ),
      ∀ x : SchrodingerWitt ε, φ x y = ⁅a, x⁆ + c₁ • svD1 ε x + c₂ • svD2 ε x) ∧
    (∀ x : SchrodingerWitt ε, ∃ (b : SchrodingerWitt ε) (d₁ d₂ : ℂ),
      ∀ y : SchrodingerWitt ε, φ x y = ⁅b, y⁆ + d₁ • svD1 ε y + d₂ • svD2 ε y) := by
  have half_slice : ∀ {ψ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε},
      IsLieBiderivation ψ →
      ∀ y : SchrodingerWitt ε, ∃ (a : SchrodingerWitt ε) (c₁ c₂ : ℂ),
        ∀ x : SchrodingerWitt ε, ψ x y = ⁅a, x⁆ + c₁ • svD1 ε x + c₂ • svD2 ε x := by
    intro ψ hψ
    obtain ⟨hleft, hright⟩ := isDeltaBiderivation_iff_isDeltaDerivation.mp hψ
    have hM0_cent : ∀ z : SchrodingerWitt ε,
        ψ (svM 0) z ∈ LieAlgebra.center ℂ (SchrodingerWitt ε) := fun z ↦ by
      obtain ⟨a, c₁, c₂, c₃, hd⟩ :=
        sv_derivation_exists_inner_add_outer (hleft z).toLieDerivation
      have heval := congrArg (fun d ↦ d (svM 0)) hd
      simp only [LieAlgebra.IsDeltaDerivation.toLieDerivation_apply, LinearMap.flip_apply,
        LieDerivation.add_apply, LieDerivation.smul_apply, LieDerivation.ad_apply_apply,
        sv_lie_svM_zero, svD1_svM, svD2_svM, svD3_svM, smul_zero, zero_add, smul_smul] at heval
      exact (mem_sv_center_iff _).mpr ⟨c₃ * 2, heval⟩
    have hM0_der0 : LieAlgebra.IsDeltaDerivation (0 : ℂ) (ψ (svM 0)) := by
      rw [LieAlgebra.isDeltaDerivation_iff]
      intro u v
      rw [(hright (svM 0)).map_lie u v, one_smul, zero_smul]
      have hu : ⁅ψ (svM 0) u, v⁆ = 0 := by
        rw [← lie_skew (ψ (svM 0) u) v,
          (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp (hM0_cent u) v, neg_zero]
      have hv : ⁅u, ψ (svM 0) v⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp (hM0_cent v) u
      rw [hu, hv, add_zero]
    have hM0_zero : ψ (svM 0) = 0 :=
      hM0_der0.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top (sv_derivedSeries_one_eq_top ε)
    intro y
    obtain ⟨a, c₁, c₂, c₃, hd⟩ :=
      sv_derivation_exists_inner_add_outer (hleft y).toLieDerivation
    have h0 := congrArg (fun d ↦ d (svM 0)) hd
    simp only [LieAlgebra.IsDeltaDerivation.toLieDerivation_apply, LinearMap.flip_apply,
      hM0_zero, LinearMap.zero_apply, LieDerivation.add_apply, LieDerivation.smul_apply,
      LieDerivation.ad_apply_apply, sv_lie_svM_zero, svD1_svM, svD2_svM, svD3_svM,
      smul_zero, zero_add, smul_smul] at h0
    have hc₃ : c₃ = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h0.symm).resolve_right (svM_ne_zero 0))).resolve_right
        two_ne_zero
    refine ⟨a, c₁, c₂, fun x ↦ ?_⟩
    have hx := congrArg (fun d ↦ d x) hd
    simpa [hc₃, LieDerivation.ad_apply_apply] using hx
  refine ⟨half_slice hφ, fun x ↦ ?_⟩
  obtain ⟨b, d₁, d₂, hb⟩ := half_slice (isLieBiderivation_flip hφ) x
  exact ⟨b, d₁, d₂, fun y ↦ hb y⟩

private lemma biderivation_svM_vanish {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : IsLieBiderivation φ) :
    (∀ (m : ℤ) (n : ShiftedInt ε), φ (svM m) (svY n) = 0) ∧
    (∀ (n : ShiftedInt ε) (m : ℤ), φ (svY n) (svM m) = 0) ∧
    (∀ m n : ℤ, φ (svM m) (svM n) = 0) := by
  have hleft_M : ∀ {ψ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε},
      IsLieBiderivation ψ →
      (∀ (m : ℤ) (n : ShiftedInt ε), ψ (svM m) (svY n) = 0) ∧
        (∀ m n : ℤ, ψ (svM m) (svM n) = 0) := by
    intro ψ hψ
    obtain ⟨hLslice, hRslice⟩ := biderivation_slice_decomp hψ
    have hM_supp : ∀ (m : ℤ) (y : SchrodingerWitt ε), isMSupported (ψ (svM m) y) := fun m y ↦ by
      obtain ⟨a, c₁, c₂, ha⟩ := hLslice y
      have hm := ha (svM m)
      simp only [svD1_svM, svD2_svM, smul_zero, add_zero] at hm
      rw [hm]
      exact isMSupported_lie_svM a m
    have hb_supp : ∀ m : ℤ, ∃ (b : SchrodingerWitt ε) (d₁ d₂ : ℂ),
        isMSupported b ∧
        ∀ y : SchrodingerWitt ε, ψ (svM m) y = ⁅b, y⁆ + d₁ • svD1 ε y + d₂ • svD2 ε y := fun m ↦ by
      obtain ⟨b, d₁, d₂, hb⟩ := hRslice (svM m)
      have hbL : ∀ k : ℤ, (svBasis ε).repr b (.L k) = 0 :=
        no_L_of_isMSupported_lie_svY fun n ↦ by
          have hn := hb (svY n)
          simp only [svD1_svY, svD2_svY, smul_zero, add_zero] at hn
          rw [← hn]; exact hM_supp m (svY n)
      have hb_isM : isMSupported b :=
        isMSupported_of_no_L_of_isMSupported_lie_svL hbL fun k ↦ by
          have hk := hb (svL k)
          simp only [svD1_svL, svD2_svL, smul_smul] at hk
          have hsub : ⁅b, svL k⁆ = ψ (svM m) (svL k) - d₁ • svM k - (d₂ * (k : ℂ)) • svM k := by
            rw [hk]; abel
          rw [hsub]
          exact isMSupported_sub (isMSupported_sub (hM_supp m (svL k))
            (isMSupported_smul d₁ (isMSupported_svM k)))
            (isMSupported_smul _ (isMSupported_svM k))
      exact ⟨b, d₁, d₂, hb_isM, hb⟩
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
    · obtain ⟨b, d₁, d₂, hbM, hb⟩ := hb_supp m
      rw [hb (svY n), lie_svY_eq_zero_of_isMSupported hbM n]
      simp [svD1_svY, svD2_svY]
    · obtain ⟨b, d₁, d₂, hbM, hb⟩ := hb_supp m
      rw [hb (svM n), lie_svM_eq_zero_of_no_L hbM.1 n]
      simp [svD1_svM, svD2_svM]
  obtain ⟨hMY, hMM⟩ := hleft_M hφ
  obtain ⟨hYM, _⟩ := hleft_M (isLieBiderivation_flip hφ)
  exact ⟨hMY, fun n m ↦ hYM m n, hMM⟩

private lemma biderivation_exists_lam_on_svY {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : IsLieBiderivation φ) :
    ∃ lam : ℂ, ∀ s t : ShiftedInt ε, φ (svY s) (svY t) = lam • ⁅svY s, svY t⁆ := by
  obtain ⟨hLslice, hRslice⟩ := biderivation_slice_decomp hφ
  obtain ⟨hMY, hYM, _⟩ := biderivation_svM_vanish hφ
  have ha_Y : ∀ t : ShiftedInt ε, ∃ a : SchrodingerWitt ε,
      (∀ k : ℤ, (svBasis ε).repr a (.L k) = 0) ∧
      ∀ s : ShiftedInt ε, φ (svY s) (svY t) = ⁅a, svY s⁆ := fun t ↦ by
    obtain ⟨a, c₁, c₂, ha⟩ := hLslice (svY t)
    have hM1 := ha (svM 1)
    rw [hMY 1 t] at hM1
    simp only [svD1_svM, svD2_svM, smul_zero, add_zero] at hM1
    refine ⟨a, fun k ↦ ?_, fun s ↦ ?_⟩
    · have hk := repr_lie_svM_M a k 1
      rw [← hM1, map_zero, Finsupp.zero_apply, Int.cast_one, neg_one_mul] at hk
      exact neg_eq_zero.mp hk.symm
    · simpa using ha (svY s)
  have hb_Y : ∀ s : ShiftedInt ε, ∃ b : SchrodingerWitt ε,
      (∀ k : ℤ, (svBasis ε).repr b (.L k) = 0) ∧
      ∀ t : ShiftedInt ε, φ (svY s) (svY t) = ⁅b, svY t⁆ := fun s ↦ by
    obtain ⟨b, d₁, d₂, hb⟩ := hRslice (svY s)
    have hM1 := hb (svM 1)
    rw [hYM s 1] at hM1
    simp only [svD1_svM, svD2_svM, smul_zero, add_zero] at hM1
    refine ⟨b, fun k ↦ ?_, fun t ↦ ?_⟩
    · have hk := repr_lie_svM_M b k 1
      rw [← hM1, map_zero, Finsupp.zero_apply, Int.cast_one, neg_one_mul] at hk
      exact neg_eq_zero.mp hk.symm
    · simpa using hb (svY t)
  have hf_ex : ∀ t : ShiftedInt ε, ∃ f : ℂ, ∀ s : ShiftedInt ε,
      φ (svY s) (svY t) = f • ⁅svY s, svY t⁆ := fun t ↦ by
    obtain ⟨a, haL, ha⟩ := ha_Y t
    have ha_single : ∀ r : ShiftedInt ε, r ≠ t → (svBasis ε).repr a (.Y r) = 0 :=
      fun r hrt ↦ by
      let s₀ : ShiftedInt ε := shiftByInt (twoMulShiftedInt t) (-r)
      obtain ⟨b, _, hb⟩ := hb_Y s₀
      have hidx : addShiftedInt r s₀ = addShiftedInt t t := Int.cast_injective (α := ℂ) <| by
        simp [s₀, cast_twoMulShiftedInt]; ring
      have heq := congrArg (fun u ↦ (svBasis ε).repr u (.M (addShiftedInt r s₀)))
        ((ha s₀).symm.trans (hb t))
      rw [repr_lie_svY_M a r s₀, hidx, repr_lie_svY_M b t t, sub_self, zero_mul] at heq
      have hcoef : (r : ℂ) - (s₀ : ℂ) ≠ 0 := by
        simp only [s₀, val_shiftByInt, cast_twoMulShiftedInt, val_neg_shiftedInt]
        intro hc
        apply hrt
        apply Subtype.ext
        linear_combination hc / 2
      exact (mul_eq_zero.mp heq).resolve_left hcoef
    exact ⟨-(svBasis ε).repr a (.Y t),
      fun s ↦ (ha s).trans (lie_svY_eq_of_single_Y haL ha_single s)⟩
  have hg_ex : ∀ s : ShiftedInt ε, ∃ g : ℂ, ∀ t : ShiftedInt ε,
      φ (svY s) (svY t) = g • ⁅svY s, svY t⁆ := fun s ↦ by
    obtain ⟨b, hbL, hb⟩ := hb_Y s
    have hb_single : ∀ r : ShiftedInt ε, r ≠ s → (svBasis ε).repr b (.Y r) = 0 := fun r hrs ↦ by
      let t₀ : ShiftedInt ε := shiftByInt (twoMulShiftedInt s) (-r)
      obtain ⟨a, _, ha⟩ := ha_Y t₀
      have hidx : addShiftedInt r t₀ = addShiftedInt s s := Int.cast_injective (α := ℂ) <| by
        simp [t₀, cast_twoMulShiftedInt]; ring
      have heq := congrArg (fun u ↦ (svBasis ε).repr u (.M (addShiftedInt r t₀)))
        ((hb t₀).symm.trans (ha s))
      rw [repr_lie_svY_M b r t₀, hidx, repr_lie_svY_M a s s, sub_self, zero_mul] at heq
      have hcoef : (r : ℂ) - (t₀ : ℂ) ≠ 0 := by
        simp only [t₀, val_shiftByInt, cast_twoMulShiftedInt, val_neg_shiftedInt]
        intro hc
        apply hrs
        apply Subtype.ext
        linear_combination hc / 2
      exact (mul_eq_zero.mp heq).resolve_left hcoef
    refine ⟨(svBasis ε).repr b (.Y s), fun t ↦ ?_⟩
    rw [hb t, lie_svY_eq_of_single_Y hbL hb_single t, ← lie_skew (svY s) (svY t),
      smul_neg, neg_smul]
  choose f hf using hf_ex
  choose g hg using hg_ex
  have hfg : ∀ s t : ShiftedInt ε, s ≠ t → g s = f t := fun s t hst ↦ by
    have heq : (g s - f t) • ⁅svY s, svY t⁆ = 0 := by
      rw [sub_smul, ← hg s t, ← hf t s, sub_self]
    rw [sv_lie_Y_Y, smul_smul] at heq
    have hmul := (smul_eq_zero.mp heq).resolve_right (svM_ne_zero _)
    have hst' : (s : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hst (Subtype.ext h)
    have hmul' : (g s - f t) * ((s : ℂ) - (t : ℂ)) = 0 := hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right hst')
  let t₀ : ShiftedInt ε := mkShiftedInt ε 0
  let s₁ : ShiftedInt ε := mkShiftedInt ε 1
  let s₂ : ShiftedInt ε := mkShiftedInt ε 2
  have hs₁t₀ : s₁ ≠ t₀ := fun h ↦ by have := mkShiftedInt_injective ε h; omega
  have hs₂t₀ : s₂ ≠ t₀ := fun h ↦ by have := mkShiftedInt_injective ε h; omega
  have hs₂s₁ : s₂ ≠ s₁ := fun h ↦ by have := mkShiftedInt_injective ε h; omega
  have hgs₁ : g s₁ = f t₀ := hfg s₁ t₀ hs₁t₀
  have hgs₂ : g s₂ = f t₀ := hfg s₂ t₀ hs₂t₀
  have hf_const : ∀ t : ShiftedInt ε, f t = f t₀ := fun t ↦ by
    by_cases hts₁ : t = s₁
    · subst hts₁; exact (hfg s₂ s₁ hs₂s₁).symm.trans hgs₂
    · exact (hfg s₁ t (Ne.symm hts₁)).symm.trans hgs₁
  exact ⟨f t₀, fun s t ↦ (hf t s).trans (by rw [hf_const t])⟩

private lemma biderivation_right_svY_and_svL_svM_vanish {ε : ShiftParam}
    {θ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hθ : IsLieBiderivation θ) (hθYY : ∀ s t : ShiftedInt ε, θ (svY s) (svY t) = 0) :
    (∀ (x : SchrodingerWitt ε) (t : ShiftedInt ε), θ x (svY t) = 0) ∧
      (∀ (m : ℤ) (n : ℤ), θ (svL m) (svM n) = 0) := by
  obtain ⟨hLslice, hRslice⟩ := biderivation_slice_decomp hθ
  obtain ⟨hMY, _, _⟩ := biderivation_svM_vanish hθ
  have ha_supp : ∀ t : ShiftedInt ε, ∃ (a : SchrodingerWitt ε) (c₁ c₂ : ℂ),
      isMSupported a ∧
      ∀ x : SchrodingerWitt ε, θ x (svY t) = ⁅a, x⁆ + c₁ • svD1 ε x + c₂ • svD2 ε x := fun t ↦ by
    obtain ⟨a, c₁, c₂, ha⟩ := hLslice (svY t)
    have haL : ∀ k : ℤ, (svBasis ε).repr a (.L k) = 0 := fun k ↦ by
      have hM1 := ha (svM 1)
      rw [hMY 1 t] at hM1
      simp only [svD1_svM, svD2_svM, smul_zero, add_zero] at hM1
      have hk := repr_lie_svM_M a k 1
      rw [← hM1, map_zero, Finsupp.zero_apply, Int.cast_one, neg_one_mul] at hk
      exact neg_eq_zero.mp hk.symm
    have haY : ∀ r : ShiftedInt ε, (svBasis ε).repr a (.Y r) = 0 := fun r ↦ by
      let s₁ : ShiftedInt ε := shiftByInt 1 r
      have hs := ha (svY s₁)
      rw [hθYY s₁ t] at hs
      simp only [svD1_svY, svD2_svY, smul_zero, add_zero] at hs
      have hm := repr_lie_svY_M a r s₁
      rw [← hs, map_zero, Finsupp.zero_apply, val_shiftByInt, Int.cast_one] at hm
      have h1 : -1 * (svBasis ε).repr a (.Y r) = 0 := by linear_combination hm.symm
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    exact ⟨a, c₁, c₂, ⟨haL, haY⟩, ha⟩
  have hLY_supp : ∀ (m : ℤ) (t : ShiftedInt ε), isMSupported (θ (svL m) (svY t)) := fun m t ↦ by
    obtain ⟨a, c₁, c₂, haM, ha⟩ := ha_supp t
    rw [ha (svL m), svD1_svL, svD2_svL, smul_smul]
    exact isMSupported_add (isMSupported_add (isMSupported_lie_svL haM m)
      (isMSupported_smul c₁ (isMSupported_svM m)))
      (isMSupported_smul _ (isMSupported_svM m))
  have hb_Lm : ∀ m : ℤ, ∃ (b : SchrodingerWitt ε) (d₁ d₂ : ℂ),
      (∀ k : ℤ, (svBasis ε).repr b (.L k) = 0) ∧
      ∀ y : SchrodingerWitt ε, θ (svL m) y = ⁅b, y⁆ + d₁ • svD1 ε y + d₂ • svD2 ε y := fun m ↦ by
    obtain ⟨b, d₁, d₂, hb⟩ := hRslice (svL m)
    refine ⟨b, d₁, d₂, no_L_of_isMSupported_lie_svY (fun t ↦ ?_), hb⟩
    have ht := hb (svY t)
    simp only [svD1_svY, svD2_svY, smul_zero, add_zero] at ht
    rw [← ht]; exact hLY_supp m t
  have hLM : ∀ m n : ℤ, θ (svL m) (svM n) = 0 := fun m n ↦ by
    obtain ⟨b, d₁, d₂, hbL, hb⟩ := hb_Lm m
    rw [hb (svM n), lie_svM_eq_zero_of_no_L hbL n]
    simp [svD1_svM, svD2_svM]
  have hL0_shift_eq : ∀ (t : ShiftedInt ε) (q : ℤ), q ≠ 0 →
      (svBasis ε).repr (θ (svL 0) (svY t)) (.M q) =
        (svBasis ε).repr (θ (svL 1) (svY t)) (.M (q + 1)) := fun t q hq ↦ by
    obtain ⟨a, c₁, c₂, haM, ha⟩ := ha_supp t
    have h0 := ha (svL 0)
    have h1 := ha (svL 1)
    simp only [svD1_svL, svD2_svL, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
      smul_zero, add_zero] at h0 h1
    have hq1 : q + 1 ≠ 1 := by omega
    have hne0 : SVBasisIdx.M (ε := ε) 0 ≠ .M q := fun h ↦ hq (SVBasisIdx.M.inj h).symm
    have hne1 : SVBasisIdx.M (ε := ε) 1 ≠ .M (q + 1) := fun h ↦ hq1 (SVBasisIdx.M.inj h).symm
    have hr0 : (svBasis ε).repr (θ (svL 0) (svY t)) (.M q) =
        (q : ℂ) * (svBasis ε).repr a (.M q) := by
      rw [h0, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, svBasis_repr_svM,
        Finsupp.single_eq_of_ne hne0.symm, smul_zero, add_zero]
      simpa using repr_lie_svL_M_of_isMSupported haM q 0
    have hr1 : (svBasis ε).repr (θ (svL 1) (svY t)) (.M (q + 1)) =
        (q : ℂ) * (svBasis ε).repr a (.M q) := by
      rw [h1, map_add, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, svBasis_repr_svM,
        Finsupp.single_eq_of_ne hne1.symm, smul_zero, add_zero, smul_zero, add_zero]
      exact repr_lie_svL_M_of_isMSupported haM q 1
    exact hr0.trans hr1.symm
  obtain ⟨b₀, _, _, hb₀L, hb₀⟩ := hb_Lm 0
  obtain ⟨b₁, _, _, hb₁L, hb₁⟩ := hb_Lm 1
  have hb₀Y_and_b₁Y : ∀ r : ShiftedInt ε,
      (svBasis ε).repr b₀ (.Y r) = 0 ∧ (svBasis ε).repr b₁ (.Y (shiftByInt 1 r)) = 0 :=
    fun r ↦ by
      let A : ℂ := (svBasis ε).repr b₀ (.Y r)
      let B : ℂ := (svBasis ε).repr b₁ (.Y (shiftByInt 1 r))
      have hrel : ∀ t : ShiftedInt ε, addShiftedInt r t ≠ 0 →
          ((r : ℂ) - (t : ℂ)) * A = ((r : ℂ) + 1 - (t : ℂ)) * B := fun t hq ↦ by
        have heq := hL0_shift_eq t (addShiftedInt r t) hq
        have hidx : addShiftedInt r t + 1 = addShiftedInt (shiftByInt 1 r) t := by
          rw [addShiftedInt_shiftByInt_left]; omega
        have he0 := hb₀ (svY t)
        have he1 := hb₁ (svY t)
        simp only [svD1_svY, svD2_svY, smul_zero, add_zero] at he0 he1
        rw [he0, he1, hidx, repr_lie_svY_M b₀ r t, repr_lie_svY_M b₁ (shiftByInt 1 r) t,
          val_shiftByInt, Int.cast_one] at heq
        dsimp [A, B]
        linear_combination heq
      let t₁ : ShiftedInt ε := shiftByInt 1 (-r)
      let t₂ : ShiftedInt ε := shiftByInt 2 (-r)
      have ht₁ : addShiftedInt r t₁ ≠ 0 := by
        dsimp [t₁]; rw [addShiftedInt_shiftByInt_right, addShiftedInt_neg_self]; omega
      have ht₂ : addShiftedInt r t₂ ≠ 0 := by
        dsimp [t₂]; rw [addShiftedInt_shiftByInt_right, addShiftedInt_neg_self]; omega
      have eq1 := hrel t₁ ht₁
      have eq2 := hrel t₂ ht₂
      simp only [t₁, t₂, val_shiftByInt, val_neg_shiftedInt, Int.cast_one,
        Int.cast_ofNat] at eq1 eq2
      have hAB : B = A := by linear_combination eq2 - eq1
      have hA : A = 0 := by rw [hAB] at eq1; linear_combination -eq1
      exact ⟨hA, hAB.trans hA⟩
  have hb₀_isM : isMSupported b₀ := ⟨hb₀L, fun r ↦ (hb₀Y_and_b₁Y r).1⟩
  have hb₁_isM : isMSupported b₁ := ⟨hb₁L, fun s ↦ by
    have hs : shiftByInt 1 (shiftByInt (-1) s) = s := by
      rw [shiftByInt_shiftByInt]; norm_num
    rw [← hs]; exact (hb₀Y_and_b₁Y (shiftByInt (-1) s)).2⟩
  have hL0Y : ∀ t : ShiftedInt ε, θ (svL 0) (svY t) = 0 := fun t ↦ by
    rw [hb₀ (svY t), lie_svY_eq_zero_of_isMSupported hb₀_isM t]
    simp [svD1_svY, svD2_svY]
  have hL1Y : ∀ t : ShiftedInt ε, θ (svL 1) (svY t) = 0 := fun t ↦ by
    rw [hb₁ (svY t), lie_svY_eq_zero_of_isMSupported hb₁_isM t]
    simp [svD1_svY, svD2_svY]
  refine ⟨fun x t ↦ ?_, hLM⟩
  obtain ⟨a, c₁, c₂, haM, ha⟩ := ha_supp t
  have he0 := ha (svL 0)
  rw [hL0Y t, svD1_svL, svD2_svL, Int.cast_zero, zero_smul, smul_zero, add_zero] at he0
  have hc₁ : c₁ = 0 := by
    have hm0 := congrArg (fun u ↦ (svBasis ε).repr u (.M 0)) he0.symm
    have h00 := repr_lie_svL_M_of_isMSupported haM 0 0
    rw [add_zero, Int.cast_zero, zero_mul] at h00
    rw [map_zero, Finsupp.zero_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      h00, zero_add, svBasis_repr_svM, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm0
    exact hm0
  have ha_L0 : ⁅a, svL (ε := ε) 0⁆ = 0 := by rw [hc₁, zero_smul, add_zero] at he0; exact he0.symm
  have ha_cent := mem_center_of_isMSupported_of_lie_svL_zero haM ha_L0
  have ha_lie : ∀ z : SchrodingerWitt ε, ⁅a, z⁆ = 0 := fun z ↦ by
    rw [← lie_skew a z, (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp ha_cent z, neg_zero]
  have he1 := ha (svL 1)
  rw [hL1Y t, ha_lie (svL 1), hc₁, zero_smul, zero_add, zero_add, svD2_svL, Int.cast_one,
    one_smul] at he1
  have hc₂ : c₂ = 0 := (smul_eq_zero.mp he1.symm).resolve_right (svM_ne_zero 1)
  rw [ha x, ha_lie x, hc₁, hc₂, zero_smul, zero_smul, add_zero, add_zero]

private lemma biderivation_offL_vanish_of_svY_zero {ε : ShiftParam}
    {ψ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hψ : IsLieBiderivation ψ)
    (hYY : ∀ s t : ShiftedInt ε, ψ (svY s) (svY t) = 0) :
    (∀ (x : SchrodingerWitt ε) (t : ShiftedInt ε), ψ x (svY t) = 0) ∧
    (∀ (s : ShiftedInt ε) (y : SchrodingerWitt ε), ψ (svY s) y = 0) ∧
    (∀ (x : SchrodingerWitt ε) (m : ℤ), ψ x (svM m) = 0) ∧
    (∀ (m : ℤ) (y : SchrodingerWitt ε), ψ (svM m) y = 0) ∧
    (∀ m n : ℤ, isMSupported (ψ (svL m) (svL n))) := by
  obtain ⟨hXY, hLM⟩ := biderivation_right_svY_and_svL_svM_vanish hψ hYY
  obtain ⟨hYX_flip, hML_flip⟩ :=
    biderivation_right_svY_and_svL_svM_vanish (isLieBiderivation_flip hψ) (fun s t ↦ hYY t s)
  obtain ⟨hMY, hYM, hMM⟩ := biderivation_svM_vanish hψ
  have hXM : ∀ (x : SchrodingerWitt ε) (m : ℤ), ψ x (svM m) = 0 := fun x m ↦ by
    have heq : ψ.flip (svM m) = 0 := svLinearMap_ext
      (fun k ↦ hLM k m) (fun s ↦ hYM s m) (fun k ↦ hMM k m)
    exact DFunLike.congr_fun heq x
  have hMX : ∀ (m : ℤ) (y : SchrodingerWitt ε), ψ (svM m) y = 0 := fun m y ↦ by
    have heq : ψ (svM m) = 0 := svLinearMap_ext
      (fun k ↦ hML_flip k m) (fun s ↦ hMY m s) (fun k ↦ hMM m k)
    exact DFunLike.congr_fun heq y
  refine ⟨hXY, fun s y ↦ hYX_flip y s, hXM, hMX, fun m n ↦ ?_⟩
  obtain ⟨_, hRslice⟩ := biderivation_slice_decomp hψ
  obtain ⟨b, d₁, d₂, hb⟩ := hRslice (svL m)
  have hb_Y0 : ∀ t : ShiftedInt ε, ⁅b, svY t⁆ = 0 := fun t ↦ by
    have ht := hb (svY t)
    rw [hXY (svL m) t] at ht
    simp only [svD1_svY, svD2_svY, smul_zero, add_zero] at ht
    exact ht.symm
  have hbL : ∀ k : ℤ, (svBasis ε).repr b (.L k) = 0 :=
    no_L_of_isMSupported_lie_svY fun t ↦ by rw [hb_Y0 t]; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hbY : ∀ r : ShiftedInt ε, (svBasis ε).repr b (.Y r) = 0 := fun r ↦ by
    let t₁ : ShiftedInt ε := shiftByInt 1 r
    have hm := repr_lie_svY_M b r t₁
    rw [hb_Y0 t₁, map_zero, Finsupp.zero_apply, val_shiftByInt, Int.cast_one] at hm
    have h1 : -1 * (svBasis ε).repr b (.Y r) = 0 := by linear_combination hm.symm
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hbM : isMSupported b := ⟨hbL, hbY⟩
  rw [hb (svL n), svD1_svL, svD2_svL, smul_smul]
  exact isMSupported_add (isMSupported_add (isMSupported_lie_svL hbM n)
    (isMSupported_smul d₁ (isMSupported_svM n)))
    (isMSupported_smul _ (isMSupported_svM n))

private noncomputable def svMCoords (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (svBasis ε).constr ℂ fun
    | .L _ => 0
    | .Y _ => 0
    | .M i => Finsupp.single i 1

private lemma svMCoords_apply {ε : ShiftParam} (x : SchrodingerWitt ε) (i : ℤ) :
    svMCoords ε x i = (svBasis ε).repr x (.M i) := by
  let lhs : SchrodingerWitt ε →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp (svMCoords ε)
  let rhs : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M i)).comp (svBasis ε).repr.toLinearMap
  have heq : lhs = rhs := svLinearMap_ext
    (fun m ↦ by rw [← svBasis_L]; simp [lhs, rhs, svMCoords])
    (fun s ↦ by rw [← svBasis_Y]; simp [lhs, rhs, svMCoords])
    (fun m ↦ by
      rw [← svBasis_M]
      dsimp [lhs, rhs, svMCoords]
      by_cases hmi : m = i
      · subst hmi; simp
      · simp [hmi])
  exact DFunLike.congr_fun heq x

private lemma sum_svMCoords_eq_of_isMSupported {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) :
    ((svMCoords ε x).sum fun i c ↦ c • svM (ε := ε) i) = x := by
  apply (svBasis ε).repr.injective
  ext idx
  change (svBasis ε).repr (∑ i ∈ (svMCoords ε x).support, (svMCoords ε x i) • svM i) idx =
    (svBasis ε).repr x idx
  rw [map_sum]
  rw [Finset.sum_apply']
  rcases idx with k | s | k
  · rw [hx.1 k]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  · rw [hx.2 s]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  · by_cases hk : k ∈ (svMCoords ε x).support
    · rw [Finset.sum_eq_single k]
      · simp [svMCoords_apply]
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero]
      · have h0 : svMCoords ε x k = 0 := Finsupp.notMem_support_iff.mp hk
        rw [svMCoords_apply] at h0; exact h0.symm
      · intro i hi
        have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
        simp [hne]

private lemma repr_svL0_lie_M_of_isMSupported {ε : ShiftParam} {x : SchrodingerWitt ε}
    (hx : isMSupported x) (k : ℤ) :
    (svBasis ε).repr ⁅svL (ε := ε) 0, x⁆ (.M k) = -(k : ℂ) * (svBasis ε).repr x (.M k) := by
  have hskew : ⁅svL (ε := ε) 0, x⁆ = -⁅x, svL 0⁆ := (lie_skew _ _).symm
  rw [hskew, map_neg, Finsupp.neg_apply]
  have h := repr_lie_svL_M_of_isMSupported hx k 0
  rw [add_zero] at h
  rw [h]; ring

private lemma eq_of_svM_smul_eq' {ε : ShiftParam} {k : ℤ} {b₁ b₂ : ℂ}
    (h : b₁ • svM (ε := ε) k = b₂ • svM k) : b₁ = b₂ := by
  simpa using congrArg (fun u ↦ (svBasis ε).repr u (.M k)) h

private lemma biderivation_svL0_right_eq_zero {ε : ShiftParam}
    {ω : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hω : IsLieBiderivation ω)
    (hLL_M : ∀ m n : ℤ, isMSupported (ω (svL m) (svL n)))
    (h00 : ω (svL 0) (svL 0) = 0) :
    ∀ n : ℤ, ω (svL 0) (svL n) = 0 := by
  let α : ℤ → ℂ := fun n ↦ (svBasis ε).repr (ω (svL 0) (svL n)) (.M n)
  have hα0 : α 0 = 0 := by simp [α, h00]
  have hL0n : ∀ n : ℤ, ω (svL 0) (svL n) = α n • svM n := fun n ↦ by
    have hrel := hω.map_lie_right (svL 0) (svL 0) (svL n)
    rw [sv_lie_L_L, Int.cast_zero, zero_sub, zero_add, map_smul, one_smul, h00, zero_lie,
      zero_add] at hrel
    apply (svBasis ε).repr.injective
    ext idx
    rcases idx with k | s | k
    · rw [(hLL_M 0 n).1 k]; simp
    · rw [(hLL_M 0 n).2 s]; simp
    · by_cases hkn : k = n
      · subst hkn; simp [α]
      · have hm := congrArg (fun u ↦ (svBasis ε).repr u (.M k)) hrel
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
          repr_svL0_lie_M_of_isMSupported (hLL_M 0 n) k] at hm
        have hmul : ((k : ℂ) - (n : ℂ)) * (svBasis ε).repr (ω (svL 0) (svL n)) (.M k) = 0 := by
          linear_combination hm
        have hne_c : (k : ℂ) - (n : ℂ) ≠ 0 := by
          rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkn)
        have hck : (svBasis ε).repr (ω (svL 0) (svL n)) (.M k) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left hne_c
        simp [hck, hkn]
  have hfeq : ∀ p q : ℤ,
      ((p + 0 : ℤ) : ℂ) * α p - ((q + 0 : ℤ) : ℂ) * α q =
        ((p : ℂ) - (q : ℂ)) * α (p + q) := fun p q ↦ by
    have hrel := hω.map_lie_right (svL 0) (svL p) (svL q)
    rw [sv_lie_L_L, map_smul, hL0n (p + q), one_smul, hL0n p, hL0n q, smul_lie, lie_smul,
      sv_lie_M_L, sv_lie_L_M, smul_smul, smul_smul, smul_smul, ← add_smul] at hrel
    have hm := eq_of_svM_smul_eq' hrel
    push_cast
    linear_combination -hm
  obtain ⟨β₁, c, _, hα_all⟩ := zero_functional_eq 0 α α hfeq
  have hβ₁ : β₁ = 0 := by
    have h0 := hα_all 0
    rw [hα0] at h0; push_cast at h0; linear_combination -h0
  have hα_lin : ∀ n : ℤ, α n = c * (n : ℂ) := fun n ↦ by
    have hn := hα_all n
    rw [hβ₁, add_zero, zero_add] at hn
    exact hn
  have hcoord_mn : ∀ m n : ℤ, n ≠ 0 →
      (svBasis ε).repr (ω (svL m) (svL n)) (.M (m + n)) = c * (n : ℂ) := fun m n hn ↦ by
    have hrel := hω.map_lie_left (svL m) (svL 0) (svL n)
    rw [sv_lie_L_L, Int.cast_zero, sub_zero, add_zero, map_smul, one_smul, hL0n n, hα_lin n,
      lie_smul, sv_lie_L_M, smul_smul] at hrel
    have hm := congrArg (fun u ↦ (svBasis ε).repr u (.M (m + n))) hrel
    rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, map_add,
      Finsupp.add_apply, show m + n = (m + n) + 0 by omega,
      repr_lie_svL_M_of_isMSupported (hLL_M m n) (m + n) 0, add_zero, map_smul,
      svBasis_repr_svM, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
    push_cast at hm
    have hmul : (n : ℂ) * ((svBasis ε).repr (ω (svL m) (svL n)) (.M (m + n)) - c * (n : ℂ)) =
        0 := by
      linear_combination -hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hn))
  have hc0 : c = 0 := by
    have hrel := hω.map_lie_right (svL 1) (svL 2) (svL 1)
    rw [sv_lie_L_L, one_smul] at hrel
    push_cast at hrel
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_smul] at hrel
    have hm := congrArg (fun u ↦ (svBasis ε).repr u (.M 4)) hrel
    have hlhs : (svBasis ε).repr (ω (svL 1) (svL 3)) (.M 4) = c * 3 := by
      simpa using hcoord_mn 1 3 (by omega)
    have hrhs1 : (svBasis ε).repr ⁅ω (svL 1) (svL 2), svL 1⁆ (.M 4) = 3 * (c * 2) := by
      rw [show (4 : ℤ) = 3 + 1 by omega, repr_lie_svL_M_of_isMSupported (hLL_M 1 2) 3 1]
      have h12 : (svBasis ε).repr (ω (svL 1) (svL 2)) (.M 3) = c * 2 := by
        simpa using hcoord_mn 1 2 (by omega)
      rw [h12]; push_cast; rfl
    have hrhs2 : (svBasis ε).repr ⁅svL (ε := ε) 2, ω (svL 1) (svL 1)⁆ (.M 4) = -2 * (c * 1) := by
      have hskew : ⁅svL (ε := ε) 2, ω (svL 1) (svL 1)⁆ = -⁅ω (svL 1) (svL 1), svL 2⁆ :=
        (lie_skew _ _).symm
      rw [hskew, map_neg, Finsupp.neg_apply, show (4 : ℤ) = 2 + 2 by omega,
        repr_lie_svL_M_of_isMSupported (hLL_M 1 1) 2 2]
      have h11 : (svBasis ε).repr (ω (svL 1) (svL 1)) (.M 2) = c * 1 := by
        simpa using hcoord_mn 1 1 (by omega)
      rw [h11]; push_cast; ring
    rw [map_add, Finsupp.add_apply, hlhs, hrhs1, hrhs2] at hm
    linear_combination -hm
  intro n
  rw [hL0n n, hα_lin n, hc0, zero_mul, zero_smul]

/-- Complete classification of Lie biderivations of $\mathrm{SV}(\varepsilon)$: a bilinear map
$\varphi$ is a Lie biderivation if and only if $\varphi(x, y) = \lambda [x, y] + \chi_\mu(x, y)$
for some $\lambda \in \mathbb{C}$ and $\mu \in \mathbb{Z} \to_0 \mathbb{C}$. -/
theorem sv_isLieBiderivation_iff {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    IsLieBiderivation φ ↔
      ∃ (lam : ℂ) (μ : ℤ →₀ ℂ),
        ∀ x y : SchrodingerWitt ε, φ x y = lam • ⁅x, y⁆ + svChi μ x y := by
  constructor
  · intro hφ
    obtain ⟨lam, hlamY⟩ := biderivation_exists_lam_on_svY hφ
    let ψ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
      φ - lam • (LieAlgebra.ad ℂ (SchrodingerWitt ε)).toLinearMap
    have hψ : IsLieBiderivation ψ := hφ.sub (isLieBiderivation_smul_ad lam)
    have hψYY : ∀ s t : ShiftedInt ε, ψ (svY s) (svY t) = 0 := fun s t ↦ by
      simp [ψ, hlamY s t]
    obtain ⟨hψXY, hψYX, hψXM, hψMX, hψLL_M⟩ := biderivation_offL_vanish_of_svY_zero hψ hψYY
    let μ : ℤ →₀ ℂ := svMCoords ε (ψ (svL 0) (svL 0))
    let ω : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε := ψ - svChi μ
    have hω : IsLieBiderivation ω := hψ.sub (isLieBiderivation_svChi μ)
    have hωLL_M : ∀ m n : ℤ, isMSupported (ω (svL m) (svL n)) := fun m n ↦ by
      refine isMSupported_sub (hψLL_M m n) ?_
      rw [svChi_svL_svL]
      refine ⟨fun q ↦ ?_, fun s ↦ ?_⟩
      · change (svBasis ε).repr (∑ i ∈ μ.support, μ i • svM (m + n + i)) (.L q) = 0
        rw [map_sum, Finset.sum_apply']
        exact Finset.sum_eq_zero fun _ _ ↦ by simp
      · change (svBasis ε).repr (∑ i ∈ μ.support, μ i • svM (m + n + i)) (.Y s) = 0
        rw [map_sum, Finset.sum_apply']
        exact Finset.sum_eq_zero fun _ _ ↦ by simp
    have hω00 : ω (svL 0) (svL 0) = 0 := by
      change ψ (svL 0) (svL 0) - svChi μ (svL 0) (svL 0) = 0
      rw [svChi_svL_svL, show (0 : ℤ) + 0 = 0 by omega]
      simp only [zero_add]
      exact sub_eq_zero.mpr (sum_svMCoords_eq_of_isMSupported (hψLL_M 0 0)).symm
    have hω0R : ∀ n : ℤ, ω (svL 0) (svL n) = 0 :=
      biderivation_svL0_right_eq_zero hω hωLL_M hω00
    have hω0L : ∀ m : ℤ, ω (svL m) (svL 0) = 0 := fun m ↦
      biderivation_svL0_right_eq_zero (isLieBiderivation_flip hω)
        (fun a b ↦ hωLL_M b a) hω00 m
    have hω_ne : ∀ m n : ℤ, m ≠ n → ω (svL m) (svL n) = 0 := fun m n hmn ↦ by
      apply (svBasis ε).repr.injective
      rw [map_zero]
      ext idx
      rcases idx with k | s | k
      · exact (hωLL_M m n).1 k
      · exact (hωLL_M m n).2 s
      · by_cases hkm : k = m
        · subst hkm
          have hrel := hω.map_lie_right (svL k) (svL 0) (svL n)
          rw [sv_lie_L_L, Int.cast_zero, zero_sub, zero_add, map_smul, one_smul, hω0L k,
            zero_lie, zero_add] at hrel
          have hm := congrArg (fun u ↦ (svBasis ε).repr u (.M k)) hrel
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
            repr_svL0_lie_M_of_isMSupported (hωLL_M k n) k] at hm
          have hmul : ((k : ℂ) - (n : ℂ)) * (svBasis ε).repr (ω (svL k) (svL n)) (.M k) = 0 := by
            linear_combination hm
          have hne_c : (k : ℂ) - (n : ℂ) ≠ 0 := by
            rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
          exact (mul_eq_zero.mp hmul).resolve_left hne_c
        · have hrel := hω.map_lie_left (svL m) (svL 0) (svL n)
          rw [sv_lie_L_L, Int.cast_zero, sub_zero, add_zero, map_smul, one_smul, hω0R n,
            lie_zero, add_zero] at hrel
          have hm := congrArg (fun u ↦ (svBasis ε).repr u (.M k)) hrel
          rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
            show k = k + 0 by omega, repr_lie_svL_M_of_isMSupported (hωLL_M m n) k 0,
            add_zero] at hm
          have hmul : ((k : ℂ) - (m : ℂ)) * (svBasis ε).repr (ω (svL m) (svL n)) (.M k) = 0 := by
            linear_combination -hm
          have hne_c : (k : ℂ) - (m : ℂ) ≠ 0 := by
            rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkm)
          exact (mul_eq_zero.mp hmul).resolve_left hne_c
    have hω_diag : ∀ m : ℤ, ω (svL m) (svL m) = 0 := fun m ↦ by
      let p : ℤ := if m = 1 ∨ m = 2 then m + 1 else m - 1
      let q : ℤ := if m = 1 ∨ m = 2 then -1 else 1
      have hpq : p + q = m := by dsimp [p, q]; split_ifs <;> omega
      have hdiff : p - q ≠ 0 := by dsimp [p, q]; split_ifs <;> omega
      have hmp : m ≠ p := by dsimp [p]; split_ifs <;> omega
      have hmq : m ≠ q := by dsimp [q]; split_ifs <;> omega
      have hrel := hω.map_lie_right (svL m) (svL p) (svL q)
      rw [sv_lie_L_L, hpq, map_smul, one_smul, hω_ne m p hmp, hω_ne m q hmq,
        zero_lie, lie_zero, add_zero] at hrel
      have hne_c : (p : ℂ) - (q : ℂ) ≠ 0 := by
        rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr hdiff
      exact (smul_eq_zero.mp hrel).resolve_left hne_c
    have hω_zero : ω = 0 := by
      refine svBilin_ext (fun m n ↦ ?_)
        (fun m s ↦ by simp [ω, hψXY (svL m) s])
        (fun m n ↦ by simp [ω, hψXM (svL m) n])
        (fun s n ↦ by simp [ω, hψYX s (svL n)])
        (fun s t ↦ by simp [ω, hψXY (svY s) t])
        (fun s n ↦ by simp [ω, hψXM (svY s) n])
        (fun m n ↦ by simp [ω, hψMX m (svL n)])
        (fun m s ↦ by simp [ω, hψXY (svM m) s])
        (fun m n ↦ by simp [ω, hψXM (svM m) n])
      by_cases hmn : m = n
      · subst hmn; simpa using hω_diag m
      · simpa using hω_ne m n hmn
    have hψ_eq : ψ = svChi μ := sub_eq_zero.mp hω_zero
    have hφ_eq : φ = lam • (LieAlgebra.ad ℂ (SchrodingerWitt ε)).toLinearMap + svChi μ := by
      dsimp [ψ] at hψ_eq
      exact eq_add_of_sub_eq' hψ_eq
    refine ⟨lam, μ, fun x y ↦ ?_⟩
    have hxy := DFunLike.congr_fun (DFunLike.congr_fun hφ_eq x) y
    simpa using hxy
  · rintro ⟨lam, μ, hφ⟩
    have hφ_eq : φ = lam • (LieAlgebra.ad ℂ (SchrodingerWitt ε)).toLinearMap + svChi μ := by
      refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      simpa using hφ x y
    rw [hφ_eq]
    exact (isLieBiderivation_smul_ad lam).add (isLieBiderivation_svChi μ)

/-! ### 3. $\delta$-Biderivations, Transposed $\delta$-Poisson Structures, and Benchmarks -/

private lemma sv_linearIndependent_svL_zero_one (ε : ShiftParam) :
    LinearIndependent ℂ ![svL (ε := ε) 0, svL 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hne01 : SVBasisIdx.L (ε := ε) 0 ≠ .L 1 := fun h ↦ by cases h
  have hne10 : SVBasisIdx.L (ε := ε) 1 ≠ .L 0 := fun h ↦ by cases h
  have h0 := congrArg (fun x ↦ (svBasis ε).repr x (.L 0)) hg
  have h1 := congrArg (fun x ↦ (svBasis ε).repr x (.L 1)) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    svBasis_repr_svL, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne10, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, map_zero, Finsupp.zero_apply] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- Every $\delta$-biderivation of $\mathrm{SV}(\varepsilon)$ with $\delta \neq 1$ vanishes. -/
theorem sv_eq_zero_of_isDeltaBiderivation_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1)
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : IsDeltaBiderivation δ φ) : φ = 0 := by
  by_cases hhalf : δ = 1 / 2
  · subst hhalf
    exact hφ.eq_zero_of_deltaDerivationSubmodule_le_span_id
      (sv_deltaDerivationSubmodule_half ε).le
      ⟨svL 0, svL 1, sv_linearIndependent_svL_zero_one ε⟩
  · exact hφ.eq_zero_of_deltaDerivationSubmodule_eq_bot
      (sv_deltaDerivationSubmodule_eq_bot hhalf hδ)

/-- For $\delta \neq 1$, the submodule of $\delta$-biderivations of $\mathrm{SV}(\varepsilon)$ is
trivial. -/
theorem sv_deltaBiderivationSubmodule_eq_bot_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1) :
    deltaBiderivationSubmodule ℂ (SchrodingerWitt ε) δ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  exact sv_eq_zero_of_isDeltaBiderivation_of_ne_one hδ
    (mem_deltaBiderivationSubmodule_iff.mp hφ)

/-- A bilinear map $\varphi$ on $\mathrm{SV}(\varepsilon)$ is a $1$-biderivation if and only if
$\varphi(x, y) = \lambda[x, y] + \chi_\mu(x, y)$ for some $\lambda \in \mathbb{C}$ and
$\mu \in \mathbb{Z} \to_0 \mathbb{C}$. -/
theorem sv_isDeltaBiderivation_one_iff {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    IsDeltaBiderivation (1 : ℂ) φ ↔
      ∃ (lam : ℂ) (μ : ℤ →₀ ℂ),
        ∀ x y : SchrodingerWitt ε, φ x y = lam • ⁅x, y⁆ + svChi μ x y :=
  sv_isLieBiderivation_iff

/-- Every transposed $\delta$-Poisson multiplication on $\mathrm{SV}(\varepsilon)$ with
$\delta \neq 1$ vanishes. -/
theorem sv_eq_zero_of_isTransposedDeltaPoissonMul_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1)
    {mul : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hmul : IsTransposedDeltaPoissonMul δ mul) : mul = 0 :=
  sv_eq_zero_of_isDeltaBiderivation_of_ne_one hδ hmul.isDeltaBiderivation

/-- Every transposed $\delta$-Poisson structure on $\mathrm{SV}(\varepsilon)$ with $\delta \neq 1$
is trivial. -/
theorem sv_isTrivial_of_isTransposedDeltaPoissonMul_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1)
    {mul : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hmul : IsTransposedDeltaPoissonMul δ mul) :
    IsTrivialTransposedDeltaPoissonMul mul :=
  isTrivialTransposedDeltaPoissonMul_iff_eq_zero.mpr
    (sv_eq_zero_of_isTransposedDeltaPoissonMul_of_ne_one hδ hmul)

private lemma svChi_apply_svChi_eq_zero {ε : ShiftParam} (μ : ℤ →₀ ℂ)
    (a b c : SchrodingerWitt ε) :
    svChi μ (svChi μ a b) c = 0 := by
  have hL : ∀ (m n : ℤ) (w : SchrodingerWitt ε),
      svChi (ε := ε) μ (svChi μ (svL m) (svL n)) w = 0 := fun m n w ↦ by
    rw [svChi_svL_svL]
    change svChi μ (∑ i ∈ μ.support, μ i • svM (m + n + i)) w = 0
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, svChi_svM_left, LinearMap.zero_apply, smul_zero]
  let T : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ]
      SchrodingerWitt ε :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ svChi μ (svChi μ x y) z
              map_add' := fun z₁ z₂ ↦ by simp
              map_smul' := fun r z ↦ by simp }
          map_add' := fun y₁ y₂ ↦ by ext z; simp
          map_smul' := fun r y ↦ by ext z; simp }
      map_add' := fun x₁ x₂ ↦ by ext y z; simp
      map_smul' := fun r x ↦ by ext y z; simp }
  have hT : T = 0 := svLinearMap_ext
    (fun m ↦ svBilin_ext
      (fun n p ↦ by simpa [T] using hL m n (svL p))
      (fun n s ↦ by simpa [T] using hL m n (svY s))
      (fun n p ↦ by simpa [T] using hL m n (svM p))
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T])
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]))
    (fun s ↦ svBilin_ext
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T])
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T])
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]))
    (fun m ↦ svBilin_ext
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T])
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T])
      (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]) (fun _ _ ↦ by simp [T]))
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hT a) b) c

/-- A bilinear multiplication on $\mathrm{SV}(\varepsilon)$ is a transposed $1$-Poisson
multiplication if and only if it equals `svChi μ` for some $\mu : \mathbb{Z} \to_0 \mathbb{C}$. -/
theorem sv_isTransposedDeltaPoissonMul_one_iff {ε : ShiftParam}
    {mul : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    IsTransposedDeltaPoissonMul (1 : ℂ) mul ↔ ∃ μ : ℤ →₀ ℂ, mul = svChi μ := by
  constructor
  · intro hmul
    obtain ⟨lam, μ, hrep⟩ := sv_isLieBiderivation_iff.mp hmul.isDeltaBiderivation
    have hcomm := hmul.mul_comm (svL 1) (svL 0)
    rw [hrep (svL 1) (svL 0), hrep (svL 0) (svL 1), svChi_comm μ (svL 1) (svL 0),
      sv_lie_L_L, sv_lie_L_L] at hcomm
    simp only [Int.cast_one, Int.cast_zero, sub_zero, zero_sub, zero_add, add_zero, one_smul,
      neg_one_smul, smul_neg, ← neg_smul] at hcomm
    have h2lam : (2 * lam) • svL (ε := ε) 1 = 0 := by
      have hsub := sub_eq_zero.mpr (add_right_cancel hcomm)
      rw [← sub_smul] at hsub
      simpa [two_mul, sub_neg_eq_add] using hsub
    have hlam0 : lam = 0 := by
      have hc := (smul_eq_zero.mp h2lam).resolve_right (svL_ne_zero 1)
      linear_combination hc / 2
    refine ⟨μ, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    simp [hrep x y, hlam0]
  · rintro ⟨μ, rfl⟩
    refine ⟨svChi_comm μ, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [svChi_apply_svChi_eq_zero, svChi_comm μ x _, svChi_apply_svChi_eq_zero]
    · have hright := (isDeltaBiderivation_iff_isDeltaDerivation.mp (isLieBiderivation_svChi μ)).2 z
      exact (LieAlgebra.isDeltaDerivation_iff.mp hright) x y

/-- Every transposed Poisson multiplication (`δ = 1 / 2`) on $\mathrm{SV}(\varepsilon)$ vanishes.
-/
theorem sv_eq_zero_of_isTransposedPoissonMul {ε : ShiftParam}
    {mul : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  sv_eq_zero_of_isTransposedDeltaPoissonMul_of_ne_one (by norm_num)
    (isTransposedDeltaPoissonMul_inv_two_iff.mpr hmul)

/-- Neither $\mathrm{SV}(0)$ nor $\mathrm{SV}(\tfrac{1}{2})$ admits a nontrivial transposed
Poisson algebra structure. -/
theorem sv_not_isTransposedPoissonAlgebra (ε : ShiftParam)
    (mul : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun h ↦
  h.mul_ne_zero (sv_eq_zero_of_isTransposedPoissonMul h.isTransposedPoissonMul)

/-- Concrete non-vacuity witness for transposed $1$-Poisson structures on
$\mathrm{SV}(\varepsilon)$: `svChi (Finsupp.single 0 1)` is a nontrivial transposed $1$-Poisson
multiplication sending `(svL 0, svL 0)` to `svM 0 ≠ 0`. -/
theorem sv_nontrivial_transposedOnePoisson_witness (ε : ShiftParam) :
    IsTransposedDeltaPoissonMul (1 : ℂ) (svChi (ε := ε) (Finsupp.single 0 1)) ∧
      svChi (ε := ε) (Finsupp.single 0 1) ≠ 0 := by
  refine ⟨sv_isTransposedDeltaPoissonMul_one_iff.mpr ⟨Finsupp.single 0 1, rfl⟩, fun h0 ↦ ?_⟩
  have hev := DFunLike.congr_fun (DFunLike.congr_fun h0 (svL 0)) (svL 0)
  simp only [svChi_svL_svL, Finsupp.sum_single_index, zero_smul, one_smul, add_zero,
    LinearMap.zero_apply] at hev
  exact svM_ne_zero 0 hev

/-- Concrete non-vacuity witness separating quasi-derivations from derivations,
$\tfrac{1}{2}$-derivations, and central maps on $\mathrm{SV}(\varepsilon)$: `svOmega 1` belongs to
$\mathrm{QDer}(\mathrm{SV}(\varepsilon))$ but not to
$\mathrm{Der}(\mathrm{SV}(\varepsilon)) \sqcup \Delta_{1/2}(\mathrm{SV}(\varepsilon)) \sqcup
\mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$. -/
theorem sv_nontrivial_quasiDerivation_witness (ε : ShiftParam) :
    IsQuasiDerivation (svOmega (ε := ε) 1) ∧
      svOmega (ε := ε) 1 ∉
        derivationEndSubmodule ℂ (SchrodingerWitt ε) ⊔
          LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) ⊔
          centralMapSubmodule ℂ (SchrodingerWitt ε) := by
  refine ⟨(isQuasiDerivationWith_svOmega 1).isQuasiDerivation, fun hmem ↦ ?_⟩
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, ζ, hζ, huζ⟩
  rcases Submodule.mem_sup.mp hu with ⟨φ, hφ, ψ, hψ, rfl⟩
  obtain ⟨d, rfl⟩ := LieAlgebra.isDeltaDerivation_one_iff_exists_lieDerivation.mp
    (mem_derivationEndSubmodule_iff.mp hφ)
  obtain ⟨lam, rfl⟩ := sv_isDeltaDerivation_half_iff.mp
    (LieAlgebra.mem_deltaDerivationSubmodule_iff.mp hψ)
  have hcent : IsCentralMap ζ := mem_centralMapSubmodule_iff.mp hζ
  have h0_cent : IsCentralMap (0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
    isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem
  let α₁ : {t : ℤ // t ≠ 0} →₀ ℂ := Finsupp.single ⟨1, one_ne_zero⟩ 1
  have heq : svQuasiDecompMap d lam 0 0 0 ζ = svQuasiDecompMap 0 0 α₁ 0 0 0 := by
    refine LinearMap.ext fun y ↦ ?_
    have hy := LinearMap.congr_fun huζ y
    have hα₁ : (α₁.sum fun t c ↦ c • svOmega (ε := ε) t.1) = svOmega 1 := by
      simp [α₁, Finsupp.sum_single_index]
    rw [svQuasiDecompMap_def, svQuasiDecompMap_def, hα₁]
    simpa using hy
  have huniq := sv_quasiDerivation_decomp_unique hcent h0_cent heq
  have h10 : (0 : ℂ) = 1 := by
    simpa [α₁] using DFunLike.congr_fun huniq.2.2.1 ⟨1, one_ne_zero⟩
  exact zero_ne_one h10

end Papers.arxiv_2610_23382
