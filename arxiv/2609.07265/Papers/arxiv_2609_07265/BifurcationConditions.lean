module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2609_07265.TaylorDefs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fold and Cusp Bifurcation Conditions (B0–B5), Remarks, and Witnesses

Formalization of Section 3.4 (*Basics on fold and cusp bifurcations*) of Murad Banaji,
*"On the computation of fold and cusp bifurcations in mass action networks via dual equations"*
(`arXiv:2609.07265`), inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `SatisfiesB0`–`SatisfiesB5`, `SatisfiesB3By`, `SatisfiesB5By`: basic bifurcation, nondegeneracy,
  and transversality conditions B0–B5.
- `HasNondegenerateFoldAt`, `HasUnfoldedFoldByAt`, `HasUnfoldedFoldAt`,
  `IsPotentialCuspPointAt`, `HasNondegenerateCuspAt`, `HasUnfoldedCuspByAt`,
  `HasUnfoldedCuspAt`: fold and cusp bifurcation predicates.
- `rootMultiplicity_zero_charpoly_eq_one_iff_ker_disjoint_range`,
  `rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative`, `satisfiesB1_conj_equiv`,
  `SatisfiesB1.satisfiesB0`: spectral characterizations of simple degeneracy (B1).
- `satisfiesB3_iff_range_not_le`, `satisfiesB2_iff_of_ne_zero`, `satisfiesB4_iff_of_ne_zero`,
  `satisfiesB5By_iff_of_ne_zero`, `not_satisfiesB5By_iff_of_ne_zero`: choice-independence of $q$
  and preimages $h$, and negation form of Condition B5.
- `not_satisfiesB3_of_isEmpty`, `not_satisfiesB5_of_le_one`, `foldWitness1`, `foldWitness2`:
  parameter-count obstructions and geometric fold witness pair.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.4 (lines 298–338).

## Formalization Notes
None (routine parameter-index notation $i, j \in \{1, \ldots, m\}$ in Condition B5 formalized as
`i j : Fin m`).
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Polynomial Set Topology
open scoped ContDiff

section GeneralSpaces

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}

/-- **Condition B0**: $\ker J^{(f)}(p_0)$ is one-dimensional. -/
def SatisfiesB0 (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) : Prop :=
  Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) = 1
theorem satisfiesB0_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    SatisfiesB0 f p₀ = (Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) = 1) := by rfl
@[simp, grind =] theorem satisfiesB0_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB0 f p₀ ↔ Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) = 1 := Iff.rfl

/-- **Condition B2**: $B^{(f)}(q, q) \in \mathrm{im}\,J^{(f)}(p_0)$ for every nonzero
$q \in \ker J^{(f)}(p_0)$. -/
def SatisfiesB2 (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) : Prop :=
  ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap,
    q ≠ 0 → quadForm f p₀ q q ∈ LinearMap.range (stateJac f p₀).toLinearMap
theorem satisfiesB2_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    SatisfiesB2 f p₀ = (∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap,
      q ≠ 0 → quadForm f p₀ q q ∈ LinearMap.range (stateJac f p₀).toLinearMap) := by rfl
@[simp, grind =] theorem satisfiesB2_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB2 f p₀ ↔ ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap,
      q ≠ 0 → quadForm f p₀ q q ∈ LinearMap.range (stateJac f p₀).toLinearMap := Iff.rfl

/-- **Witnessed Condition B3**: $f_{\beta_i}(p_0) \notin \mathrm{im}\,J^{(f)}(p_0)$. -/
def SatisfiesB3By (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (i : Fin m) : Prop :=
  paramPartial f p₀ i ∉ LinearMap.range (stateJac f p₀).toLinearMap
theorem satisfiesB3By_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (i : Fin m) :
    SatisfiesB3By f p₀ i = (paramPartial f p₀ i ∉ LinearMap.range (stateJac f p₀).toLinearMap) := by
  rfl
@[simp, grind =] theorem satisfiesB3By_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    {i : Fin m} :
    SatisfiesB3By f p₀ i ↔ paramPartial f p₀ i ∉ LinearMap.range (stateJac f p₀).toLinearMap :=
  Iff.rfl

/-- **Condition B3**: there exists $i \in \mathrm{Fin}\,m$ with
$f_{\beta_i}(p_0) \notin \mathrm{im}\,J^{(f)}(p_0)$. -/
def SatisfiesB3 (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) : Prop :=
  ∃ i : Fin m, SatisfiesB3By f p₀ i
theorem satisfiesB3_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    SatisfiesB3 f p₀ = ∃ i : Fin m, SatisfiesB3By f p₀ i := by rfl
@[simp, grind =] theorem satisfiesB3_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB3 f p₀ ↔ ∃ i : Fin m, SatisfiesB3By f p₀ i := Iff.rfl

/-- Equivalence between `SatisfiesB3 f p₀` and $\mathrm{im}\,f_\beta(p_0) \not\subseteq
\mathrm{im}\,J^{(f)}(p_0)$. -/
theorem satisfiesB3_iff_range_not_le {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB3 f p₀ ↔
      ¬ LinearMap.range (paramDeriv f p₀).toLinearMap ≤
        LinearMap.range (stateJac f p₀).toLinearMap := by
  classical
  rw [satisfiesB3_iff, iff_not_comm]; simp only [satisfiesB3By_iff, not_exists, not_not]
  refine ⟨fun h i ↦ h ⟨Pi.single i 1, paramPartial_def f p₀ i ▸ rfl⟩, fun h y hy ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hy
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  change (paramDeriv f p₀) v ∈ LinearMap.range (stateJac f p₀).toLinearMap
  rw [hv, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul, ← paramPartial_def]; exact Submodule.smul_mem _ _ (h i)

/-- **Condition B4**: $C^{(f)}(q, q, q) - 3 B^{(f)}(q, h) \notin \mathrm{im}\,J^{(f)}(p_0)$
for all nonzero $q \in \ker J^{(f)}(p_0)$ and $h \in (J^{(f)}(p_0))^{-1}(B^{(f)}(q, q))$. -/
def SatisfiesB4 (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) : Prop :=
  ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 →
    ∀ h : E₁, stateJac f p₀ h = quadForm f p₀ q q →
      cubicForm f p₀ q q q - 3 • quadForm f p₀ q h ∉ LinearMap.range (stateJac f p₀).toLinearMap
theorem satisfiesB4_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    SatisfiesB4 f p₀ = (∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 → ∀ h : E₁,
      stateJac f p₀ h = quadForm f p₀ q q →
        cubicForm f p₀ q q q - 3 • quadForm f p₀ q h ∉
          LinearMap.range (stateJac f p₀).toLinearMap) := by rfl
@[simp, grind =] theorem satisfiesB4_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB4 f p₀ ↔ ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 → ∀ h : E₁,
      stateJac f p₀ h = quadForm f p₀ q q →
        cubicForm f p₀ q q q - 3 • quadForm f p₀ q h ∉
          LinearMap.range (stateJac f p₀).toLinearMap := Iff.rfl

/-- **Witnessed Condition B5**: parameters $\beta_i, \beta_j$ unfold a cusp at $p_0$. -/
def SatisfiesB5By (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) : Prop :=
  ∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
    dirParamDeriv f p₀ i j K₁ K₂ ∉ LinearMap.range (stateJac f p₀).toLinearMap ∨
    (dirParamDeriv f p₀ i j K₁ K₂ ∈ LinearMap.range (stateJac f p₀).toLinearMap ∧
      ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 → ∀ h : E₁,
        stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ →
          dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∉
            LinearMap.range (stateJac f p₀).toLinearMap)
theorem satisfiesB5By_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) :
    SatisfiesB5By f p₀ i j = (∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
      dirParamDeriv f p₀ i j K₁ K₂ ∉ LinearMap.range (stateJac f p₀).toLinearMap ∨
      (dirParamDeriv f p₀ i j K₁ K₂ ∈ LinearMap.range (stateJac f p₀).toLinearMap ∧
        ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 → ∀ h : E₁,
          stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ →
            dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∉
              LinearMap.range (stateJac f p₀).toLinearMap)) := by rfl
@[simp, grind =] theorem satisfiesB5By_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    {i j : Fin m} :
    SatisfiesB5By f p₀ i j ↔ ∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
      dirParamDeriv f p₀ i j K₁ K₂ ∉ LinearMap.range (stateJac f p₀).toLinearMap ∨
      (dirParamDeriv f p₀ i j K₁ K₂ ∈ LinearMap.range (stateJac f p₀).toLinearMap ∧
        ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 → ∀ h : E₁,
          stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ →
            dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∉
              LinearMap.range (stateJac f p₀).toLinearMap) := Iff.rfl

/-- **Condition B5**: there exists a pair of parameters $\beta_i, \beta_j$ satisfying
`SatisfiesB5By`. -/
def SatisfiesB5 (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) : Prop :=
  ∃ i j : Fin m, SatisfiesB5By f p₀ i j
theorem satisfiesB5_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    SatisfiesB5 f p₀ = ∃ i j : Fin m, SatisfiesB5By f p₀ i j := by rfl
@[simp, grind =] theorem satisfiesB5_iff {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)} :
    SatisfiesB5 f p₀ ↔ ∃ i j : Fin m, SatisfiesB5By f p₀ i j := Iff.rfl

end GeneralSpaces

/-! ### Condition B1 and Characteristic Polynomial Characterizations -/

section ConditionB1

/-- Algebraic multiplicity $1$ of $0$ for an endomorphism $L$ over a field $K$ is equivalent to
$\dim_K \ker L = 1$ together with $\ker L \cap \mathrm{im}\,L = \{0\}$. -/
theorem rootMultiplicity_zero_charpoly_eq_one_iff_ker_disjoint_range {K E : Type*}
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] (L : Module.End K E) :
    Polynomial.rootMultiplicity 0 L.charpoly = 1 ↔
      Module.finrank K (LinearMap.ker L) = 1 ∧ Disjoint (LinearMap.ker L) (LinearMap.range L) := by
  have hmax := LinearMap.finrank_maxGenEigenspace_eq L 0
  constructor
  · intro hrm
    have hfin : Module.finrank K (L.maxGenEigenspace 0) = 1 := hmax.trans hrm
    have h0root : L.charpoly.IsRoot 0 :=
      (Polynomial.rootMultiplicity_pos L.charpoly_monic.ne_zero).mp (hrm ▸ Nat.one_pos)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by
      refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
      rw [← bot_lt_iff_ne_bot]
      exact ((LinearMap.hasEigenvalue_zero_tfae L).out 3 5).mp <| by
        simpa [Polynomial.IsRoot, Polynomial.constantCoeff_apply,
          Polynomial.coeff_zero_eq_eval_zero] using h0root
    have hker_le_max : LinearMap.ker L ≤ L.maxGenEigenspace 0 :=
      (by rw [Module.End.genEigenspace_one]; simp :
        LinearMap.ker L = L.genEigenspace 0 1) ▸ L.genEigenspace_le_maximal 0 1
    have hker_eq_one : Module.finrank K (LinearMap.ker L) = 1 :=
      le_antisymm ((Submodule.finrank_mono hker_le_max).trans_eq hfin) hker_pos
    have hker_eq_max := Submodule.eq_of_le_of_finrank_eq hker_le_max (hker_eq_one.trans hfin.symm)
    refine ⟨hker_eq_one, Submodule.disjoint_def.mpr fun x hx ⟨y, hy⟩ ↦ ?_⟩
    subst hy
    have hy2 : y ∈ L.genEigenspace 0 (2 : ℕ) := by
      rw [Module.End.mem_genEigenspace_nat]; simpa [sq, mul_apply_eq_comp] using hx
    exact (hker_eq_max ▸ L.genEigenspace_le_maximal 0 2 hy2 : y ∈ LinearMap.ker L)
  · rintro ⟨hker, hdisj⟩
    have hpow : ∀ k : ℕ, 1 ≤ k → LinearMap.ker (L ^ k) = LinearMap.ker L := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih => cases k with
        | zero => simp
        | succ k =>
          refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp] at hx
            have hLx_bot : L x ∈ LinearMap.ker L ⊓ LinearMap.range L :=
              ⟨(ih (by omega)) ▸ hx, x, rfl⟩
            rwa [hdisj.eq_bot, Submodule.mem_bot] at hLx_bot
          · rw [LinearMap.mem_ker] at hx ⊢; rw [pow_succ, mul_apply_eq_comp, hx, map_zero]
    have hmax_eq : L.maxGenEigenspace 0 = LinearMap.ker L := by
      ext x; rw [Module.End.mem_maxGenEigenspace]
      simp only [zero_smul, sub_zero, LinearMap.mem_ker]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ⟨1, by simpa using hx⟩⟩
      cases n with
      | zero => have hx0 : x = 0 := (by simpa using hn); subst hx0; simp
      | succ n => have hx' : x ∈ LinearMap.ker (L ^ (n + 1)) := hn; rwa [hpow _ (by omega)] at hx'
    rw [← hmax, hmax_eq, hker]

/-- Derivative characterization of `rootMultiplicity 0 L.charpoly = 1` over a characteristic-zero
field. -/
theorem rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative {K E : Type*}
    [Field K] [CharZero K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (L : Module.End K E) :
    Polynomial.rootMultiplicity 0 L.charpoly = 1 ↔
      L.charpoly.eval 0 = 0 ∧ L.charpoly.derivative.eval 0 ≠ 0 := by
  have hne : L.charpoly ≠ 0 := L.charpoly_monic.ne_zero
  constructor
  · intro hrm
    have h0 : L.charpoly.eval 0 = 0 :=
      (Polynomial.rootMultiplicity_pos hne).mp (hrm ▸ Nat.one_pos)
    have hderiv_rm : L.charpoly.derivative.rootMultiplicity 0 = 0 := by
      rw [Polynomial.derivative_rootMultiplicity_of_root h0, hrm]
    have hderiv_ne : L.charpoly.derivative ≠ 0 := fun hd0 ↦ by
      have hc0 : L.charpoly.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
      exact hne (by simpa [hc0] using Polynomial.eq_C_of_derivative_eq_zero hd0)
    exact ⟨h0, fun hroot ↦ (Polynomial.rootMultiplicity_pos hderiv_ne).mpr hroot |>.ne' hderiv_rm⟩
  · rintro ⟨h0, hd0⟩
    have hpos : 0 < L.charpoly.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hne).mpr h0
    by_contra hne1
    have hlt : 1 < L.charpoly.rootMultiplicity 0 := by omega
    have hroot := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    exact hd0 (by simpa using hroot)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- **Condition B1**: $p_0$ is a simply degenerate point of $f$, i.e., $0$ is an algebraically
simple eigenvalue of $J^{(f)}(p_0)$ and $J^{(f)}(p_0)$ has no nonzero purely imaginary
eigenvalues. -/
def SatisfiesB1 (f : E × (Fin m → ℝ) → E) (p₀ : E × (Fin m → ℝ)) : Prop :=
  Polynomial.rootMultiplicity 0 (stateJac f p₀).toLinearMap.charpoly = 1 ∧
    ∀ w : ℝ, w ≠ 0 →
      Polynomial.aeval (Complex.I * (w : ℂ)) (stateJac f p₀).toLinearMap.charpoly ≠ 0
theorem satisfiesB1_def (f : E × (Fin m → ℝ) → E) (p₀ : E × (Fin m → ℝ)) :
    SatisfiesB1 f p₀ = (Polynomial.rootMultiplicity 0 (stateJac f p₀).toLinearMap.charpoly = 1 ∧
      ∀ w : ℝ, w ≠ 0 →
        Polynomial.aeval (Complex.I * (w : ℂ)) (stateJac f p₀).toLinearMap.charpoly ≠ 0) := by rfl
@[simp, grind =] theorem satisfiesB1_iff {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} :
    SatisfiesB1 f p₀ ↔ Polynomial.rootMultiplicity 0 (stateJac f p₀).toLinearMap.charpoly = 1 ∧
      ∀ w : ℝ, w ≠ 0 →
        Polynomial.aeval (Complex.I * (w : ℂ)) (stateJac f p₀).toLinearMap.charpoly ≠ 0 := Iff.rfl

/-- Condition B1 implies Condition B0. -/
theorem SatisfiesB1.satisfiesB0 {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    (hB1 : SatisfiesB1 f p₀) : SatisfiesB0 f p₀ :=
  ((rootMultiplicity_zero_charpoly_eq_one_iff_ker_disjoint_range
    (stateJac f p₀).toLinearMap).mp (satisfiesB1_iff.mp hB1).1).1

/-- Under Condition B1, $\ker J^{(f)}(p_0)$ and $\mathrm{im}\,J^{(f)}(p_0)$ are disjoint. -/
theorem SatisfiesB1.disjoint_ker_range {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    (hB1 : SatisfiesB1 f p₀) :
    Disjoint (LinearMap.ker (stateJac f p₀).toLinearMap)
      (LinearMap.range (stateJac f p₀).toLinearMap) :=
  ((rootMultiplicity_zero_charpoly_eq_one_iff_ker_disjoint_range
    (stateJac f p₀).toLinearMap).mp (satisfiesB1_iff.mp hB1).1).2

/-- Under Condition B0 on $E$, $\mathrm{im}\,J^{(f)}(p_0)$ has codimension $1$. -/
theorem SatisfiesB0.finrank_quotient_range {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    (hB0 : SatisfiesB0 f p₀) :
    Module.finrank ℝ (E ⧸ LinearMap.range (stateJac f p₀).toLinearMap) = 1 := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (stateJac f p₀).toLinearMap)
  have h2 := LinearMap.finrank_range_add_finrank_ker (stateJac f p₀).toLinearMap
  rw [satisfiesB0_iff.mp hB0] at h2; omega

/-- Under Condition B1 on $E$, $\mathrm{im}\,J^{(f)}(p_0)$ has codimension $1$. -/
theorem SatisfiesB1.finrank_quotient_range {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    (hB1 : SatisfiesB1 f p₀) :
    Module.finrank ℝ (E ⧸ LinearMap.range (stateJac f p₀).toLinearMap) = 1 :=
  hB1.satisfiesB0.finrank_quotient_range

/-- Algebraic characterization of `SatisfiesB1` via kernel dimension and kernel-range
disjointness. -/
theorem satisfiesB1_iff_ker_disjoint_range {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} :
    SatisfiesB1 f p₀ ↔
      Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) = 1 ∧
        Disjoint (LinearMap.ker (stateJac f p₀).toLinearMap)
          (LinearMap.range (stateJac f p₀).toLinearMap) ∧
        ∀ w : ℝ, w ≠ 0 →
          Polynomial.aeval (Complex.I * (w : ℂ)) (stateJac f p₀).toLinearMap.charpoly ≠ 0 := by
  rw [satisfiesB1_iff, rootMultiplicity_zero_charpoly_eq_one_iff_ker_disjoint_range, and_assoc]

/-- Conjugation invariance of `SatisfiesB1` under $e : E \simeq_L E'$. -/
theorem satisfiesB1_conj_equiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    {f' : E' × (Fin m → ℝ) → E'} {p₀' : E' × (Fin m → ℝ)} (e : E ≃L[ℝ] E')
    (hconj : (stateJac f' p₀').toLinearMap = e.toLinearEquiv.conj (stateJac f p₀).toLinearMap) :
    SatisfiesB1 f' p₀' ↔ SatisfiesB1 f p₀ := by
  have hcp : (stateJac f' p₀').toLinearMap.charpoly = (stateJac f p₀).toLinearMap.charpoly :=
    hconj ▸ LinearEquiv.charpoly_conj e.toLinearEquiv (stateJac f p₀).toLinearMap
  simp only [satisfiesB1_iff, hcp]

end ConditionB1

/-! ### Fold and Cusp Bifurcation Predicates -/

section CompositePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  (f : E × (Fin m → ℝ) → E) (p₀ : E × (Fin m → ℝ))

/-- $f$ has a **nondegenerate fold bifurcation** at $p_0$. -/
def HasNondegenerateFoldAt : Prop := f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ ¬ SatisfiesB2 f p₀
theorem hasNondegenerateFoldAt_def :
    HasNondegenerateFoldAt f p₀ = (f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ ¬ SatisfiesB2 f p₀) := by rfl
@[simp, grind =] theorem hasNondegenerateFoldAt_iff {f : E × (Fin m → ℝ) → E}
    {p₀ : E × (Fin m → ℝ)} :
    HasNondegenerateFoldAt f p₀ ↔ f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ ¬ SatisfiesB2 f p₀ := Iff.rfl

/-- $f$ has a **nondegenerate fold bifurcation unfolded by $\beta_i$** at $p_0$. -/
def HasUnfoldedFoldByAt (i : Fin m) : Prop :=
  HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3By f p₀ i
theorem hasUnfoldedFoldByAt_def (i : Fin m) :
    HasUnfoldedFoldByAt f p₀ i = (HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3By f p₀ i) := by rfl
@[simp, grind =] theorem hasUnfoldedFoldByAt_iff {f : E × (Fin m → ℝ) → E}
    {p₀ : E × (Fin m → ℝ)} {i : Fin m} :
    HasUnfoldedFoldByAt f p₀ i ↔ HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3By f p₀ i := Iff.rfl

/-- $f$ has a **nondegenerate fold bifurcation unfolded by $\beta$** at $p_0$. -/
def HasUnfoldedFoldAt : Prop := HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3 f p₀
theorem hasUnfoldedFoldAt_def :
    HasUnfoldedFoldAt f p₀ = (HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3 f p₀) := by rfl
@[simp, grind =] theorem hasUnfoldedFoldAt_iff {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} :
    HasUnfoldedFoldAt f p₀ ↔ HasNondegenerateFoldAt f p₀ ∧ SatisfiesB3 f p₀ := Iff.rfl

/-- $p_0$ is a **potential cusp point** of $f$. -/
def IsPotentialCuspPointAt : Prop := f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ SatisfiesB2 f p₀
theorem isPotentialCuspPointAt_def :
    IsPotentialCuspPointAt f p₀ = (f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ SatisfiesB2 f p₀) := by rfl
@[simp, grind =] theorem isPotentialCuspPointAt_iff {f : E × (Fin m → ℝ) → E}
    {p₀ : E × (Fin m → ℝ)} :
    IsPotentialCuspPointAt f p₀ ↔ f p₀ = 0 ∧ SatisfiesB1 f p₀ ∧ SatisfiesB2 f p₀ := Iff.rfl

/-- $f$ has a **nondegenerate cusp bifurcation** at $p_0$. -/
def HasNondegenerateCuspAt : Prop := IsPotentialCuspPointAt f p₀ ∧ SatisfiesB4 f p₀
theorem hasNondegenerateCuspAt_def :
    HasNondegenerateCuspAt f p₀ = (IsPotentialCuspPointAt f p₀ ∧ SatisfiesB4 f p₀) := by rfl
@[simp, grind =] theorem hasNondegenerateCuspAt_iff {f : E × (Fin m → ℝ) → E}
    {p₀ : E × (Fin m → ℝ)} :
    HasNondegenerateCuspAt f p₀ ↔ IsPotentialCuspPointAt f p₀ ∧ SatisfiesB4 f p₀ := Iff.rfl

/-- $f$ has a **nondegenerate cusp bifurcation unfolded by $(\beta_i, \beta_j)$** at $p_0$. -/
def HasUnfoldedCuspByAt (i j : Fin m) : Prop :=
  HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5By f p₀ i j
theorem hasUnfoldedCuspByAt_def (i j : Fin m) :
    HasUnfoldedCuspByAt f p₀ i j = (HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5By f p₀ i j) := by rfl
@[simp, grind =] theorem hasUnfoldedCuspByAt_iff {f : E × (Fin m → ℝ) → E}
    {p₀ : E × (Fin m → ℝ)} {i j : Fin m} :
    HasUnfoldedCuspByAt f p₀ i j ↔ HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5By f p₀ i j := Iff.rfl

/-- $f$ has a **nondegenerate cusp bifurcation unfolded by $\beta$** at $p_0$. -/
def HasUnfoldedCuspAt : Prop := HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5 f p₀
theorem hasUnfoldedCuspAt_def :
    HasUnfoldedCuspAt f p₀ = (HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5 f p₀) := by rfl
@[simp, grind =] theorem hasUnfoldedCuspAt_iff {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} :
    HasUnfoldedCuspAt f p₀ ↔ HasNondegenerateCuspAt f p₀ ∧ SatisfiesB5 f p₀ := Iff.rfl

end CompositePredicates

/-! ### Choice-Independence, Negation Characterization, Obstructions, and Witnesses -/

section RemarksAndObstructions

section GeneralRemarks

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
  {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}

/-- Under Condition B0, any nonzero $q \in \ker J^{(f)}(p_0)$ spans $\ker J^{(f)}(p_0)$. -/
theorem SatisfiesB0.ker_eq_span_singleton (hB0 : SatisfiesB0 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0) :
    LinearMap.ker (stateJac f p₀).toLinearMap = Submodule.span ℝ {q} := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨q, hq_ker⟩ (by simpa using hq_ne)).mp
      (satisfiesB0_iff.mp hB0) ⟨x, hx⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact Submodule.smul_mem _ _ hq_ker

/-- Under Condition B0, any element of $\ker J^{(f)}(p_0)$ is a scalar multiple of a fixed nonzero
$q \in \ker J^{(f)}(p_0)$. -/
theorem SatisfiesB0.exists_smul_eq_of_mem_ker (hB0 : SatisfiesB0 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    {q' : E₁} (hq' : q' ∈ LinearMap.ker (stateJac f p₀).toLinearMap) : ∃ c : ℝ, c • q = q' := by
  rwa [hB0.ker_eq_span_singleton hq_ker hq_ne, Submodule.mem_span_singleton] at hq'

/-- Under Condition B0, there exists a nonzero element $q \in \ker J^{(f)}(p_0)$. -/
theorem SatisfiesB0.exists_ne_zero_mem_ker (hB0 : SatisfiesB0 f p₀) :
    ∃ q : E₁, q ∈ LinearMap.ker (stateJac f p₀).toLinearMap ∧ q ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) := by
    rw [satisfiesB0_iff.mp hB0]; exact Nat.one_pos
  have hfin : Module.Finite ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) :=
    Module.finite_of_finrank_pos hpos
  obtain ⟨⟨q, hq_ker⟩, hq_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨q, hq_ker, by simpa using hq_ne⟩

/-- Under Condition B0, `SatisfiesB2` is independent of the choice of nonzero $q \in \ker J$. -/
theorem satisfiesB2_iff_of_ne_zero (hB0 : SatisfiesB0 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0) :
    SatisfiesB2 f p₀ ↔ quadForm f p₀ q q ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
  refine ⟨fun hB2 ↦ satisfiesB2_iff.mp hB2 q hq_ker hq_ne,
    fun hmem ↦ satisfiesB2_iff.mpr fun q' hq'_ker _ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hB0.exists_smul_eq_of_mem_ker hq_ker hq_ne hq'_ker
  rw [quadForm_smul_left, quadForm_smul_right]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)

/-- Under Conditions B0 and B2, changing preimage $h \in J^{-1}(v)$ shifts $B^{(f)}(q, h)$ by
an element of $\mathrm{im}\,J^{(f)}(p_0)$. -/
theorem quadForm_preimage_sub_mem_range (hB0 : SatisfiesB0 f p₀) (hB2 : SatisfiesB2 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    {h h' : E₁} (hh : stateJac f p₀ h' = stateJac f p₀ h) :
    quadForm f p₀ q h - quadForm f p₀ q h' ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
  have hdiff : h - h' ∈ LinearMap.ker (stateJac f p₀).toLinearMap := by
    rw [LinearMap.mem_ker]; change stateJac f p₀ (h - h') = 0; rw [map_sub, hh, sub_self]
  obtain ⟨t, ht⟩ := hB0.exists_smul_eq_of_mem_ker hq_ker hq_ne hdiff
  rw [← quadForm_sub_right, ← ht, quadForm_smul_right]
  exact Submodule.smul_mem _ _ (satisfiesB2_iff.mp hB2 q hq_ker hq_ne)

/-- Under Conditions B0 and B2, membership of $w - a \cdot B^{(f)}(q, h)$ in
$\mathrm{im}\,J^{(f)}(p_0)$ is independent of the choice of preimage $h \in J^{-1}(v)$. -/
theorem sub_smul_quadForm_mem_range_iff (hB0 : SatisfiesB0 f p₀) (hB2 : SatisfiesB2 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    {h h' : E₁} (hh : stateJac f p₀ h' = stateJac f p₀ h) (a : ℝ) (w : E₂) :
    w - a • quadForm f p₀ q h ∈ LinearMap.range (stateJac f p₀).toLinearMap ↔
      w - a • quadForm f p₀ q h' ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
  have hstep : (w - a • quadForm f p₀ q h') - (w - a • quadForm f p₀ q h) =
      a • (quadForm f p₀ q h - quadForm f p₀ q h') := by rw [smul_sub]; abel
  have hmem := Submodule.smul_mem (LinearMap.range (stateJac f p₀).toLinearMap) a
    (quadForm_preimage_sub_mem_range hB0 hB2 hq_ker hq_ne hh)
  rw [← hstep] at hmem
  refine ⟨fun hw ↦ ?_, fun hw' ↦ ?_⟩
  · simpa using (LinearMap.range (stateJac f p₀).toLinearMap).add_mem hw hmem
  · simpa using (LinearMap.range (stateJac f p₀).toLinearMap).add_mem hw'
      ((LinearMap.range (stateJac f p₀).toLinearMap).neg_mem hmem)

/-- Under Conditions B0 and B2, `SatisfiesB4` is independent of the choice of nonzero
$q \in \ker J^{(f)}(p_0)$ and preimage $h \in (J^{(f)}(p_0))^{-1}(B^{(f)}(q, q))$. -/
theorem satisfiesB4_iff_of_ne_zero (hB0 : SatisfiesB0 f p₀) (hB2 : SatisfiesB2 f p₀)
    {q h : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    (hh : stateJac f p₀ h = quadForm f p₀ q q) :
    SatisfiesB4 f p₀ ↔
      cubicForm f p₀ q q q - 3 • quadForm f p₀ q h ∉
        LinearMap.range (stateJac f p₀).toLinearMap := by
  refine ⟨fun hB4 ↦ satisfiesB4_iff.mp hB4 q hq_ker hq_ne h hh,
    fun hnot ↦ satisfiesB4_iff.mpr fun q' hq'_ker hq'_ne h' hh' ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hB0.exists_smul_eq_of_mem_ker hq_ker hq_ne hq'_ker
  have hc : c ≠ 0 := by rintro rfl; exact hq'_ne (zero_smul ℝ q)
  have hh_scale : stateJac f p₀ (c ^ 2 • h) = stateJac f p₀ h' := by
    rw [map_smul, hh, hh', quadForm_smul_left, quadForm_smul_right, smul_smul, sq]
  have hthree : ∀ z : E₂, (3 : ℕ) • z = (3 : ℝ) • z := fun z ↦ by
    rw [← Nat.cast_smul_eq_nsmul ℝ 3 z]; rfl
  rw [hthree, ← sub_smul_quadForm_mem_range_iff hB0 hB2 hq'_ker hq'_ne hh_scale.symm (3 : ℝ)
    (cubicForm f p₀ (c • q) (c • q) (c • q))]
  have hscale :
      cubicForm f p₀ (c • q) (c • q) (c • q) - (3 : ℝ) • quadForm f p₀ (c • q) (c ^ 2 • h) =
        c ^ 3 • (cubicForm f p₀ q q q - 3 • quadForm f p₀ q h) := by
    rw [cubicForm_smul_left, cubicForm_smul_mid, cubicForm_smul_right,
      quadForm_smul_left, quadForm_smul_right, hthree, smul_sub]
    simp only [smul_smul]; congr 1 <;> congr 1 <;> ring
  rw [hscale, Submodule.smul_mem_iff _ (pow_ne_zero 3 hc)]; exact hnot

private lemma dirParamStateJac_sub_quadForm_smul (i j : Fin m) (K₁ K₂ c : ℝ) (q h : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ (c • q) - quadForm f p₀ (c • q) h =
      c • (dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h) := by
  rw [dirParamStateJac_smul_right, quadForm_smul_left, smul_sub]

/-- Under Conditions B0 and B2, `SatisfiesB5By` characterization at a fixed nonzero
$q \in \ker J^{(f)}(p_0)$ with existential choice of preimage $h \in J^{-1}(\mathcal{D}f)$. -/
theorem satisfiesB5By_iff_of_ne_zero (hB0 : SatisfiesB0 f p₀) (hB2 : SatisfiesB2 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    (i j : Fin m) :
    SatisfiesB5By f p₀ i j ↔
      ∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
        dirParamDeriv f p₀ i j K₁ K₂ ∉ LinearMap.range (stateJac f p₀).toLinearMap ∨
        ∃ h : E₁, stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ ∧
          dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∉
            LinearMap.range (stateJac f p₀).toLinearMap := by
  refine ⟨fun hB5 K₁ K₂ hK ↦ (satisfiesB5By_iff.mp hB5 K₁ K₂ hK).elim Or.inl
    fun ⟨⟨h, hh⟩, hf⟩ ↦ Or.inr ⟨h, hh, hf q hq_ker hq_ne h hh⟩,
    fun h ↦ satisfiesB5By_iff.mpr fun K₁ K₂ hK ↦ (h K₁ K₂ hK).elim Or.inl fun ⟨h₀, hh₀, h₀not⟩ ↦
      Or.inr ⟨⟨h₀, hh₀⟩, fun q' hq'_ker hq'_ne h' hh' ↦ ?_⟩⟩
  obtain ⟨c, rfl⟩ := hB0.exists_smul_eq_of_mem_ker hq_ker hq_ne hq'_ker
  have hc : c ≠ 0 := by rintro rfl; exact hq'_ne (zero_smul ℝ q)
  have hsub := sub_smul_quadForm_mem_range_iff hB0 hB2 hq_ker hq_ne (hh₀.trans hh'.symm)
    (1 : ℝ) (dirParamStateJac f p₀ i j K₁ K₂ q)
  simp only [one_smul] at hsub
  rw [dirParamStateJac_sub_quadForm_smul, Submodule.smul_mem_iff _ hc, hsub]; exact h₀not

/-- Negation characterization of `SatisfiesB5By` (Remark on transversality conditions). -/
theorem not_satisfiesB5By_iff (i j : Fin m) :
    ¬ SatisfiesB5By f p₀ i j ↔
      ∃ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) ∧
        ∃ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, q ≠ 0 ∧
          ∃ h : E₁, stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ ∧
            dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∈
              LinearMap.range (stateJac f p₀).toLinearMap := by
  rw [satisfiesB5By_iff]; push Not
  refine ⟨fun ⟨K₁, K₂, hK, hm, hi⟩ ↦ let ⟨q, hqk, hqn, h, hh, hr⟩ := hi hm
      ⟨K₁, K₂, hK, q, hqk, hqn, h, hh, hr⟩,
    fun ⟨K₁, K₂, hK, q, hqk, hqn, h, hh, hr⟩ ↦
      ⟨K₁, K₂, hK, ⟨h, hh⟩, fun _ ↦ ⟨q, hqk, hqn, h, hh, hr⟩⟩⟩

/-- Under Condition B0, negation characterization of `SatisfiesB5By` at a fixed nonzero
kernel generator $q \in \ker J^{(f)}(p_0)$. -/
theorem not_satisfiesB5By_iff_of_ne_zero (hB0 : SatisfiesB0 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    (i j : Fin m) :
    ¬ SatisfiesB5By f p₀ i j ↔
      ∃ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) ∧
        ∃ h : E₁, stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ ∧
          dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h ∈
            LinearMap.range (stateJac f p₀).toLinearMap := by
  rw [not_satisfiesB5By_iff]
  refine ⟨fun ⟨K₁, K₂, hK, q', hq'_ker, hq'_ne, h, hh, hres⟩ ↦ ?_,
    fun ⟨K₁, K₂, hK, h, hh, hres⟩ ↦ ⟨K₁, K₂, hK, q, hq_ker, hq_ne, h, hh, hres⟩⟩
  obtain ⟨c, rfl⟩ := hB0.exists_smul_eq_of_mem_ker hq_ker hq_ne hq'_ker
  have hc : c ≠ 0 := by rintro rfl; exact hq'_ne (zero_smul ℝ q)
  rw [dirParamStateJac_sub_quadForm_smul, Submodule.smul_mem_iff _ hc] at hres
  exact ⟨K₁, K₂, hK, h, hh, hres⟩

/-- When the parameter space has dimension $0$, `SatisfiesB3` fails. -/
theorem not_satisfiesB3_of_isEmpty [IsEmpty (Fin m)] : ¬ SatisfiesB3 f p₀ := by
  rintro ⟨i, -⟩; exact IsEmpty.false i

/-- When $m \le 1$ and Condition B0 holds, `SatisfiesB5` fails. -/
theorem not_satisfiesB5_of_le_one (hm : m ≤ 1) (hB0 : SatisfiesB0 f p₀) : ¬ SatisfiesB5 f p₀ := by
  rintro ⟨i, j, hB5⟩
  have hij : i = j := Fin.ext (by omega); subst hij
  obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  rcases satisfiesB5By_iff.mp hB5 1 (-1) (by simp) with hnot | ⟨-, hfor⟩
  · exact hnot (by simp [dirParamDeriv_self])
  · exact hfor q hq_ker hq_ne 0 (by simp [dirParamDeriv_self]) (by simp [dirParamStateJac_self])

end GeneralRemarks

section EndomorphismObstructions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- When the parameter space has dimension $0$, no unfolded fold bifurcation can occur. -/
theorem not_hasUnfoldedFoldAt_of_isEmpty {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    [IsEmpty (Fin m)] : ¬ HasUnfoldedFoldAt f p₀ :=
  fun h ↦ not_satisfiesB3_of_isEmpty (hasUnfoldedFoldAt_iff.mp h).2

/-- When $m \le 1$, no unfolded cusp bifurcation can occur. -/
theorem not_hasUnfoldedCuspAt_of_le_one {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)}
    (hm : m ≤ 1) : ¬ HasUnfoldedCuspAt f p₀ := fun h ↦ by
  rcases hasUnfoldedCuspAt_iff.mp h with ⟨hc, hB5⟩
  exact not_satisfiesB5_of_le_one hm
    (isPotentialCuspPointAt_iff.mp (hasNondegenerateCuspAt_iff.mp hc).1).2.1.satisfiesB0 hB5

end EndomorphismObstructions

/-! ### Geometric Remark Witness Pair -/

section GeometricWitness

/-- First witness $(y, \beta) \mapsto \beta_0 - y_0^2$ from the geometric remark: has a
nondegenerate fold bifurcation unfolded by $\beta$ at $(0, 0)$. -/
def foldWitness1 (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ := fun _ ↦ p.2 0 - p.1 0 ^ 2
theorem foldWitness1_def (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    foldWitness1 p = fun _ ↦ p.2 0 - p.1 0 ^ 2 := by rfl
@[simp, grind =] theorem foldWitness1_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    foldWitness1 p i = p.2 0 - p.1 0 ^ 2 := by rfl

/-- Second witness $(y, \beta) \mapsto (\beta_0 - y_0^2)^2$ from the geometric remark: shares
the exact same zero set as `foldWitness1`, yet fails nondegeneracy and transversality at $(0, 0)$.
-/
def foldWitness2 (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ := fun _ ↦ (p.2 0 - p.1 0 ^ 2) ^ 2
theorem foldWitness2_def (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    foldWitness2 p = fun _ ↦ (p.2 0 - p.1 0 ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem foldWitness2_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    foldWitness2 p i = (p.2 0 - p.1 0 ^ 2) ^ 2 := by rfl

/-- `foldWitness1` and `foldWitness2` share the exact same zero set. -/
theorem foldWitness1_eq_zero_iff_foldWitness2_eq_zero (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    foldWitness1 p = 0 ↔ foldWitness2 p = 0 := by
  simp [funext_iff]

private lemma zero_clm_eq_pi :
    (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) = ContinuousLinearMap.pi (fun _ ↦ 0) := by ext; simp

private lemma stateJac_foldWitness1_zero : stateJac foldWitness1 (0, 0) = 0 := by
  rw [stateJac_def, zero_clm_eq_pi]
  refine (hasFDerivAt_pi.mpr fun _ ↦ ?_).fderiv
  have hy0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) (ContinuousLinearMap.proj 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  simpa [foldWitness1_def] using (hy0.pow 2).fun_neg

/-- At $(0, 0)$, `foldWitness1` satisfies `HasUnfoldedFoldAt`. -/
theorem hasUnfoldedFoldAt_foldWitness1_zero : HasUnfoldedFoldAt foldWitness1 (0, 0) := by
  have h0 : foldWitness1 (0, 0) = 0 := by ext i; simp
  have hJ := stateJac_foldWitness1_zero
  have hB1 : SatisfiesB1 foldWitness1 (0, 0) := by
    rw [satisfiesB1_iff, hJ, ContinuousLinearMap.toLinearMap_zero, LinearMap.charpoly_zero,
      show Module.finrank ℝ (Fin 1 → ℝ) = 1 from by simp, pow_one,
      Polynomial.rootMultiplicity_eq_natTrailingDegree']
    exact ⟨by simp, fun w hw ↦ by simp [Complex.I_ne_zero, hw]⟩
  have hnotB2 : ¬ SatisfiesB2 foldWitness1 (0, 0) := by
    intro hB2; let q : Fin 1 → ℝ := fun _ ↦ 1
    have hmem := satisfiesB2_iff.mp hB2 q (by simp [hJ])
      (fun hq0 ↦ by simpa [q] using congrFun hq0 0)
    have hcd : ContDiffAt ℝ 2 (fun y : Fin 1 → ℝ ↦ foldWitness1 (y, 0)) 0 := by
      rw [contDiffAt_pi]; intro _
      exact (contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 2)).contDiffAt
    have hslice : (fun t : ℝ ↦ foldWitness1 ((0 : Fin 1 → ℝ) + t • q, 0)) =
        fun t : ℝ ↦ (fun _ : Fin 1 ↦ -t ^ 2) := by ext t _; simp [q]
    have hd1 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ -t ^ 2 : Fin 1 → ℝ)) =
        fun t _ ↦ -2 * t := funext fun t ↦
      (hasDerivAt_pi.mpr fun _ ↦ by
        simpa [two_mul, Pi.neg_def] using HasDerivAt.neg (hasDerivAt_pow 2 t)).deriv
    have hd2 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ -2 * t : Fin 1 → ℝ)) 0 = fun _ ↦ -2 :=
      (hasDerivAt_pi.mpr fun _ ↦ by
        simpa using HasDerivAt.const_mul (-2 : ℝ) (hasDerivAt_id (0 : ℝ))).deriv
    have hB : quadForm foldWitness1 (0, 0) q q = fun _ ↦ (-2 : ℝ) := by
      rw [quadForm_diag_eq_iteratedDeriv_two hcd q, hslice, iteratedDeriv_succ, iteratedDeriv_one,
        hd1, hd2]
    obtain ⟨y, hy⟩ := hB ▸ hmem
    have hcontr : (0 : ℝ) = -2 := congrFun (by simpa [hJ] using hy : (0 : Fin 1 → ℝ) = _) 0
    norm_num at hcontr
  have hB3 : SatisfiesB3 foldWitness1 (0, 0) := by
    refine satisfiesB3_iff.mpr ⟨0, ?_⟩; rw [satisfiesB3By_iff, paramPartial_def, paramDeriv_def]
    let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfun : (fun β : Fin 1 → ℝ ↦ foldWitness1 (0, β)) = L := by ext β i; simp [L]
    rw [hfun, L.fderiv]; intro ⟨y, hy⟩
    have h1 : (0 : ℝ) = 1 := by
      simpa [L] using congrFun (by simpa [hJ] using hy : (0 : Fin 1 → ℝ) = L (Pi.single 0 1)) 0
    norm_num at h1
  exact hasUnfoldedFoldAt_iff.mpr ⟨hasNondegenerateFoldAt_iff.mpr ⟨h0, hB1, hnotB2⟩, hB3⟩

/-- At $(0, 0)$, `foldWitness2` fails `HasNondegenerateFoldAt`. -/
theorem not_hasNondegenerateFoldAt_foldWitness2_zero :
    ¬ HasNondegenerateFoldAt foldWitness2 (0, 0) := by
  intro hfold; apply (hasNondegenerateFoldAt_iff.mp hfold).2.2
  rw [satisfiesB2_iff]; intro q _ _
  have hcd : ContDiffAt ℝ 2 (fun y : Fin 1 → ℝ ↦ foldWitness2 (y, 0)) 0 := by
    rw [contDiffAt_pi]; intro _
    exact ((contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 2)).pow 2).contDiffAt
  have hslice : (fun t : ℝ ↦ foldWitness2 ((0 : Fin 1 → ℝ) + t • q, 0)) =
      fun t : ℝ ↦ (fun _ : Fin 1 ↦ q 0 ^ 4 * t ^ 4) := by
    ext t _; simp only [foldWitness2_apply, zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      zero_sub, neg_sq, mul_pow]; ring
  have hd1 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ q 0 ^ 4 * t ^ 4 : Fin 1 → ℝ)) =
      fun t _ ↦ 4 * q 0 ^ 4 * t ^ 3 := funext fun t ↦ (hasDerivAt_pi.mpr fun _ ↦ by
    have h4 := HasDerivAt.const_mul (q 0 ^ 4) (hasDerivAt_pow 4 t); convert h4 using 1; ring).deriv
  have hd2 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ 4 * q 0 ^ 4 * t ^ 3 : Fin 1 → ℝ)) 0 = 0 :=
    (hasDerivAt_pi.mpr fun _ ↦ by
      simpa using HasDerivAt.const_mul (4 * q 0 ^ 4) (hasDerivAt_pow 3 (0 : ℝ))).deriv
  have hB : quadForm foldWitness2 (0, 0) q q = 0 := by
    rw [quadForm_diag_eq_iteratedDeriv_two hcd q, hslice, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2]
  rw [hB]; exact Submodule.zero_mem _

/-- At $(0, 0)$, `foldWitness2` fails `SatisfiesB3`. -/
theorem not_satisfiesB3_foldWitness2_zero : ¬ SatisfiesB3 foldWitness2 (0, 0) := by
  rw [satisfiesB3_iff]; rintro ⟨i, hi⟩
  apply satisfiesB3By_iff.mp hi; rw [paramPartial_def, paramDeriv_def]
  have hdiff : HasFDerivAt (fun β : Fin 1 → ℝ ↦ foldWitness2 (0, β))
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
    rw [zero_clm_eq_pi]; refine hasFDerivAt_pi.mpr fun _ ↦ ?_
    have hβ0 : HasFDerivAt (fun β : Fin 1 → ℝ ↦ β 0) (ContinuousLinearMap.proj 0) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    simpa [foldWitness2_def] using (hβ0.fun_sub (hasFDerivAt_const (0 : ℝ) (0 : Fin 1 → ℝ))).pow 2
  rw [hdiff.fderiv, zero_apply]; exact Submodule.zero_mem _

end GeometricWitness

end RemarksAndObstructions

end Papers.arxiv_2609_07265
