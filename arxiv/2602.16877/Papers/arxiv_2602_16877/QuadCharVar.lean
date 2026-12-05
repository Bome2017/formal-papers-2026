module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2602_16877.MiddleConv
public import Papers.arxiv_2602_16877.QuadCasesB
public import Papers.arxiv_2602_16877.QuadCentralizer
public import Papers.arxiv_2602_16877.QuadOverlap
import all Papers.arxiv_2602_16877.MiddleConv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Trace.Nondegenerate

/-!
# Quadratic Relative Character Varieties and Theorem 2.19

Formalizes Subsection 2.2 of `sec/2_minchar.tex` on canonical bilinear-form isometry carriers
(`B.isometryGroup`, `B.skewAdjointSubmodule`, `isometryLieCentralizer B g`, `quadColumnOfIsometry`):
quadratic monodromy representations, $G_\varepsilon$-conjugacy classes and orbit dimensions,
quadratic relative character varieties, the Zariski tangent space at an irreducible representation,
Lemma 2.9 (Simpson Lemma 2.4) proved from first principles via Schur's lemma in $\mathfrak{g}(B)$
and nondegeneracy of the trace pairing, Proposition 2.10 (Simpson Proposition 2.5) and Equation
`eq_Deltaquadratic`, rank-1 quadratic MC-minimality (`IsRankOneQuadMCMinimal`, the rank-1 slice of
Definition 2.11 `def_mcminimalquad`) and numerical MC-minimality (Definition 2.12
`def_numer_Mcmin_charvar`), Theorem 2.19 (`thm_quadthm_charvar`: $r \le 9 d + 54$ for $d \ge 2$),
and an explicit rank-4 symplectic ($Sp(4)$, $d = 4$) non-vacuity witness.

## Main declarations

* `QuadMonodromyRep`, `QuadMonodromyRep.toMonodromyRep`, `QuadMonodromyRep.IsIrreducible`,
  `QuadMonodromyRep.toMonodromyRep_preservesEpsSymmForm`, `QuadMonodromyRep.conj`,
  `quadConjClass`, `quadOrbitDim`, `quadOrbitDim_eq_finrank_range_ad`, `quadOrbitDim_conj`,
  `QuadRelRepSpace`, `QuadRelCharVar`.
* `quadTangentMap`, `quadOrbitMap`, `quadInfinitesimalDeformations`, `quadOrbitTangentSubmodule`,
  `quadCharVarTangentSpace`, `quadCharVarTangentSpace_dim_conj`, `quadCharVarTangentDim`,
  `schur_skewAdjointSubmodule_of_isIrreducible`, `trace_skewAdjointSubmodule_nondegenerate`,
  `finrank_quadCharVarTangentSpace_nat`, `finrank_quadCharVarTangentSpace`.
* `prop_2_5_simpson`, `eq_Deltaquadratic`.
* `QuadMonodromyRep.IsRankOneQuadMCMinimal`,
  `QuadMonodromyRep.isRankOneQuadMCMinimal_iff_defect_nonneg`,
  `QuadMonodromyRep.IsNumericallyMCMinimalRep`, `thm_quadthm_charvar`.
* `symplecticForm4`, `sympRep4`, and `sympRep4_witness`: explicit rank-4 irreducible symplectic
  rank-1 MC-minimal and numerically MC-minimal monodromy triple with $d = 4$.

## Source correspondence

* `sec/2_minchar.tex` (Subsection 2.2: Lemma 2.9 / Simpson Lemma 2.4, Proposition 2.10 / Simpson
  Proposition 2.5, `eq_Deltaquadratic`, rank-1 slice of Definition 2.11 `def_mcminimalquad`,
  Definition 2.12 `def_numer_Mcmin_charvar`, Theorem 2.19 `thm_quadthm_charvar`).
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

open Finset Module

/-! ### Part 1: Quadratic Monodromy Representations, Conjugacy Classes, and Character Varieties -/

/-- A quadratic monodromy representation of $\pi_1(\mathbb{P}^1 \setminus \{t_1, \dots, t_k\})$
with values in the isometry group $G_\varepsilon = B.\mathrm{isometryGroup}$ of a bilinear form
$B$. -/
@[ext]
structure QuadMonodromyRep (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) where
  /-- Local monodromy isometry $g_i \in B.\mathrm{isometryGroup}$ around puncture $t_i$. -/
  mon : Fin k → B.isometryGroup
  /-- Global monodromy relation $g_0 \cdots g_{k-1} = 1$. -/
  prod_eq_one : (List.ofFn mon).prod = 1

namespace QuadMonodromyRep
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}

/-- Underlying general linear monodromy representation forgetting the preserved form $B$. -/
def toMonodromyRep (ρ : QuadMonodromyRep k B) : MonodromyRep k V where
  mon i := (ρ.mon i : V ≃ₗ[ℂ] V)
  prod_eq_one := by
    let ι : B.isometryGroup →* (V ≃ₗ[ℂ] V) := B.isometryGroup.subtype
    rw [show List.ofFn (fun i => (ρ.mon i : V ≃ₗ[ℂ] V)) = (List.ofFn ρ.mon).map ι by
      simp [List.map_ofFn, Function.comp_def, ι], ← map_list_prod, ρ.prod_eq_one, map_one]

@[simp] theorem toMonodromyRep_mon (ρ : QuadMonodromyRep k B) (i : Fin k) :
    ρ.toMonodromyRep.mon i = (ρ.mon i : V ≃ₗ[ℂ] V) := (rfl)

/-- Irreducibility of a quadratic monodromy representation. -/
def IsIrreducible (ρ : QuadMonodromyRep k B) : Prop := ρ.toMonodromyRep.IsIrreducible

theorem isIrreducible_iff (ρ : QuadMonodromyRep k B) :
    ρ.IsIrreducible ↔ ρ.toMonodromyRep.IsIrreducible := Iff.rfl

theorem IsIrreducible.nontrivial {ρ : QuadMonodromyRep k B} (hirr : ρ.IsIrreducible) :
    Nontrivial V := hirr.1

theorem IsIrreducible.eq_bot_or_eq_top {ρ : QuadMonodromyRep k B} (hirr : ρ.IsIrreducible)
    (W : Submodule ℂ V) (hW : ∀ i, ∀ v ∈ W, (ρ.mon i : V ≃ₗ[ℂ] V) v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  hirr.2 W hW

/-- When $B$ is nondegenerate and $\varepsilon$-symmetric, `ρ.toMonodromyRep` satisfies
`MonodromyRep.PreservesEpsSymmForm ε B`. -/
theorem toMonodromyRep_preservesEpsSymmForm {ε : ℤˣ} (hB : B.Nondegenerate)
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (ρ : QuadMonodromyRep k B) :
    ρ.toMonodromyRep.PreservesEpsSymmForm ε B :=
  ⟨hB, hsym, fun i x y => LinearMap.BilinForm.mem_isometryGroup_iff.mp (ρ.mon i).2 x y⟩

/-- Conjugation of a quadratic monodromy representation by $g \in B.\mathrm{isometryGroup}$. -/
def conj (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) : QuadMonodromyRep k B where
  mon i := g * ρ.mon i * g⁻¹
  prod_eq_one := by
    let φ : B.isometryGroup →* B.isometryGroup := MulAut.conj g
    rw [show List.ofFn (fun i => g * ρ.mon i * g⁻¹) = (List.ofFn ρ.mon).map φ by
      simp [List.map_ofFn, Function.comp_def, φ, MulAut.conj_apply],
      ← map_list_prod, ρ.prod_eq_one, map_one]

@[simp] theorem conj_mon (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) (i : Fin k) :
    (ρ.conj g).mon i = g * ρ.mon i * g⁻¹ := (rfl)
@[simp] theorem conj_one (ρ : QuadMonodromyRep k B) : ρ.conj 1 = ρ := by ext i v; simp
@[simp] theorem conj_conj (ρ : QuadMonodromyRep k B) (g h : B.isometryGroup) :
    (ρ.conj g).conj h = ρ.conj (h * g) := by ext i; simp [conj, mul_assoc]

/-- $B.\mathrm{isometryGroup}$-conjugation preserves irreducibility. -/
theorem isIrreducible_conj (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) :
    (ρ.conj g).IsIrreducible ↔ ρ.IsIrreducible := by
  have himp : ∀ (σ : QuadMonodromyRep k B) (u : B.isometryGroup),
      σ.IsIrreducible → (σ.conj u).IsIrreducible := fun σ u ⟨hnt, hsub⟩ =>
    ⟨hnt, fun W hW => by
      let e : V ≃ₗ[ℂ] V := u
      have hinv : ∀ i, ∀ v ∈ W.comap e.toLinearMap,
          (σ.mon i : V ≃ₗ[ℂ] V) v ∈ W.comap e.toLinearMap := fun i v hv => by
        have h1 : e ((σ.mon i : V ≃ₗ[ℂ] V) (e.symm (e v))) ∈ W := hW i (e v) hv
        rwa [e.symm_apply_apply] at h1
      rcases hsub (W.comap e.toLinearMap) hinv with hb | ht
      · left; rw [Submodule.eq_bot_iff]; intro w hw
        have hmem : e.symm w ∈ W.comap e.toLinearMap := by simpa [e] using hw
        rw [hb, Submodule.mem_bot] at hmem; exact e.symm.map_eq_zero_iff.mp hmem
      · right; rw [eq_top_iff]; intro w _
        have hmem : e.symm w ∈ W.comap e.toLinearMap := ht ▸ trivial; simpa [e] using hmem⟩
  exact ⟨fun h => by simpa [conj_conj] using himp (ρ.conj g) g⁻¹ h, himp ρ g⟩
end QuadMonodromyRep

section QuadConjClassBasic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The $B.\mathrm{isometryGroup}$-conjugacy class of $g \in B.\mathrm{isometryGroup}$. -/
def quadConjClass {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) : Set B.isometryGroup :=
  {u | ∃ h : B.isometryGroup, h * g * h⁻¹ = u}

@[simp] theorem mem_quadConjClass_iff {B : LinearMap.BilinForm ℂ V} (g u : B.isometryGroup) :
    u ∈ quadConjClass g ↔ ∃ h : B.isometryGroup, h * g * h⁻¹ = u := Iff.rfl
theorem mem_quadConjClass_self {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) :
    g ∈ quadConjClass g := ⟨1, by simp⟩
theorem quadConjClass_conj {B : LinearMap.BilinForm ℂ V} (g h : B.isometryGroup) :
    quadConjClass (h * g * h⁻¹) = quadConjClass g := by
  ext u; simp only [mem_quadConjClass_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a * h, by rw [← ha]; group⟩,
    fun ⟨a, ha⟩ => ⟨a * h⁻¹, by rw [← ha]; group⟩⟩

/-- Conjugation by a $B$-isometry preserves the Lie algebra `B.skewAdjointSubmodule`. -/
theorem conj_mem_skewAdjointSubmodule {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup)
    {X : Module.End ℂ V} (hX : X ∈ B.skewAdjointSubmodule) :
    (g : V ≃ₗ[ℂ] V).conj X ∈ B.skewAdjointSubmodule := by
  rw [mem_skewAdjointSubmodule_iff]; intro x y
  have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp g.2
  have h1 : B ((g : V ≃ₗ[ℂ] V).conj X x) y =
      B (X ((g : V ≃ₗ[ℂ] V).symm x)) ((g : V ≃ₗ[ℂ] V).symm y) := by
    change B ((g : V ≃ₗ[ℂ] V) (X ((g : V ≃ₗ[ℂ] V).symm x))) y = _
    rw [← hiso _ ((g : V ≃ₗ[ℂ] V).symm y), LinearEquiv.apply_symm_apply]
  have h2 : B x ((g : V ≃ₗ[ℂ] V).conj X y) =
      B ((g : V ≃ₗ[ℂ] V).symm x) (X ((g : V ≃ₗ[ℂ] V).symm y)) := by
    change B x ((g : V ≃ₗ[ℂ] V) (X ((g : V ≃ₗ[ℂ] V).symm y))) = _
    rw [← hiso ((g : V ≃ₗ[ℂ] V).symm x) _, LinearEquiv.apply_symm_apply]
  rw [h1, h2]; exact (mem_skewAdjointSubmodule_iff B X).mp hX _ _

private theorem linearEquiv_conj_mul (g h : V ≃ₗ[ℂ] V) (X : Module.End ℂ V) :
    (g * h).conj X = g.conj (h.conj X) := by ext v; rfl
private theorem linearEquiv_conj_one (X : Module.End ℂ V) :
    (1 : V ≃ₗ[ℂ] V).conj X = X := by ext v; rfl

/-- Adjoint action of `g ∈ B.isometryGroup` as a linear automorphism of
`B.skewAdjointSubmodule`. -/
def quadConjAct {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) :
    B.skewAdjointSubmodule ≃ₗ[ℂ] B.skewAdjointSubmodule where
  toFun X := ⟨(g : V ≃ₗ[ℂ] V).conj X.1, conj_mem_skewAdjointSubmodule g X.2⟩
  invFun X := ⟨((g⁻¹ : B.isometryGroup) : V ≃ₗ[ℂ] V).conj X.1,
    conj_mem_skewAdjointSubmodule g⁻¹ X.2⟩
  map_add' _ _ := Subtype.ext (map_add (g : V ≃ₗ[ℂ] V).conj _ _)
  map_smul' c _ := Subtype.ext (map_smul (g : V ≃ₗ[ℂ] V).conj c _)
  left_inv X := Subtype.ext (by
    change (g : V ≃ₗ[ℂ] V)⁻¹.conj ((g : V ≃ₗ[ℂ] V).conj X.1) = X.1
    rw [← linearEquiv_conj_mul, inv_mul_cancel, linearEquiv_conj_one])
  right_inv X := Subtype.ext (by
    change (g : V ≃ₗ[ℂ] V).conj ((g : V ≃ₗ[ℂ] V)⁻¹.conj X.1) = X.1
    rw [← linearEquiv_conj_mul, mul_inv_cancel, linearEquiv_conj_one])

@[simp] theorem coe_quadConjAct_apply {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup)
    (X : B.skewAdjointSubmodule) :
    (quadConjAct g X : Module.End ℂ V) = (g : V ≃ₗ[ℂ] V).conj X.1 := (rfl)
theorem quadConjAct_mul {B : LinearMap.BilinForm ℂ V} (g h : B.isometryGroup)
    (X : B.skewAdjointSubmodule) :
    quadConjAct (g * h) X = quadConjAct g (quadConjAct h X) :=
  Subtype.ext (linearEquiv_conj_mul (g : V ≃ₗ[ℂ] V) (h : V ≃ₗ[ℂ] V) X.1)
theorem quadConjAct_one {B : LinearMap.BilinForm ℂ V} (X : B.skewAdjointSubmodule) :
    quadConjAct (1 : B.isometryGroup) X = X := Subtype.ext (linearEquiv_conj_one X.1)

/-- Infinitesimal $G_\varepsilon$-conjugation map $X \mapsto X - g X g^{-1}$ on
$\mathfrak{g}(B) = B.\mathrm{skewAdjointSubmodule}$. -/
def quadAdDiff {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) :
    Module.End ℂ B.skewAdjointSubmodule where
  toFun X := X - quadConjAct g X
  map_add' X Y := by simp [map_add]; abel
  map_smul' c X := by simp [map_smul, smul_sub]

@[simp] theorem quadAdDiff_apply {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup)
    (X : B.skewAdjointSubmodule) : quadAdDiff g X = X - quadConjAct g X := (rfl)

/-- Right-translated conjugacy-class tangent space
$T_g C_g = \mathrm{range}(X \mapsto X - g X g^{-1}) \subseteq \mathfrak{g}(B)$. -/
def quadOrbitTangent {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) :
    Submodule ℂ B.skewAdjointSubmodule := LinearMap.range (quadAdDiff g)

/-- The kernel of `quadAdDiff g` is canonically linearly equivalent to
`isometryLieCentralizer B g`. -/
def kerQuadAdDiffEquivCentralizer {B : LinearMap.BilinForm ℂ V} (g : B.isometryGroup) :
    LinearMap.ker (quadAdDiff g) ≃ₗ[ℂ] isometryLieCentralizer B g where
  toFun X := ⟨X.1.1, (mem_isometryLieCentralizer_iff B g X.1.1).mpr
    ⟨(mem_skewAdjointSubmodule_iff B X.1.1).mp X.1.2, by
      have h0 : X.1.1 = (g : V ≃ₗ[ℂ] V).conj X.1.1 :=
        sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp X.2))
      refine LinearMap.ext fun v => ?_
      simpa [LinearEquiv.conj_apply] using
        (congrArg (fun f : Module.End ℂ V => f ((g : V ≃ₗ[ℂ] V) v)) h0).symm⟩⟩
  invFun X :=
    ⟨⟨X.1, (mem_skewAdjointSubmodule_iff B X.1).mpr
      ((mem_isometryLieCentralizer_iff B g X.1).mp X.2).1⟩, by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      change X.1 - (g : V ≃ₗ[ℂ] V).conj X.1 = 0
      rw [sub_eq_zero]; refine LinearMap.ext fun v => ?_
      have hcomm := ((mem_isometryLieCentralizer_iff B g X.1).mp X.2).2
      simpa [LinearEquiv.conj_apply] using
        (congrArg (fun f : Module.End ℂ V => f ((g : V ≃ₗ[ℂ] V).symm v)) hcomm).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem quadConjAct_adDiff {B : LinearMap.BilinForm ℂ V} (g h : B.isometryGroup)
    (X : B.skewAdjointSubmodule) :
    quadConjAct h (quadAdDiff g X) = quadAdDiff (h * g * h⁻¹) (quadConjAct h X) := by
  simp only [quadAdDiff_apply, map_sub, ← quadConjAct_mul]
  congr 1; rw [show h * g * h⁻¹ * h = h * g by group]

/-- Conjugation by `h ∈ B.isometryGroup` induces a linear equivalence between orbit tangent spaces
`quadOrbitTangent g ≃ₗ[ℂ] quadOrbitTangent (h * g * h⁻¹)`. -/
def quadOrbitTangentEquivConj {B : LinearMap.BilinForm ℂ V} (g h : B.isometryGroup) :
    quadOrbitTangent g ≃ₗ[ℂ] quadOrbitTangent (h * g * h⁻¹) where
  toFun Y := ⟨quadConjAct h Y.1, by
    obtain ⟨X, hX⟩ := Y.2; exact ⟨quadConjAct h X, by rw [← quadConjAct_adDiff, hX]⟩⟩
  invFun Y := ⟨quadConjAct h⁻¹ Y.1, by
    obtain ⟨X, hX⟩ := Y.2; refine ⟨quadConjAct h⁻¹ X, ?_⟩
    have h1 := congrArg (quadConjAct h⁻¹) (quadConjAct_adDiff g h (quadConjAct h⁻¹ X))
    simp only [← quadConjAct_mul, inv_mul_cancel, mul_inv_cancel, quadConjAct_one] at h1
    exact h1.trans (congrArg (quadConjAct h⁻¹) hX)⟩
  map_add' _ _ := Subtype.ext (map_add (quadConjAct h) _ _)
  map_smul' c _ := Subtype.ext (map_smul (quadConjAct h) c _)
  left_inv Y := Subtype.ext (by
    change quadConjAct h⁻¹ (quadConjAct h Y.1) = Y.1
    rw [← quadConjAct_mul, inv_mul_cancel, quadConjAct_one])
  right_inv Y := Subtype.ext (by
    change quadConjAct h (quadConjAct h⁻¹ Y.1) = Y.1
    rw [← quadConjAct_mul, mul_inv_cancel, quadConjAct_one])

/-- Quadratic relative representation space of irreducible representations $\rho$ with
$\rho(\gamma_i) \in C_i$. -/
def QuadRelRepSpace {k : ℕ} (B : LinearMap.BilinForm ℂ V) (C : Fin k → Set B.isometryGroup) :
    Set (QuadMonodromyRep k B) :=
  {ρ | ρ.IsIrreducible ∧ ∀ i : Fin k, ρ.mon i ∈ C i}

/-- $B.\mathrm{isometryGroup}$-conjugation equivalence relation on `QuadRelRepSpace B C`. -/
def quadRelRepSetoid {k : ℕ} (B : LinearMap.BilinForm ℂ V) (C : Fin k → Set B.isometryGroup) :
    Setoid (QuadRelRepSpace B C) where
  r ρ₁ ρ₂ := ∃ g : B.isometryGroup, ρ₁.1.conj g = ρ₂.1
  iseqv :=
    ⟨fun ρ => ⟨1, ρ.1.conj_one⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, QuadMonodromyRep.conj_conj, inv_mul_cancel,
       QuadMonodromyRep.conj_one]⟩,
     fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [← QuadMonodromyRep.conj_conj, hg, hh]⟩⟩

/-- Quadratic relative character variety
$\mathscr{X}^{\mathrm{irred}}(r, \varepsilon, C_1, \dots, C_k)$ as the
$B.\mathrm{isometryGroup}$-conjugation quotient of `QuadRelRepSpace B C`. -/
def QuadRelCharVar {k : ℕ} (B : LinearMap.BilinForm ℂ V) (C : Fin k → Set B.isometryGroup) :
    Type _ := Quotient (quadRelRepSetoid B C)
end QuadConjClassBasic

section QuadOrbitDim
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Dimension of the $B.\mathrm{isometryGroup}$-conjugacy class of $g$:
$\dim C_g = \dim \mathfrak{g}(B) - \dim \mathfrak{z}_{\mathfrak{g}(B)}(g)$. -/
noncomputable def quadOrbitDim (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup) : ℕ :=
  finrank ℂ B.skewAdjointSubmodule - finrank ℂ (isometryLieCentralizer B g)

private theorem finrank_quadOrbitTangent_add_centralizer (B : LinearMap.BilinForm ℂ V)
    (g : B.isometryGroup) :
    finrank ℂ (quadOrbitTangent g) + finrank ℂ (isometryLieCentralizer B g) =
      finrank ℂ B.skewAdjointSubmodule := by
  have h := LinearMap.finrank_range_add_finrank_ker (quadAdDiff g)
  rwa [(kerQuadAdDiffEquivCentralizer g).finrank_eq] at h

/-- The Lie algebra centralizer dimension is at most $\dim \mathfrak{g}(B)$. -/
theorem finrank_isometryLieCentralizer_le (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup) :
    finrank ℂ (isometryLieCentralizer B g) ≤ finrank ℂ B.skewAdjointSubmodule := by
  have h := finrank_quadOrbitTangent_add_centralizer B g; omega

/-- Additive identity $\dim C_g + \dim \mathfrak{z}_{\mathfrak{g}(B)}(g) = \dim \mathfrak{g}(B)$. -/
theorem quadOrbitDim_add_finrank_centralizer (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup) :
    quadOrbitDim B g + finrank ℂ (isometryLieCentralizer B g) =
      finrank ℂ B.skewAdjointSubmodule := by
  rw [quadOrbitDim, Nat.sub_add_cancel (finrank_isometryLieCentralizer_le B g)]

/-- The orbit dimension equals the dimension of `quadOrbitTangent g`. -/
theorem quadOrbitDim_eq_finrank_range_ad (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup) :
    quadOrbitDim B g = finrank ℂ (quadOrbitTangent g) := by
  have h := finrank_quadOrbitTangent_add_centralizer B g; rw [quadOrbitDim]; omega

/-- Conjugacy invariance of `quadOrbitDim` under conjugation in `B.isometryGroup`. -/
theorem quadOrbitDim_conj (B : LinearMap.BilinForm ℂ V) (g h : B.isometryGroup) :
    quadOrbitDim B (h * g * h⁻¹) = quadOrbitDim B g := by
  rw [quadOrbitDim_eq_finrank_range_ad, quadOrbitDim_eq_finrank_range_ad]
  exact (quadOrbitTangentEquivConj g h).finrank_eq.symm
end QuadOrbitDim

/-! ### Part 2: Zariski Tangent Space and Lemma 2.9 (Simpson Lemma 2.4) -/

section QuadTangentSpace
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}

/-- Prefix product $P_m = g_0 \cdots g_{m-1} \in B.\mathrm{isometryGroup}$. -/
def quadPrefixProd (ρ : QuadMonodromyRep k B) (m : ℕ) : B.isometryGroup :=
  ((List.ofFn ρ.mon).take m).prod

theorem quadPrefixProd_zero (ρ : QuadMonodromyRep k B) : quadPrefixProd ρ 0 = 1 := by
  simp [quadPrefixProd]
theorem quadPrefixProd_length (ρ : QuadMonodromyRep k B) : quadPrefixProd ρ k = 1 := by
  rw [quadPrefixProd, List.take_of_length_le (by simp), ρ.prod_eq_one]
theorem quadPrefixProd_succ (ρ : QuadMonodromyRep k B) (i : Fin k) :
    quadPrefixProd ρ (i.1 + 1) = quadPrefixProd ρ i.1 * ρ.mon i := by
  have hlt : i.1 < (List.ofFn ρ.mon).length := by simp
  rw [quadPrefixProd, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.prod_append, List.prod_singleton, List.getElem_ofFn]; rfl
theorem quadPrefixProd_conj (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) (m : ℕ) :
    quadPrefixProd (ρ.conj g) m = g * quadPrefixProd ρ m * g⁻¹ := by
  let φ : B.isometryGroup →* B.isometryGroup := MulAut.conj g
  change ((List.ofFn (fun i => φ (ρ.mon i))).take m).prod = φ (quadPrefixProd ρ m)
  rw [show List.ofFn (fun i => φ (ρ.mon i)) = (List.ofFn ρ.mon).map φ by
    simp [List.map_ofFn, Function.comp_def], ← List.map_take, ← map_list_prod]; rfl

/-- Product-relation differential $d\mu : \prod_i T_{g_i} C_i \to \mathfrak{g}(B)$,
$(Y_0, \dots, Y_{k-1}) \mapsto \sum_i P_i Y_i P_i^{-1}$. -/
def quadTangentMap (ρ : QuadMonodromyRep k B) :
    (∀ i : Fin k, quadOrbitTangent (ρ.mon i)) →ₗ[ℂ] B.skewAdjointSubmodule where
  toFun Y := ∑ i : Fin k, quadConjAct (quadPrefixProd ρ i.1) (Y i : B.skewAdjointSubmodule)
  map_add' _ _ := by simp only [Pi.add_apply, Submodule.coe_add, map_add, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply,
    smul_sum]

/-- Infinitesimal $G_\varepsilon$-conjugation differential
$\delta : \mathfrak{g}(B) \to \prod_i T_{g_i} C_i$, $X \mapsto (i \mapsto X - g_i X g_i^{-1})$. -/
def quadOrbitMap (ρ : QuadMonodromyRep k B) :
    B.skewAdjointSubmodule →ₗ[ℂ] (∀ i : Fin k, quadOrbitTangent (ρ.mon i)) :=
  LinearMap.pi fun i => LinearMap.rangeRestrict (quadAdDiff (ρ.mon i))

private theorem telescoping_fin_sum {M : Type*} [AddCommGroup M] (k : ℕ) (f : ℕ → M) :
    ∑ i : Fin k, (f i.1 - f (i.1 + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; abel

/-- The composition $d\mu \circ \delta$ vanishes identically by telescoping. -/
theorem quadTangentMap_comp_quadOrbitMap (ρ : QuadMonodromyRep k B) :
    quadTangentMap ρ ∘ₗ quadOrbitMap ρ = 0 := by
  refine LinearMap.ext fun X => ?_
  change ∑ i : Fin k, quadConjAct (quadPrefixProd ρ i.1) (X - quadConjAct (ρ.mon i) X) = 0
  have hterm : ∀ i : Fin k,
      quadConjAct (quadPrefixProd ρ i.1) (X - quadConjAct (ρ.mon i) X) =
        quadConjAct (quadPrefixProd ρ i.1) X - quadConjAct (quadPrefixProd ρ (i.1 + 1)) X :=
    fun i => by rw [map_sub, quadPrefixProd_succ, quadConjAct_mul]
  simp_rw [hterm]
  rw [telescoping_fin_sum k (fun m => quadConjAct (quadPrefixProd ρ m) X),
    quadPrefixProd_zero, quadPrefixProd_length, sub_self]

/-- Infinitesimal deformation space $\ker(d\mu) \subseteq \prod_i T_{g_i} C_i$. -/
def quadInfinitesimalDeformations (ρ : QuadMonodromyRep k B) :
    Submodule ℂ (∀ i : Fin k, quadOrbitTangent (ρ.mon i)) := LinearMap.ker (quadTangentMap ρ)

/-- The image of $\delta$ sits inside `quadInfinitesimalDeformations ρ`. -/
theorem range_quadOrbitMap_le_infinitesimalDeformations (ρ : QuadMonodromyRep k B) :
    LinearMap.range (quadOrbitMap ρ) ≤ quadInfinitesimalDeformations ρ := by
  rintro _ ⟨X, rfl⟩; exact congrArg (fun f => f X) (quadTangentMap_comp_quadOrbitMap ρ)

/-- The infinitesimal $G_\varepsilon$-orbit submodule inside
`quadInfinitesimalDeformations ρ`. -/
def quadOrbitTangentSubmodule (ρ : QuadMonodromyRep k B) :
    Submodule ℂ (quadInfinitesimalDeformations ρ) :=
  (LinearMap.range (quadOrbitMap ρ)).comap (quadInfinitesimalDeformations ρ).subtype

/-- Zariski tangent space
$T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \ker(d\mu) / \mathrm{im}(\delta)$
to the quadratic relative character variety at $\rho$. -/
abbrev quadCharVarTangentSpace (ρ : QuadMonodromyRep k B) : Type _ :=
  quadInfinitesimalDeformations ρ ⧸ quadOrbitTangentSubmodule ρ

/-- $B.\mathrm{isometryGroup}$-conjugation induces a linear equivalence between Zariski tangent
spaces. -/
def quadCharVarTangentSpaceEquivConj (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) :
    quadCharVarTangentSpace ρ ≃ₗ[ℂ] quadCharVarTangentSpace (ρ.conj g) := by
  let e_i : ∀ i : Fin k, quadOrbitTangent (ρ.mon i) ≃ₗ[ℂ] quadOrbitTangent ((ρ.conj g).mon i) :=
    fun i => quadOrbitTangentEquivConj (ρ.mon i) g
  let E : (∀ i : Fin k, quadOrbitTangent (ρ.mon i)) ≃ₗ[ℂ]
      (∀ i : Fin k, quadOrbitTangent ((ρ.conj g).mon i)) := LinearEquiv.piCongrRight e_i
  have hE_diff : ∀ Y, quadTangentMap (ρ.conj g) (E Y) = quadConjAct g (quadTangentMap ρ Y) :=
    fun Y => by
      simp only [quadTangentMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, E,
        e_i, quadOrbitTangentEquivConj]
      refine sum_congr rfl fun i _ => ?_
      change quadConjAct (quadPrefixProd (ρ.conj g) i.1) (quadConjAct g (Y i).1) =
        quadConjAct g (quadConjAct (quadPrefixProd ρ i.1) (Y i).1)
      rw [quadPrefixProd_conj, ← quadConjAct_mul, ← quadConjAct_mul]; congr 1; group
  have hE_orb : ∀ X, E (quadOrbitMap ρ X) = quadOrbitMap (ρ.conj g) (quadConjAct g X) :=
    fun X => by
      ext i v
      change (quadConjAct g (quadAdDiff (ρ.mon i) X) : Module.End ℂ V) v =
        (quadAdDiff (g * ρ.mon i * g⁻¹) (quadConjAct g X) : Module.End ℂ V) v
      rw [quadConjAct_adDiff]
  let Einf : quadInfinitesimalDeformations ρ ≃ₗ[ℂ] quadInfinitesimalDeformations (ρ.conj g) :=
    { toFun := fun ⟨Y, hY⟩ => ⟨E Y, by
        rw [quadInfinitesimalDeformations, LinearMap.mem_ker, hE_diff,
          LinearMap.mem_ker.mp hY, map_zero]⟩
      invFun := fun ⟨Y, hY⟩ => ⟨E.symm Y, by
        rw [quadInfinitesimalDeformations, LinearMap.mem_ker]
        exact (quadConjAct g).map_eq_zero_iff.mp
          (by rw [← hE_diff, E.apply_symm_apply]; exact hY)⟩
      map_add' := fun _ _ => Subtype.ext (map_add E _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul E c _)
      left_inv := fun ⟨Y, _⟩ => Subtype.ext (E.symm_apply_apply Y)
      right_inv := fun ⟨Y, _⟩ => Subtype.ext (E.apply_symm_apply Y) }
  refine Submodule.Quotient.equiv (quadOrbitTangentSubmodule ρ)
    (quadOrbitTangentSubmodule (ρ.conj g)) Einf ?_
  ext ⟨Y, hY⟩
  simp only [Submodule.mem_map, quadOrbitTangentSubmodule, Submodule.mem_comap,
    Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨Y₀, _⟩, ⟨X, hX⟩, hEq⟩
    have hEY : E Y₀ = Y := congrArg Subtype.val hEq
    exact ⟨quadConjAct g X, by rw [← hE_orb, hX, hEY]⟩
  · rintro ⟨X, hX⟩
    refine ⟨Einf.symm ⟨Y, hY⟩, ⟨quadConjAct g⁻¹ X, E.injective (by
      change E (quadOrbitMap ρ (quadConjAct g⁻¹ X)) = E (E.symm Y)
      rw [hE_orb, E.apply_symm_apply, ← quadConjAct_mul, mul_inv_cancel, quadConjAct_one, hX])⟩,
      Einf.apply_symm_apply ⟨Y, hY⟩⟩

/-- $B.\mathrm{isometryGroup}$-conjugation preserves the Zariski tangent space dimension. -/
theorem quadCharVarTangentSpace_dim_conj (ρ : QuadMonodromyRep k B) (g : B.isometryGroup) :
    finrank ℂ (quadCharVarTangentSpace (ρ.conj g)) = finrank ℂ (quadCharVarTangentSpace ρ) :=
  (quadCharVarTangentSpaceEquivConj ρ g).finrank_eq.symm

/-- Zariski tangent space dimension descended to `QuadRelCharVar B C`. -/
noncomputable def quadCharVarTangentDim {C : Fin k → Set B.isometryGroup} :
    QuadRelCharVar B C → ℕ :=
  Quotient.lift (fun ρ : QuadRelRepSpace B C => finrank ℂ (quadCharVarTangentSpace ρ.1))
    fun _ _ ⟨g, hg⟩ => by rw [← hg, quadCharVarTangentSpace_dim_conj]
end QuadTangentSpace

section LemmaSimpson
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Schur's lemma in $\mathfrak{g}(B)$**: for an irreducible quadratic representation preserving
a nondegenerate form $B$, any $B$-skew-adjoint endomorphism commuting with every local monodromy
vanishes. -/
theorem schur_skewAdjointSubmodule_of_isIrreducible {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible)
    {Z : Module.End ℂ V} (hZ_skew : Z ∈ B.skewAdjointSubmodule)
    (hZ_comm : ∀ i : Fin k,
      ((ρ.mon i : V ≃ₗ[ℂ] V) : Module.End ℂ V) * Z =
        Z * ((ρ.mon i : V ≃ₗ[ℂ] V) : Module.End ℂ V)) : Z = 0 := by
  have : Nontrivial V := hirr.nontrivial
  obtain ⟨c, hc⟩ := Z.exists_eigenvalue
  have hinv : ∀ i : Fin k, ∀ v ∈ Z.eigenspace c, (ρ.mon i : V ≃ₗ[ℂ] V) v ∈ Z.eigenspace c :=
    fun i v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcomm : (ρ.mon i : V ≃ₗ[ℂ] V) (Z v) = Z ((ρ.mon i : V ≃ₗ[ℂ] V) v) :=
        congrArg (fun f : Module.End ℂ V => f v) (hZ_comm i)
      rw [← hcomm, hv, map_smul]
  have htop : Z.eigenspace c = ⊤ := (hirr.eq_bot_or_eq_top (Z.eigenspace c) hinv).resolve_left hc
  have hZc : Z = c • (1 : Module.End ℂ V) :=
    LinearMap.ext fun v => Module.End.mem_eigenspace_iff.mp (htop ▸ trivial)
  obtain ⟨x, hx0⟩ := exists_ne (0 : V)
  have hnotall : ¬ ∀ y : V, B x y = 0 := fun h => hx0 (hB.1 x h)
  push Not at hnotall; obtain ⟨y, hBxy⟩ := hnotall
  have h0 := (mem_skewAdjointSubmodule_iff B Z).mp hZ_skew x y
  rw [hZc] at h0
  simp only [LinearMap.smul_apply, one_apply_eq_self, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right] at h0
  have hc0 : c = 0 := by
    have h2c : 2 * c = 0 :=
      (mul_eq_zero.mp (by linear_combination h0 : (2 * c) * B x y = 0)).resolve_right hBxy
    exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  rw [hZc, hc0, zero_smul]

/-- For an irreducible representation preserving a nondegenerate form $B$, the infinitesimal
$G_\varepsilon$-conjugation map $\delta : \mathfrak{g}(B) \to \prod_i T_{g_i} C_i$ is injective. -/
theorem ker_quadOrbitMap_eq_bot {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    LinearMap.ker (quadOrbitMap ρ) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro Z hZ; apply Subtype.ext
  refine schur_skewAdjointSubmodule_of_isIrreducible hB ρ hirr Z.2 fun i => ?_
  have hi : quadAdDiff (ρ.mon i) Z = 0 :=
    congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hZ) i)
  exact ((mem_isometryLieCentralizer_iff B (ρ.mon i) Z.1).mp
    (kerQuadAdDiffEquivCentralizer (ρ.mon i) ⟨Z, hi⟩).2).2

/-- Rank of the infinitesimal $G_\varepsilon$-orbit submodule:
$\dim \mathrm{im}(\delta) = \dim \mathfrak{g}(B)$. -/
theorem finrank_quadOrbitTangentSubmodule {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    finrank ℂ (quadOrbitTangentSubmodule ρ) = finrank ℂ B.skewAdjointSubmodule := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (quadOrbitMap ρ)
  rw [ker_quadOrbitMap_eq_bot hB ρ hirr, finrank_bot, add_zero] at hrn
  have hmap : (quadOrbitTangentSubmodule ρ).map (quadInfinitesimalDeformations ρ).subtype =
      LinearMap.range (quadOrbitMap ρ) :=
    Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]; exact range_quadOrbitMap_le_infinitesimalDeformations ρ)
  rw [show finrank ℂ (quadOrbitTangentSubmodule ρ) = finrank ℂ (LinearMap.range (quadOrbitMap ρ)) by
    rw [← hmap, Submodule.finrank_map_subtype_eq]]
  exact hrn

private theorem trace_mul_conj (e : V ≃ₗ[ℂ] V) (Z f : Module.End ℂ V) :
    LinearMap.trace ℂ V (Z * e.conj f) = LinearMap.trace ℂ V (e⁻¹.conj Z * f) := by
  have h1 : Z * e.conj f = (Z ∘ₗ e.toLinearMap ∘ₗ f) ∘ₗ e.symm.toLinearMap := by ext v; rfl
  have h2 : e⁻¹.conj Z * f = e.symm.toLinearMap ∘ₗ (Z ∘ₗ e.toLinearMap ∘ₗ f) := by ext v; rfl
  rw [h1, LinearMap.trace_comp_comm', h2]

private theorem trace_leftAdjoint {B : LinearMap.BilinForm ℂ V} [B.IsPerfPair]
    (f : Module.End ℂ V) : LinearMap.trace ℂ V (B.leftAdjoint f) = LinearMap.trace ℂ V f := by
  rw [← LinearMap.BilinForm.toPerfPair_symm_conj_dualMap, trace_conj_eq B.toPerfPair]
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b.dualBasis, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    LinearMap.dualMap_apply]
  conv_lhs => rw [← b.sum_repr (f (b i))]
  rw [map_sum]; simp [Finsupp.single_apply]

/-- **Nondegeneracy of the trace pairing on $\mathfrak{g}(B)$**: for a nondegenerate
$\varepsilon$-symmetric form $B$, if $Z \in \mathfrak{g}(B)$ satisfies $\mathrm{tr}(Z Y) = 0$ for
all $Y \in \mathfrak{g}(B)$, then $Z = 0$. -/
theorem trace_skewAdjointSubmodule_nondegenerate {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    {Z : Module.End ℂ V} (hZ : Z ∈ B.skewAdjointSubmodule)
    (horth : ∀ Y ∈ B.skewAdjointSubmodule, LinearMap.trace ℂ V (Z * Y) = 0) : Z = 0 := by
  have : B.IsPerfPair := hB.isPerfPair
  have hss : B.IsSymm ∨ B.IsSkewSymm := bilin_isSymm_or_isSkewSymm_of_epsSymm hsym
  have hZadj : B.leftAdjoint Z = -Z := by
    rw [eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
    simp only [LinearMap.neg_apply, map_neg]
    linear_combination -((mem_skewAdjointSubmodule_iff B Z).mp hZ x y)
  refine LinearMap.forall_trace_mul_eq_zero_iff.mp fun A => ?_
  set K : Module.End ℂ V := ((2 : ℂ)⁻¹) • (A - B.leftAdjoint A)
  set S : Module.End ℂ V := ((2 : ℂ)⁻¹) • (A + B.leftAdjoint A)
  have hA : A = K + S := by
    ext v; simp only [K, S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    rw [← smul_add, show A v - B.leftAdjoint A v + (A v + B.leftAdjoint A v) =
      (2 : ℂ) • A v by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hK : K ∈ B.skewAdjointSubmodule := (mem_skewAdjointSubmodule_iff B K).mpr fun x y => by
    simp only [K, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right]
    have h1 : B (B.leftAdjoint A x) y = B x (A y) := B.apply_leftAdjoint_left A x y
    have h2 : B x (B.leftAdjoint A y) = B (A x) y := by
      have h3 := B.apply_leftAdjoint_left (B.leftAdjoint A) x y
      rw [LinearMap.BilinForm.leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm hss] at h3
      exact h3.symm
    rw [h1, h2]; ring
  have hSadj : B.leftAdjoint S = S := by
    simp only [S, map_smul, map_add,
      LinearMap.BilinForm.leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm hss, add_comm]
  have htrK : LinearMap.trace ℂ V (Z * K) = 0 := horth K hK
  have htrS : LinearMap.trace ℂ V (Z * S) = 0 := by
    have h1 := trace_leftAdjoint (B := B) (Z * S)
    rw [B.leftAdjoint_mul, hSadj, hZadj, mul_neg, map_neg, LinearMap.trace_mul_comm ℂ S Z] at h1
    exact (mul_eq_zero.mp (by linear_combination -h1 :
      (2 : ℂ) * LinearMap.trace ℂ V (Z * S) = 0)).resolve_left two_ne_zero
  rw [hA, mul_add, map_add, htrK, htrS, add_zero]

/-- At an irreducible quadratic representation, the product-relation differential
$d\mu : \prod_i T_{g_i} C_i \to \mathfrak{g}(B)$ is surjective. -/
theorem range_quadTangentMap_eq_top {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    LinearMap.range (quadTangentMap ρ) = ⊤ := by
  set R := LinearMap.range (quadTangentMap ρ)
  let res : B.skewAdjointSubmodule →ₗ[ℂ] Dual ℂ R :=
    ⟨⟨fun Z => ⟨⟨fun U => LinearMap.trace ℂ V (Z.1 * U.1.1), fun _ _ => by simp [mul_add]⟩,
      fun _ _ => by simp⟩, fun _ _ => by ext U; simp [add_mul]⟩, fun _ _ => by ext U; simp⟩
  have hker_res : LinearMap.ker res = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro Z hZ; rw [LinearMap.mem_ker] at hZ; apply Subtype.ext
    have horth : ∀ i : Fin k, ∀ X : B.skewAdjointSubmodule,
        LinearMap.trace ℂ V
          (Z.1 * ((quadPrefixProd ρ i.1 : V ≃ₗ[ℂ] V).conj (quadAdDiff (ρ.mon i) X).1)) = 0 :=
      fun i X => by
        let Y : ∀ j : Fin k, quadOrbitTangent (ρ.mon j) :=
          Pi.single i ⟨quadAdDiff (ρ.mon i) X, X, rfl⟩
        have hU : (quadTangentMap ρ Y).1 =
            (quadPrefixProd ρ i.1 : V ≃ₗ[ℂ] V).conj (quadAdDiff (ρ.mon i) X).1 := by
          have h1 : quadTangentMap ρ Y =
              quadConjAct (quadPrefixProd ρ i.1) (quadAdDiff (ρ.mon i) X) := by
            change ∑ j : Fin k, quadConjAct (quadPrefixProd ρ j.1) (Y j).1 = _
            rw [Fintype.sum_eq_single i]; · simp [Y]
            · intro j hji; simp [Y, Pi.single_eq_of_ne hji]
          exact congrArg Subtype.val h1
        simpa [res, hU] using congrArg (fun f : Dual ℂ R => f ⟨quadTangentMap ρ Y, Y, rfl⟩) hZ
    have hstep : ∀ i : Fin k,
        quadConjAct (ρ.mon i)⁻¹ (quadConjAct (quadPrefixProd ρ i.1)⁻¹ Z) =
          quadConjAct (quadPrefixProd ρ i.1)⁻¹ Z := fun i => by
      set W := quadConjAct (quadPrefixProd ρ i.1)⁻¹ Z
      have hD : W - quadConjAct (ρ.mon i)⁻¹ W = 0 := Subtype.ext <|
        trace_skewAdjointSubmodule_nondegenerate hB hsym (W - quadConjAct (ρ.mon i)⁻¹ W).2
          fun X hX => by
            have h0 := horth i ⟨X, hX⟩
            change LinearMap.trace ℂ V
              (Z.1 * (quadPrefixProd ρ i.1 : V ≃ₗ[ℂ] V).conj (X - (ρ.mon i : V ≃ₗ[ℂ] V).conj X)) =
              0 at h0
            rw [trace_mul_conj, mul_sub, map_sub, trace_mul_conj] at h0
            simpa [W, sub_mul, map_sub] using h0
      exact (sub_eq_zero.mp hD).symm
    have hconst : ∀ m ≤ k, quadConjAct (quadPrefixProd ρ m)⁻¹ Z = Z := fun m hm => by
      induction m with
      | zero => rw [quadPrefixProd_zero, inv_one, quadConjAct_one]
      | succ m ih =>
        have hlt : m < k := by omega
        rw [quadPrefixProd_succ ρ ⟨m, hlt⟩, mul_inv_rev, quadConjAct_mul]
        exact (hstep ⟨m, hlt⟩).trans (ih (by omega))
    refine schur_skewAdjointSubmodule_of_isIrreducible hB ρ hirr Z.2 fun i => ?_
    have hi := congrArg Subtype.val (hstep i); rw [hconst i.1 i.2.le] at hi
    refine LinearMap.ext fun v => ?_
    have hv : (ρ.mon i : V ≃ₗ[ℂ] V) ((ρ.mon i : V ≃ₗ[ℂ] V).symm (Z.1 ((ρ.mon i : V ≃ₗ[ℂ] V) v))) =
        (ρ.mon i : V ≃ₗ[ℂ] V) (Z.1 v) :=
      congrArg (fun f : Module.End ℂ V => (ρ.mon i : V ≃ₗ[ℂ] V) (f v)) hi
    rw [LinearEquiv.apply_symm_apply] at hv; exact hv.symm
  have hres_rn := LinearMap.finrank_range_add_finrank_ker res
  rw [hker_res, finrank_bot, add_zero] at hres_rn
  have hrange_le : finrank ℂ (LinearMap.range res) ≤ finrank ℂ R :=
    (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
  have hR_le : finrank ℂ R ≤ finrank ℂ B.skewAdjointSubmodule := Submodule.finrank_le R
  exact Submodule.eq_top_of_finrank_eq (le_antisymm hR_le (by linarith))

/-- Rank of the product-relation differential $d\mu$:
$\dim \mathrm{im}(d\mu) = \dim \mathfrak{g}(B)$. -/
theorem finrank_range_quadTangentMap {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    finrank ℂ (LinearMap.range (quadTangentMap ρ)) = finrank ℂ B.skewAdjointSubmodule := by
  rw [range_quadTangentMap_eq_top hB hsym ρ hirr, finrank_top]

/-- Additive `ℕ` Zariski tangent space dimension formula for an irreducible quadratic
representation:
$\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} + 2 \dim \mathfrak{g}(B) = \sum_{i=1}^k \dim C_i$. -/
theorem finrank_quadCharVarTangentSpace_nat {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    finrank ℂ (quadCharVarTangentSpace ρ) + 2 * finrank ℂ B.skewAdjointSubmodule =
      ∑ i : Fin k, quadOrbitDim B (ρ.mon i) := by
  have hquot := Submodule.finrank_quotient_add_finrank (quadOrbitTangentSubmodule ρ)
  have hker := LinearMap.finrank_range_add_finrank_ker (quadTangentMap ρ)
  rw [finrank_pi_fintype, show ∑ i : Fin k, finrank ℂ (quadOrbitTangent (ρ.mon i)) =
    ∑ i : Fin k, quadOrbitDim B (ρ.mon i) from
    sum_congr rfl fun i _ => (quadOrbitDim_eq_finrank_range_ad B (ρ.mon i)).symm] at hker
  have h1 := finrank_range_quadTangentMap hB hsym ρ hirr
  have h2 := finrank_quadOrbitTangentSubmodule hB ρ hirr
  change finrank ℂ (quadCharVarTangentSpace ρ) + finrank ℂ (quadOrbitTangentSubmodule ρ) =
    finrank ℂ (quadInfinitesimalDeformations ρ) at hquot
  change finrank ℂ (LinearMap.range (quadTangentMap ρ)) +
    finrank ℂ (quadInfinitesimalDeformations ρ) = ∑ i : Fin k, quadOrbitDim B (ρ.mon i) at hker
  omega

/-- Nonnegativity bound $2 \dim \mathfrak{g}(B) \le \sum_{i=1}^k \dim C_i$ for irreducible
quadratic monodromy representations. -/
theorem two_mul_finrank_skewAdjointSubmodule_le_sum_quadOrbitDim {ε : ℤˣ}
    {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    2 * finrank ℂ B.skewAdjointSubmodule ≤ ∑ i : Fin k, quadOrbitDim B (ρ.mon i) := by
  have h := finrank_quadCharVarTangentSpace_nat hB hsym ρ hirr; omega

/-- Zariski tangent space dimension formula for an irreducible quadratic representation $\rho$:
$\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \sum_{i=1}^k \dim C_i - 2 \dim \mathfrak{g}(B)$. -/
theorem finrank_quadCharVarTangentSpace {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    (finrank ℂ (quadCharVarTangentSpace ρ) : ℤ) =
      (∑ i : Fin k, (quadOrbitDim B (ρ.mon i) : ℤ)) -
        2 * (finrank ℂ B.skewAdjointSubmodule : ℤ) := by
  have hz : (finrank ℂ (quadCharVarTangentSpace ρ) : ℤ) +
      2 * (finrank ℂ B.skewAdjointSubmodule : ℤ) =
      ∑ i : Fin k, (quadOrbitDim B (ρ.mon i) : ℤ) := by
    exact_mod_cast finrank_quadCharVarTangentSpace_nat hB hsym ρ hirr
  linarith

/-! ### Part 3: Proposition 2.10 (`prop_2_5_simpson`) and Equation `eq_Deltaquadratic` -/

/-- Twice the Zariski tangent space dimension at an irreducible quadratic representation of rank
$r$ and type $\varepsilon$ on $k$ punctures, expressed in terms of the type-$m$, type-$e$, and
type-$f$ dual Jordan parts. -/
theorem prop_2_5_simpson {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep k B) (hirr : ρ.IsIrreducible) :
    let r := finrank ℂ V
    let col := fun i : Fin k => quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) (ρ.mon i)
    2 * (finrank ℂ (quadCharVarTangentSpace ρ) : ℤ) =
      ((k : ℤ) - 2) * (r : ℤ) ^ 2
        - 2 * ∑ i : Fin k, (((col i).mParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - ∑ i : Fin k, (((col i).eParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - ∑ i : Fin k, (((col i).fParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - (ε : ℤ) * (((k : ℤ) - 2) * (r : ℤ)
          - ∑ i : Fin k, multisetAltSum (col i).eParts
          - ∑ i : Fin k, multisetAltSum (col i).fParts) := by
  dsimp only; set r := finrank ℂ V
  set col := fun i : Fin k => quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) (ρ.mon i)
  have hL := finrank_quadCharVarTangentSpace hB hsym ρ hirr
  have hG := two_mul_finrank_skewAdjointSubmodule B hB hsym
  have horb : ∀ i : Fin k, 2 * (quadOrbitDim B (ρ.mon i) : ℤ) =
      (r : ℤ) ^ 2
        - 2 * (((col i).mParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - (((col i).eParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - (((col i).fParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - (ε : ℤ) * ((r : ℤ) - multisetAltSum (col i).eParts - multisetAltSum (col i).fParts) :=
    fun i => by
      have h1 := two_mul_isometryOrbitDim B hB hsym (ρ.mon i)
      have hcast : (quadOrbitDim B (ρ.mon i) : ℤ) =
          (finrank ℂ B.skewAdjointSubmodule : ℤ) -
            (finrank ℂ (isometryLieCentralizer B (ρ.mon i)) : ℤ) := by
        rw [quadOrbitDim, Nat.cast_sub (finrank_isometryLieCentralizer_le B (ρ.mon i))]
      have hsq : (sumSqParts (col i).toPartition : ℤ) =
          (((col i).eParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) +
            (((col i).fParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) +
            2 * (((col i).mParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) := by
        exact_mod_cast (col i).sumSqParts_toPartition
      dsimp only at h1; rw [hcast]; change 2 * _ = _ at h1 ⊢; rw [hsq] at h1; linarith
  have hsum : 2 * ∑ i : Fin k, (quadOrbitDim B (ρ.mon i) : ℤ) =
      (k : ℤ) * (r : ℤ) ^ 2
        - 2 * ∑ i : Fin k, (((col i).mParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - ∑ i : Fin k, (((col i).eParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - ∑ i : Fin k, (((col i).fParts.map (fun x : ℕ => x ^ 2)).sum : ℤ)
        - (ε : ℤ) * ((k : ℤ) * (r : ℤ)
          - ∑ i : Fin k, multisetAltSum (col i).eParts
          - ∑ i : Fin k, multisetAltSum (col i).fParts) := by
    rw [mul_sum]; simp_rw [horb]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  linear_combination 2 * hL + hsum - 2 * hG

/-- For $k = 3$ punctures, twice the Zariski tangent space dimension at an irreducible quadratic
representation equals `quadTotalDim ε col`. -/
theorem eq_Deltaquadratic {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep 3 B) (hirr : ρ.IsIrreducible) :
    2 * (finrank ℂ (quadCharVarTangentSpace ρ) : ℤ) =
      quadTotalDim ε
        (fun i : Fin 3 => quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) (ρ.mon i)) := by
  have hp := prop_2_5_simpson hB hsym ρ hirr
  set col := fun i : Fin 3 => quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) (ρ.mon i)
  have hsq : ∀ i : Fin 3, (sumSqParts (col i).toPartition : ℤ) =
      (((col i).eParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) +
        (((col i).fParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) +
        2 * (((col i).mParts.map (fun x : ℕ => x ^ 2)).sum : ℤ) :=
    fun i => by exact_mod_cast (col i).sumSqParts_toPartition
  dsimp only at hp
  rw [quadTotalDim_def, quadTotalBoxDim_def, quadTotalLinCorr_def, hsq 0, hsq 1, hsq 2]
  simp only [Fin.sum_univ_three] at hp
  linear_combination hp
end LemmaSimpson

/-! ### Part 4: Rank-1 Quadratic MC-Minimality, Numerical MC-Minimality, and Theorem 2.19 -/

section QuadMCMinimal
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A quadratic monodromy representation is rank-1 quadratic MC-minimal if its rank does not
decrease under middle convolution with any quadratic rank-1 convolution kernel ($\beta^T \neq 1$).
This formalizes the rank-1 slice of quadratic MC-minimality (general quadratic MC-minimality also
involves rank-2 compositions of two rank-1 middle convolutions; the character-variety rank bound
`thm_quadthm_charvar` uses numerical MC-minimality `IsNumericallyMCMinimalRep`). -/
def QuadMonodromyRep.IsRankOneQuadMCMinimal {B : LinearMap.BilinForm ℂ V}
    (ρ : QuadMonodromyRep k B) : Prop :=
  ∀ L : RankOneConvKernel k, L.IsQuadratic → L.βT ≠ 1 →
    finrank ℂ V ≤ finrank ℂ (MCSpace ρ.toMonodromyRep L)

/-- Characterization of `IsRankOneQuadMCMinimal` in terms of nonnegativity of rank-1
middle-convolution defects (via `finrank_middleConv`). -/
theorem QuadMonodromyRep.isRankOneQuadMCMinimal_iff_defect_nonneg {B : LinearMap.BilinForm ℂ V}
    (ρ : QuadMonodromyRep k B) :
    ρ.IsRankOneQuadMCMinimal ↔
      ∀ L : RankOneConvKernel k, L.IsQuadratic → L.βT ≠ 1 →
        0 ≤ ρ.toMonodromyRep.defect L.distinguishedEig := by
  refine ⟨fun h L hQ hT => ?_, fun h L hQ hT => ?_⟩
  · have hmc := finrank_middleConv ρ.toMonodromyRep L hT
    have hle : (finrank ℂ V : ℤ) ≤ (finrank ℂ (MCSpace ρ.toMonodromyRep L) : ℤ) :=
      Nat.cast_le.mpr (h L hQ hT)
    linarith
  · have hmc := finrank_middleConv ρ.toMonodromyRep L hT
    have hdef := h L hQ hT
    exact Nat.cast_le.mp (show (finrank ℂ V : ℤ) ≤ _ by linarith)

/-- A 3-puncture quadratic monodromy representation is numerically MC-minimal if $r > 2$ and its
canonical normalized quadratic columns satisfy Simpson's five numerical MC-minimality inequalities
(`IsNumericallyMCMinimal`). -/
def QuadMonodromyRep.IsNumericallyMCMinimalRep {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hrefl : B.IsRefl) (ρ : QuadMonodromyRep 3 B) : Prop :=
  IsNumericallyMCMinimal (finrank ℂ V)
    (fun i : Fin 3 => quadColumnOfIsometry hB hrefl (ρ.mon i))

theorem QuadMonodromyRep.isNumericallyMCMinimalRep_iff {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hrefl : B.IsRefl) (ρ : QuadMonodromyRep 3 B) :
    ρ.IsNumericallyMCMinimalRep hB hrefl ↔
      IsNumericallyMCMinimal (finrank ℂ V)
        (fun i : Fin 3 => quadColumnOfIsometry hB hrefl (ρ.mon i)) := Iff.rfl

/-- Conjugacy invariance of `IsNumericallyMCMinimalRep`. -/
theorem QuadMonodromyRep.isNumericallyMCMinimalRep_conj {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hrefl : B.IsRefl) (ρ : QuadMonodromyRep 3 B) (g : B.isometryGroup) :
    (ρ.conj g).IsNumericallyMCMinimalRep hB hrefl ↔ ρ.IsNumericallyMCMinimalRep hB hrefl := by
  simp only [QuadMonodromyRep.IsNumericallyMCMinimalRep, QuadMonodromyRep.conj_mon,
    quadColumnOfIsometry_conj]

/-- Quadratic character-variety rank bound: for $d \ge 2$, any irreducible numerically MC-minimal
quadratic representation on $\mathbb{P}^1 \setminus \{t_1, t_2, t_3\}$ whose relative character
variety has Zariski tangent space dimension $d$ satisfies $r \le 9 d + 54$. -/
theorem thm_quadthm_charvar {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    (ρ : QuadMonodromyRep 3 B) (hirr : ρ.IsIrreducible)
    (hmc : ρ.IsNumericallyMCMinimalRep hB (bilin_isRefl_of_epsSymm hsym))
    {d : ℕ} (hd : 2 ≤ d) (hdim : finrank ℂ (quadCharVarTangentSpace ρ) = d) :
    finrank ℂ V ≤ 9 * d + 54 := by
  have htot : quadTotalDim ε
      (fun i : Fin 3 => quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) (ρ.mon i)) =
      (2 * d : ℤ) := by
    rw [← eq_Deltaquadratic hB hsym ρ hirr, hdim]
  have h2r : 2 * finrank ℂ V ≤ 3 * (6 * d + 36) :=
    overlapping_rank_bound_of_nonOverlapping
      (fun r' c hc => (thm_quadthm_config hd c hc).1) ε hmc htot
  omega
end QuadMCMinimal

/-! ### Part 5: Intended-Domain Non-Vacuity Witness on $Sp(4)$ (Rank 4, Dimension $d = 4$) -/

section Witness

/-- Standard symplectic form $B(x, y) = x_0 y_2 - x_2 y_0 + x_1 y_3 - x_3 y_1$ on
$\mathbb{C}^4$. -/
def symplecticForm4 : LinearMap.BilinForm ℂ (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 2 - x 2 * y 0 + x 1 * y 3 - x 3 * y 1)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem symplecticForm4_symm (x y : Fin 4 → ℂ) :
    symplecticForm4 y x = ((-1 : ℤˣ) : ℂ) * symplecticForm4 x y := by
  simp [symplecticForm4]; ring

theorem symplecticForm4_nondegenerate : symplecticForm4.Nondegenerate := by
  have hsep : symplecticForm4.SeparatingLeft := fun x hx => funext fun j => by
    fin_cases j
    · simpa [symplecticForm4] using hx ![0, 0, 1, 0]
    · simpa [symplecticForm4] using hx ![0, 0, 0, 1]
    · simpa [symplecticForm4] using hx ![1, 0, 0, 0]
    · simpa [symplecticForm4] using hx ![0, 1, 0, 0]
  exact ⟨hsep, fun y hy => hsep y fun x => by rw [symplecticForm4_symm x y, hy x, mul_zero]⟩

private noncomputable abbrev sympRep4Diag : Fin 4 → ℂ := ![2, 3, (2 : ℂ)⁻¹, (3 : ℂ)⁻¹]

/-- Explicit irreducible symplectic ($Sp(4)$) 3-puncture monodromy triple on $\mathbb{C}^4$:
$g_0 = \mathrm{diag}(2, 3, 1/2, 1/3)$, $g_1(v_0, v_1, v_2, v_3) = (-v_3, v_0, v_1, v_2)$, and
$g_2 = (g_0 g_1)^{-1}$. -/
noncomputable def sympRep4 : QuadMonodromyRep 3 symplecticForm4 :=
  let e0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    ⟨⟨⟨fun v => ![2 * v 0, 3 * v 1, (2 : ℂ)⁻¹ * v 2, (3 : ℂ)⁻¹ * v 3],
        fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun v => ![(2 : ℂ)⁻¹ * v 0, (3 : ℂ)⁻¹ * v 1, 2 * v 2, 3 * v 3],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  let g0 : symplecticForm4.isometryGroup := ⟨e0, LinearMap.BilinForm.mem_isometryGroup_iff.mpr
    fun x y => by simp [symplecticForm4, e0]; ring⟩
  let e1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    ⟨⟨⟨fun v => ![-v 3, v 0, v 1, v 2],
        fun _ _ => funext fun i => by fin_cases i <;> simp; ring⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun v => ![v 1, v 2, v 3, -v 0],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  let g1 : symplecticForm4.isometryGroup := ⟨e1, LinearMap.BilinForm.mem_isometryGroup_iff.mpr
    fun x y => by simp [symplecticForm4, e1]; ring⟩
  ⟨![g0, g1, (g0 * g1)⁻¹], by simp [List.ofFn_succ]⟩

private theorem sympRep4_mon0_apply (v : Fin 4 → ℂ) (l : Fin 4) :
    (sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) v l = sympRep4Diag l * v l := by
  fin_cases l <;> simp [sympRep4, sympRep4Diag]

private theorem sympRep4_mon1_single (j : Fin 4) :
    (sympRep4.mon 1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (Pi.single j (1 : ℂ)) =
      (![(1 : ℂ), 1, 1, -1] j) • Pi.single (j + 1) 1 := by
  fin_cases j <;> ext l <;> fin_cases l <;> simp [sympRep4]

private theorem eq_zero_of_apply_single {X : Module.End ℂ (Fin 4 → ℂ)}
    (hbasis : ∀ j : Fin 4, X (Pi.single j 1) = 0) : X = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [show v = ∑ j : Fin 4, v j • Pi.single j (1 : ℂ) by ext l; simp [Pi.single_apply], map_sum]
  simp [hbasis]

private theorem sum_le_sum_map_sq (s : Multiset ℕ) : s.sum ≤ (s.map (· ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have : a ≤ a ^ 2 := by nlinarith
    omega

private theorem parts_eq_one_of_sumSqParts_eq {r : ℕ} (p : Nat.Partition r)
    (h : sumSqParts p = r) {x : ℕ} (hx : x ∈ p.parts) : x = 1 := by
  have hpos : 0 < x := p.parts_pos hx
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  have hle := sum_le_sum_map_sq s
  have h1 : x + s.sum = r := by rw [← Multiset.sum_cons, ← hs, p.parts_sum]
  have h2 : x ^ 2 + (s.map (· ^ 2)).sum = r := by
    rw [← h, sumSqParts_def, hs, Multiset.map_cons, Multiset.sum_cons]
  nlinarith

private theorem finrank_lieCentralizer_le_of_cyclic (g : symplecticForm4.isometryGroup)
    (c : Fin 4 → ℂ) (hc : ∀ j, c j ≠ 0)
    (hg : ∀ v : Fin 4 → ℂ, (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) v =
      ![c 3 * v 3, c 0 * v 0, c 1 * v 1, c 2 * v 2]) :
    finrank ℂ (isometryLieCentralizer symplecticForm4 g) ≤ 2 := by
  let proj12 : isometryLieCentralizer symplecticForm4 g →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun X k => ![X.1 (Pi.single 0 1) 1, X.1 (Pi.single 0 1) 2] k,
      fun _ _ => funext fun k => by fin_cases k <;> simp⟩,
      fun _ _ => funext fun k => by fin_cases k <;> simp⟩
  have hinj : Function.Injective proj12 := by
    rw [injective_iff_map_eq_zero]; intro X hX; apply Subtype.ext
    have hcomm := ((mem_isometryLieCentralizer_iff _ _ _).mp X.2).2
    have hskew := ((mem_isometryLieCentralizer_iff _ _ _).mp X.2).1
    have hstep : ∀ j : Fin 4,
        X.1 (Pi.single (j + 1) 1) = (c j)⁻¹ • (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
          (X.1 (Pi.single j 1)) := fun j => by
      have h1 : (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (X.1 (Pi.single j 1)) =
          X.1 ((g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (Pi.single j 1)) :=
        congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => f (Pi.single j 1)) hcomm
      have hgj : (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (Pi.single j 1) =
          c j • Pi.single (j + 1) (1 : ℂ) := by
        rw [hg]; ext l; fin_cases j <;> fin_cases l <;> simp
      rw [hgj, map_smul] at h1
      have h2 := congrArg (fun v : Fin 4 → ℂ => (c j)⁻¹ • v) h1.symm
      simpa [smul_smul, inv_mul_cancel₀ (hc j)] using h2
    have hx1 : X.1 (Pi.single 1 1) =
        (c 0)⁻¹ • (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (X.1 (Pi.single 0 1)) := hstep 0
    have hx2 : X.1 (Pi.single 2 1) =
        (c 1)⁻¹ • (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (X.1 (Pi.single 1 1)) := hstep 1
    have hx3 : X.1 (Pi.single 3 1) =
        (c 2)⁻¹ • (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (X.1 (Pi.single 2 1)) := hstep 2
    have h01 : X.1 (Pi.single 0 1) 1 = 0 := congrFun hX 0
    have h02 : X.1 (Pi.single 0 1) 2 = 0 := congrFun hX 1
    have h00 : X.1 (Pi.single 0 1) 0 = 0 := by
      have h := hskew (Pi.single 0 1) (Pi.single 2 1)
      rw [hx2, hx1] at h
      simp only [symplecticForm4, LinearMap.mk₂_apply, map_smul, hg, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      have h' : X.1 (Pi.single 0 1) 0 + (c 1)⁻¹ * (c 1 * ((c 0)⁻¹ * (c 0 *
          X.1 (Pi.single 0 1) 0))) = 0 := by linear_combination h
      rw [inv_mul_cancel_left₀ (hc 0), inv_mul_cancel_left₀ (hc 1)] at h'
      exact (mul_eq_zero.mp (by linear_combination h' :
        (2 : ℂ) * X.1 (Pi.single 0 1) 0 = 0)).resolve_left two_ne_zero
    have h03 : X.1 (Pi.single 0 1) 3 = 0 := by
      have h := hskew (Pi.single 0 1) (Pi.single 1 1)
      rw [hx1] at h
      simp only [symplecticForm4, LinearMap.mk₂_apply, hg, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      linear_combination -h + (c 0)⁻¹ * c 1 * h01
    have hvec0 : X.1 (Pi.single 0 1) = 0 := funext fun l => by fin_cases l <;> assumption
    exact eq_zero_of_apply_single fun j => by
      fin_cases j
      · exact hvec0
      · change X.1 (Pi.single 1 1) = 0; rw [hx1, hvec0, map_zero, smul_zero]
      · change X.1 (Pi.single 2 1) = 0; rw [hx2, hx1, hvec0, map_zero, smul_zero, map_zero,
          smul_zero]
      · change X.1 (Pi.single 3 1) = 0; rw [hx3, hx2, hx1, hvec0, map_zero, smul_zero, map_zero,
          smul_zero, map_zero, smul_zero]
  simpa [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj

private theorem sympRep4_isIrreducible : sympRep4.IsIrreducible := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥; · exact Or.inl hbot
  · right; rw [eq_top_iff]
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, v j ≠ 0 := by
      by_contra h; exact hv0 (funext fun l => Classical.not_not.mp fun hnl => h ⟨l, hnl⟩)
    have hshift : ∀ (c : ℂ) (w : Fin 4 → ℂ), w ∈ W →
        (sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) w - c • w ∈ W :=
      fun c w hw => W.sub_mem (hW 0 w hw) (W.smul_mem c hw)
    have hproj : ∀ (a b c : Fin 4),
        (fun l => (sympRep4Diag l - sympRep4Diag a) * (sympRep4Diag l - sympRep4Diag b) *
          (sympRep4Diag l - sympRep4Diag c) * v l) ∈ W := fun a b c => by
      convert hshift (sympRep4Diag a) _
        (hshift (sympRep4Diag b) _ (hshift (sympRep4Diag c) v hvW)) using 1
      ext l; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sympRep4_mon0_apply]; ring
    have hej : Pi.single j (1 : ℂ) ∈ W := by
      have hscale : ∀ (a b c : Fin 4), (∀ l : Fin 4, l ≠ j → l = a ∨ l = b ∨ l = c) →
          (sympRep4Diag j - sympRep4Diag a) * (sympRep4Diag j - sympRep4Diag b) *
            (sympRep4Diag j - sympRep4Diag c) ≠ 0 → Pi.single j (1 : ℂ) ∈ W :=
        fun a b c hcov hnz => by
          set s := (sympRep4Diag j - sympRep4Diag a) * (sympRep4Diag j - sympRep4Diag b) *
            (sympRep4Diag j - sympRep4Diag c)
          convert W.smul_mem (s * v j)⁻¹ (hproj a b c) using 1
          ext l; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hlj : l = j
          · subst hlj; simp only [↓reduceIte]; exact (inv_mul_cancel₀ (mul_ne_zero hnz hj)).symm
          · rcases hcov l hlj with rfl | rfl | rfl <;> simp [hlj]
      fin_cases j
      · exact hscale 1 2 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [sympRep4Diag])
      · exact hscale 0 2 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [sympRep4Diag])
      · exact hscale 0 1 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [sympRep4Diag])
      · exact hscale 0 1 2 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [sympRep4Diag])
    have hstep : ∀ m : Fin 4, Pi.single m (1 : ℂ) ∈ W → Pi.single (m + 1) (1 : ℂ) ∈ W :=
      fun m hm => by
        have h1 := hW 1 _ hm
        simp only [QuadMonodromyRep.toMonodromyRep_mon] at h1
        rw [sympRep4_mon1_single m] at h1
        have hnz : (![(1 : ℂ), 1, 1, -1] m) ≠ 0 := by fin_cases m <;> norm_num
        have h2 := W.smul_mem (![(1 : ℂ), 1, 1, -1] m)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h2
    have he1 : Pi.single (j + 1) (1 : ℂ) ∈ W := hstep j hej
    have he2 : Pi.single (j + 2) (1 : ℂ) ∈ W := by
      have h := hstep (j + 1) he1; rwa [add_assoc] at h
    have he3 : Pi.single (j + 3) (1 : ℂ) ∈ W := by
      have h := hstep (j + 2) he2; rwa [add_assoc] at h
    have hall : ∀ l : Fin 4, Pi.single l (1 : ℂ) ∈ W := fun l => by
      fin_cases j <;> fin_cases l <;> assumption
    intro u _
    rw [show u = ∑ l : Fin 4, u l • Pi.single l (1 : ℂ) by ext l; simp [Pi.single_apply]]
    exact W.sum_mem fun l _ => W.smul_mem _ (hall l)

private theorem sympRep4_finrank_lieCentralizer_le (i : Fin 3) :
    finrank ℂ (isometryLieCentralizer symplecticForm4 (sympRep4.mon i)) ≤ 2 := by
  fin_cases i
  · let proj01 : isometryLieCentralizer symplecticForm4 (sympRep4.mon 0) →ₗ[ℂ] (Fin 2 → ℂ) :=
      ⟨⟨fun X k => ![X.1 (Pi.single 0 1) 0, X.1 (Pi.single 1 1) 1] k,
        fun _ _ => funext fun k => by fin_cases k <;> simp⟩,
        fun _ _ => funext fun k => by fin_cases k <;> simp⟩
    have hinj : Function.Injective proj01 := by
      rw [injective_iff_map_eq_zero]; intro X hX; apply Subtype.ext
      have hcomm := ((mem_isometryLieCentralizer_iff _ _ _).mp X.2).2
      have hskew := ((mem_isometryLieCentralizer_iff _ _ _).mp X.2).1
      have hoff : ∀ j l : Fin 4, l ≠ j → X.1 (Pi.single j 1) l = 0 := fun j l hlj => by
        have h1 := congrFun (congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => f (Pi.single j 1))
            hcomm) l
        have hsingle : (sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (Pi.single j (1 : ℂ)) =
            sympRep4Diag j • Pi.single j (1 : ℂ) := funext fun m => by
          rw [sympRep4_mon0_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with h <;> simp [h]
        change (sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (X.1 (Pi.single j 1)) l =
          X.1 ((sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (Pi.single j 1)) l at h1
        rw [sympRep4_mon0_apply, hsingle, map_smul, Pi.smul_apply, smul_eq_mul] at h1
        have hne : sympRep4Diag l - sympRep4Diag j ≠ 0 := by
          fin_cases l <;> fin_cases j <;> simp_all [sympRep4Diag] <;> norm_num
        exact (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero]; exact h1)).resolve_left hne
      have hd0 : X.1 (Pi.single 0 1) 0 = 0 := congrFun hX 0
      have hd1 : X.1 (Pi.single 1 1) 1 = 0 := congrFun hX 1
      have hd2 : X.1 (Pi.single 2 1) 2 = 0 := by
        have h02 := hskew (Pi.single 0 1) (Pi.single 2 1)
        simp only [symplecticForm4, LinearMap.mk₂_apply, Pi.single_apply, Fin.reduceEq,
          ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero] at h02
        linear_combination h02 - hd0
      have hd3 : X.1 (Pi.single 3 1) 3 = 0 := by
        have h13 := hskew (Pi.single 1 1) (Pi.single 3 1)
        simp only [symplecticForm4, LinearMap.mk₂_apply, Pi.single_apply, Fin.reduceEq,
          ↓reduceIte, mul_one, mul_zero, sub_zero, zero_add] at h13
        linear_combination h13 - hd1
      exact eq_zero_of_apply_single fun j => funext fun l => by
        by_cases hlj : l = j; · subst hlj; fin_cases l <;> assumption
        · exact hoff j l hlj
    simpa [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  · exact finrank_lieCentralizer_le_of_cyclic (sympRep4.mon 1) ![1, 1, 1, -1]
      (fun j => by fin_cases j <;> norm_num) fun v => by ext l; fin_cases l <;> simp [sympRep4]
  · have hinv : isometryLieCentralizer symplecticForm4 (sympRep4.mon 2) =
        isometryLieCentralizer symplecticForm4 (sympRep4.mon 0 * sympRep4.mon 1) := by
      set G : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
        ((sympRep4.mon 0 * sympRep4.mon 1 : symplecticForm4.isometryGroup) :
          (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
      ext X; simp only [mem_isometryLieCentralizer_iff]; refine and_congr_right fun _ => ?_
      refine ⟨fun h => LinearMap.ext fun w => ?_, fun h => LinearMap.ext fun w => ?_⟩
      · have h1 := congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => G (f (G w))) h
        change G (G.symm (X (G w))) = G (X (G.symm (G w))) at h1
        rw [G.apply_symm_apply, G.symm_apply_apply] at h1; exact h1.symm
      · have h1 := congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => G.symm (f (G.symm w))) h
        change G.symm (G (X (G.symm w))) = G.symm (X (G (G.symm w))) at h1
        rw [G.apply_symm_apply, G.symm_apply_apply] at h1; exact h1.symm
    change finrank ℂ (isometryLieCentralizer symplecticForm4 (sympRep4.mon 2)) ≤ 2
    rw [hinv]
    exact finrank_lieCentralizer_le_of_cyclic (sympRep4.mon 0 * sympRep4.mon 1)
      ![3, (2 : ℂ)⁻¹, (3 : ℂ)⁻¹, -2] (fun j => by fin_cases j <;> norm_num)
      fun v => by ext l; fin_cases l <;> simp [sympRep4]

private theorem sympRep4_no_unital_eig (i : Fin 3) (a : ℂˣ) (ha : a ^ 2 = 1) :
    sympRep4.toMonodromyRep.eigDim i a = 0 := by
  have ha_val : (a : ℂ) = 1 ∨ (a : ℂ) = -1 :=
    sq_eq_one_iff.mp (by simpa using congrArg Units.val ha)
  have hker : LinearMap.ker
      ((sympRep4.toMonodromyRep.mon i : Module.End ℂ (Fin 4 → ℂ)) - (a : ℂ) • LinearMap.id) = ⊥ :=
    by
    rw [Submodule.eq_bot_iff]; intro v hv
    have h4_imp : ∀ (E : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (μ : ℂ),
        μ ^ 4 = 1 → E v = μ • v → (∀ u, E (E (E (E u))) = -u) → v = 0 :=
      fun E μ hμ4 hEv hE4 => by
        have hpow : -v = (μ ^ 4) • v := by
          simp only [← hE4 v, hEv, map_smul, smul_smul]; congr 1; ring
        rw [hμ4, one_smul] at hpow; ext l
        have hl : -(v l) = v l := by simpa [Pi.neg_apply] using congrFun hpow l
        exact (mul_eq_zero.mp (by linear_combination -hl : (2 : ℂ) * v l = 0)).resolve_left
          two_ne_zero
    fin_cases i
    · have hv' : (sympRep4.mon 0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) v = (a : ℂ) • v :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      ext l; have hl := congrFun hv' l
      rw [sympRep4_mon0_apply, Pi.smul_apply, smul_eq_mul] at hl
      have hne : sympRep4Diag l - (a : ℂ) ≠ 0 := by
        rcases ha_val with h1 | h1 <;> rw [h1] <;> fin_cases l <;> norm_num [sympRep4Diag]
      exact (mul_eq_zero.mp (by linear_combination hl :
        (sympRep4Diag l - (a : ℂ)) * v l = 0)).resolve_left hne
    · have hv' : (sympRep4.mon 1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) v = (a : ℂ) • v :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      exact h4_imp (sympRep4.mon 1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (a : ℂ)
        (by rcases ha_val with h1 | h1 <;> rw [h1] <;> norm_num) hv'
        fun u => by ext l; fin_cases l <;> simp [sympRep4]
    · set G : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
        ((sympRep4.mon 0 * sympRep4.mon 1 : symplecticForm4.isometryGroup) :
          (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
      have hv' : G.symm v = (a : ℂ) • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      have hGv : G v = ((a : ℂ)⁻¹) • v := by
        have h1 := congrArg G hv'; rw [G.apply_symm_apply, map_smul] at h1
        have h2 := congrArg (fun u : Fin 4 → ℂ => (a : ℂ)⁻¹ • u) h1.symm
        simpa [smul_smul, Units.ne_zero] using h2
      exact h4_imp G (a : ℂ)⁻¹
        (by rcases ha_val with h1 | h1 <;> rw [h1] <;> norm_num) hGv
        fun u => by ext l; fin_cases l <;> simp [G, sympRep4] <;> ring
  change finrank ℂ (LinearMap.ker
    ((sympRep4.toMonodromyRep.mon i : Module.End ℂ (Fin 4 → ℂ)) - (a : ℂ) • LinearMap.id)) = 0
  rw [hker, finrank_bot]

/-- **Joint intended-domain non-vacuity witness**: `sympRep4` is an irreducible rank-4 symplectic
($Sp(4)$, $\varepsilon = -1$) 3-puncture monodromy representation with $\dim \mathfrak{sp}(4) = 10$,
$\dim C_i = 8$, Zariski tangent space dimension $d = 4 \ge 2$, both `IsRankOneQuadMCMinimal` and
`IsNumericallyMCMinimalRep`, and rank $4 \le 9 \cdot 4 + 54$. -/
theorem sympRep4_witness :
    sympRep4.IsIrreducible ∧
    sympRep4.toMonodromyRep.PreservesEpsSymmForm (-1) symplecticForm4 ∧
    finrank ℂ (Fin 4 → ℂ) = 4 ∧
    finrank ℂ symplecticForm4.skewAdjointSubmodule = 10 ∧
    (∀ i : Fin 3, quadOrbitDim symplecticForm4 (sympRep4.mon i) = 8) ∧
    finrank ℂ (quadCharVarTangentSpace sympRep4) = 4 ∧
    2 ≤ finrank ℂ (quadCharVarTangentSpace sympRep4) ∧
    sympRep4.IsRankOneQuadMCMinimal ∧
    sympRep4.IsNumericallyMCMinimalRep symplecticForm4_nondegenerate
      (bilin_isRefl_of_epsSymm symplecticForm4_symm) ∧
    finrank ℂ (Fin 4 → ℂ) ≤ 9 * finrank ℂ (quadCharVarTangentSpace sympRep4) + 54 := by
  have hB := symplecticForm4_nondegenerate; have hsym := symplecticForm4_symm
  have hrefl := bilin_isRefl_of_epsSymm hsym; have hirr := sympRep4_isIrreducible
  have hpres := sympRep4.toMonodromyRep_preservesEpsSymmForm hB hsym
  have hfin4 : finrank ℂ (Fin 4 → ℂ) = 4 := finrank_fin_fun ℂ
  have hsp10 : finrank ℂ symplecticForm4.skewAdjointSubmodule = 10 := by
    have h := two_mul_finrank_skewAdjointSubmodule symplecticForm4 hB hsym
    rw [hfin4] at h; norm_num at h; omega
  have hsum_cent : ∀ i : Fin 3,
      sumSqParts (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).toPartition = 4 ∧
      finrank ℂ (isometryLieCentralizer symplecticForm4 (sympRep4.mon i)) = 2 := fun i => by
    have hge : finrank ℂ (Fin 4 → ℂ) ≤
        sumSqParts (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).toPartition := by
      have h1 := sum_le_sum_map_sq
        (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).toPartition.parts
      rwa [Nat.Partition.parts_sum, ← sumSqParts_def] at h1
    have hle := sympRep4_finrank_lieCentralizer_le i
    have h2 := two_mul_finrank_isometryLieCentralizer symplecticForm4 hB hsym (sympRep4.mon i)
    dsimp only at h2
    have he_nn : 0 ≤ multisetAltSum (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).eParts := by
      rw [multisetAltSum_def]; exact (listAltSum_nonneg_and_le_headD (Multiset.pairwise_sort _ _)).1
    have hf_nn : 0 ≤ multisetAltSum (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).fParts := by
      rw [multisetAltSum_def]; exact (listAltSum_nonneg_and_le_headD (Multiset.pairwise_sort _ _)).1
    norm_num at h2; omega
  have hsum4 : ∀ i : Fin 3,
      sumSqParts (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).toPartition = 4 :=
    fun i => (hsum_cent i).1
  have hcent2 : ∀ i : Fin 3,
      finrank ℂ (isometryLieCentralizer symplecticForm4 (sympRep4.mon i)) = 2 :=
    fun i => (hsum_cent i).2
  have horb8 : ∀ i : Fin 3, quadOrbitDim symplecticForm4 (sympRep4.mon i) = 8 := fun i => by
    rw [quadOrbitDim, hsp10, hcent2 i]
  have hdim4 : finrank ℂ (quadCharVarTangentSpace sympRep4) = 4 := by
    have h := finrank_quadCharVarTangentSpace_nat hB hsym sympRep4 hirr
    rw [Fin.sum_univ_three, hsp10] at h; simp only [horb8] at h; omega
  have hpart1 : ∀ (i : Fin 3) (x : ℕ),
      x ∈ (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).toPartition.parts → x = 1 :=
    fun i x hx => parts_eq_one_of_sumSqParts_eq _ ((hsum4 i).trans hfin4.symm) hx
  have hle1 : ∀ i : Fin 3,
      (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).e0 ≤ 1 ∧
      (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).e1 ≤ 1 ∧
      (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).f0 ≤ 1 ∧
      (quadColumnOfIsometry hB hrefl (sympRep4.mon i)).m0 ≤ 1 := fun i => by
    set col := quadColumnOfIsometry hB hrefl (sympRep4.mon i)
    have he : ∀ x ∈ col.eParts, x ≤ 1 := fun x hx =>
      (hpart1 i x (by
        rw [QuadColumn.toPartition_parts]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_add.mpr (Or.inl hx))))))).le
    have hf : ∀ x ∈ col.fParts, x ≤ 1 := fun x hx =>
      (hpart1 i x (by
        rw [QuadColumn.toPartition_parts]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))))).le
    have hm : ∀ x ∈ col.mParts, x ≤ 1 := fun x hx =>
      (hpart1 i x (by
        rw [QuadColumn.toPartition_parts]
        exact Multiset.mem_add.mpr (Or.inr hx))).le
    have he1 : col.e1 ≤ 1 := by
      rw [QuadColumn.e1_def, multisetSecondPart_def]
      cases hs : col.eParts.sort (· ≥ ·) with
      | nil => simp
      | cons a t =>
        cases t with
        | nil => simp
        | cons b u =>
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          exact he b ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; simp))
    exact ⟨by rw [QuadColumn.e0_def]; exact multisetMaxPart_le_iff.mpr he, he1,
      by rw [QuadColumn.f0_def]; exact multisetMaxPart_le_iff.mpr hf,
      by rw [QuadColumn.m0_def]; exact multisetMaxPart_le_iff.mpr hm⟩
  have hnum : sympRep4.IsNumericallyMCMinimalRep hB hrefl := by
    rw [QuadMonodromyRep.isNumericallyMCMinimalRep_iff, isNumericallyMCMinimal_iff]
    refine ⟨by omega, fun i => quadColumnOfIsometry_isNormalized hB hrefl (sympRep4.mon i),
      fun σ => ?_⟩
    have h0 := hle1 (σ 0); have h1 := hle1 (σ 1); have h2 := hle1 (σ 2); omega
  have hquadmc : sympRep4.IsRankOneQuadMCMinimal := by
    rw [QuadMonodromyRep.isRankOneQuadMCMinimal_iff_defect_nonneg]
    intro L hQ _
    have hH := (L.isQuadratic_iff.mp hQ).1
    change 0 ≤ ((3 : ℤ) - 2) * (finrank ℂ (Fin 4 → ℂ) : ℤ) -
      ∑ i : Fin 3, (sympRep4.toMonodromyRep.eigDim i (L.distinguishedEig i) : ℤ)
    rw [hfin4, Fin.sum_univ_three]
    have h0 : ∀ i : Fin 3, sympRep4.toMonodromyRep.eigDim i (L.distinguishedEig i) = 0 := fun i =>
      sympRep4_no_unital_eig i (L.distinguishedEig i) (by
        rw [RankOneConvKernel.distinguishedEig_def, inv_pow, hH i, inv_one])
    simp [h0]
  exact ⟨hirr, hpres, hfin4, hsp10, horb8, hdim4, by omega, hquadmc, hnum,
    thm_quadthm_charvar hB hsym sympRep4 hirr hnum (by omega) rfl⟩

end Witness

end Papers.arxiv_2602_16877
