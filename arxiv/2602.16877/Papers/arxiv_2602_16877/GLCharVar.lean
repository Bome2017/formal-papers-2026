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
public import Papers.arxiv_2602_16877.Defs
public import Papers.arxiv_2602_16877.EndCentralizer
public import Papers.arxiv_2602_16877.GLBound
public import Papers.arxiv_2602_16877.MiddleConv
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
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Trace.Nondegenerate

/-!
# General Linear Relative Character Varieties and Theorem 2.8

Formalizes Subsection 2.1 of `sec/2_minchar.tex` on canonical complex monodromy carriers:
$GL(V)$-conjugacy classes and orbit dimensions, relative representation spaces and character
varieties, the Zariski tangent space at an irreducible representation, Proposition 2.1 (Simpson
Proposition 2.11) from first principles via Schur's lemma and the trace pairing, the GL defect
and MC-minimality (Definition 2.3), the fitting-into-a-square lemma (Lemma 2.4), the bridge to
`GLConfig`, and Theorem 2.8 ($r \le 3 d$ for $d > 2$).

## Main declarations

* `MonodromyRep.conj`, `glConjClass`, `glOrbitDim`, `GLRelRepSpace`, `GLRelCharVar`,
  `glOrbitDim_eq_finrank_range_ad`, `glOrbitDim_eq_sub_sumSqParts`, `glOrbitDim_conj`,
  `glOrbitDim_ge_semisimple`.
* `glTangentMap`, `glInfinitesimalDeformations`, `glOrbitTangentSubmodule`,
  `glCharVarTangentSpace`, `prop_dimX`, `glCharVarTangentSpace_dim_conj`, `glCharVarTangentDim`.
* `glMaxPart`, `glMaxPart_eq_max_eigDim`, `glDefect`, `MonodromyRep.IsGLMCMinimal`,
  `lem_glrfitsquareproperty`, `glConfigOfMCMinimal`, `eq_dim_charvar`,
  `thm_GLrbound_charvarversion`.
* `irredRep4` and `irredRep4_witness`: rank-4 irreducible MC-minimal monodromy triple ($d = 6$).

## Source correspondence

* `sec/2_minchar.tex` (Subsection 2.1: Proposition 2.1 `prop_dimX`, Remark 2.2, `eq_delta`,
  Definition 2.3 `def_mcminimalgl`, Lemma 2.4 `lem_glrfitsquareproperty`, `eq_dim_charvar`,
  Theorem 2.8 `thm_GLrbound_charvarversion`).
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

open Finset Module

/-! ### Part 1: Conjugacy Classes, Orbit Dimension, and Relative Character Varieties -/

namespace MonodromyRep
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An irreducible monodromy representation acts on a nontrivial complex vector space. -/
theorem IsIrreducible.nontrivial {ρ : MonodromyRep k V} (hirr : ρ.IsIrreducible) : Nontrivial V :=
  hirr.1

/-- An invariant submodule of an irreducible monodromy representation is `⊥` or `⊤`. -/
theorem IsIrreducible.eq_bot_or_eq_top {ρ : MonodromyRep k V} (hirr : ρ.IsIrreducible)
    (W : Submodule ℂ V) (hW : ∀ i, ∀ v ∈ W, ρ.mon i v ∈ W) : W = ⊥ ∨ W = ⊤ := hirr.2 W hW

/-- Conjugation of a monodromy representation by $g \in GL(V)$:
$(g \cdot \rho)_i = g A_i g^{-1}$. -/
def conj (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) : MonodromyRep k V where
  mon i := g * ρ.mon i * g⁻¹
  prod_eq_one := by
    let φ : (V ≃ₗ[ℂ] V) →* (V ≃ₗ[ℂ] V) := MulAut.conj g
    rw [show List.ofFn (fun i => g * ρ.mon i * g⁻¹) = (List.ofFn ρ.mon).map φ by
      simp [List.map_ofFn, Function.comp_def, φ, MulAut.conj_apply],
      ← map_list_prod, ρ.prod_eq_one, map_one]

@[simp] theorem conj_mon (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) (i : Fin k) :
    (ρ.conj g).mon i = g * ρ.mon i * g⁻¹ := (rfl)
@[simp] theorem conj_one (ρ : MonodromyRep k V) : ρ.conj 1 = ρ := by ext i v; simp
@[simp] theorem conj_conj (ρ : MonodromyRep k V) (g h : V ≃ₗ[ℂ] V) :
    (ρ.conj g).conj h = ρ.conj (h * g) := by ext i v; rfl

/-- $GL(V)$-conjugation preserves irreducibility of monodromy representations. -/
theorem isIrreducible_conj (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) :
    (ρ.conj g).IsIrreducible ↔ ρ.IsIrreducible := by
  have himp : ∀ (σ : MonodromyRep k V) (e : V ≃ₗ[ℂ] V),
      σ.IsIrreducible → (σ.conj e).IsIrreducible := fun σ e ⟨hnt, hsub⟩ =>
    ⟨hnt, fun W hW => by
      have hinv : ∀ i, ∀ v ∈ W.comap e.toLinearMap, σ.mon i v ∈ W.comap e.toLinearMap :=
        fun i v hv => by
          have h1 : e (σ.mon i (e.symm (e v))) ∈ W := hW i (e v) hv
          rwa [e.symm_apply_apply] at h1
      rcases hsub (W.comap e.toLinearMap) hinv with hb | ht
      · left; rw [Submodule.eq_bot_iff]; intro w hw
        have h0 : e.symm w ∈ (⊥ : Submodule ℂ V) := hb ▸ (by simpa using hw)
        exact e.symm.map_eq_zero_iff.mp h0
      · right; rw [eq_top_iff]; intro w _
        have hmem : e.symm w ∈ W.comap e.toLinearMap := ht ▸ trivial; simpa using hmem⟩
  exact ⟨fun h => by simpa [conj_conj] using himp (ρ.conj g) g⁻¹ h, himp ρ g⟩
end MonodromyRep

section ConjClassBasic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The $GL(V)$-conjugacy class $\{g A g^{-1} \mid g \in GL(V)\}$ of $A \in GL(V)$. -/
def glConjClass (A : V ≃ₗ[ℂ] V) : Set (V ≃ₗ[ℂ] V) := {B | ∃ g : V ≃ₗ[ℂ] V, g * A * g⁻¹ = B}

@[simp] theorem mem_glConjClass_iff (A B : V ≃ₗ[ℂ] V) :
    B ∈ glConjClass A ↔ ∃ g : V ≃ₗ[ℂ] V, g * A * g⁻¹ = B := Iff.rfl
theorem mem_glConjClass_self (A : V ≃ₗ[ℂ] V) : A ∈ glConjClass A := ⟨1, by simp⟩
theorem glConjClass_conj (A g : V ≃ₗ[ℂ] V) : glConjClass (g * A * g⁻¹) = glConjClass A := by
  ext B; simp only [mem_glConjClass_iff]
  exact ⟨fun ⟨h, hB⟩ => ⟨h * g, by rw [← hB]; group⟩,
    fun ⟨h, hB⟩ => ⟨h * g⁻¹, by rw [← hB]; group⟩⟩

/-- Infinitesimal $GL(V)$-conjugation map $X \mapsto X - A X A^{-1}$ on
$\mathrm{End}_\mathbb{C}(V)$, whose image is the right-translated tangent space to $C_A$. -/
def glAdDiff (A : V ≃ₗ[ℂ] V) : Module.End ℂ (Module.End ℂ V) where
  toFun X := X - A.conj X
  map_add' X Y := by simp [map_add]; abel
  map_smul' c X := by simp [map_smul, smul_sub]

@[simp] theorem glAdDiff_apply (A : V ≃ₗ[ℂ] V) (X : Module.End ℂ V) :
    glAdDiff A X = X - A.conj X := (rfl)

/-- Right-translated tangent space $T_A C_A = \mathrm{im}(X \mapsto X - A X A^{-1})$. -/
def glOrbitTangent (A : V ≃ₗ[ℂ] V) : Submodule ℂ (Module.End ℂ V) := LinearMap.range (glAdDiff A)

/-- The kernel of `glAdDiff A` is the centralizer of `A` in $\mathrm{End}_\mathbb{C}(V)$. -/
theorem ker_glAdDiff_eq_centralizer (A : V ≃ₗ[ℂ] V) :
    LinearMap.ker (glAdDiff A) = (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}).toSubmodule := by
  ext X
  simp only [LinearMap.mem_ker, glAdDiff_apply, sub_eq_zero, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => LinearMap.ext fun v => ?_⟩
  · simpa [LinearEquiv.conj_apply] using (congrArg (fun f : Module.End ℂ V => f (A v)) h).symm
  · simpa [LinearEquiv.conj_apply] using (congrArg (fun f : Module.End ℂ V => f (A.symm v)) h).symm

private theorem coe_conj_eq_linearEquiv_conj (g A : V ≃ₗ[ℂ] V) :
    ((g * A * g⁻¹ : V ≃ₗ[ℂ] V) : Module.End ℂ V) = g.conj (A : Module.End ℂ V) := by ext v; rfl
private theorem conj_mul_apply (g h : V ≃ₗ[ℂ] V) (X : Module.End ℂ V) :
    (g * h).conj X = g.conj (h.conj X) := by ext v; rfl
private theorem conj_one_apply (X : Module.End ℂ V) : (1 : V ≃ₗ[ℂ] V).conj X = X := by ext v; rfl

/-- Relative representation space of irreducible monodromy representations with
$\rho(\gamma_i) \in C_i$. -/
def GLRelRepSpace {k : ℕ} (C : Fin k → Set (V ≃ₗ[ℂ] V)) : Set (MonodromyRep k V) :=
  {ρ | ρ.IsIrreducible ∧ ∀ i : Fin k, ρ.mon i ∈ C i}

/-- $GL(V)$-conjugation equivalence relation on `GLRelRepSpace C`. -/
def glRelRepSetoid {k : ℕ} (C : Fin k → Set (V ≃ₗ[ℂ] V)) : Setoid (GLRelRepSpace C) where
  r ρ₁ ρ₂ := ∃ g : V ≃ₗ[ℂ] V, ρ₁.1.conj g = ρ₂.1
  iseqv :=
    ⟨fun ρ => ⟨1, ρ.1.conj_one⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, MonodromyRep.conj_conj, inv_mul_cancel,
       MonodromyRep.conj_one]⟩,
     fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [← MonodromyRep.conj_conj, hg, hh]⟩⟩

/-- General linear relative character variety $\mathscr{X}^{\mathrm{irred}}(r, C_1, \dots, C_k)$
as the $GL(V)$-conjugation quotient of `GLRelRepSpace C`. -/
def GLRelCharVar {k : ℕ} (C : Fin k → Set (V ≃ₗ[ℂ] V)) : Type _ := Quotient (glRelRepSetoid C)
end ConjClassBasic

section OrbitDim
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Dimension of the $GL(V)$-conjugacy class of $A$: $\dim C_A = r^2 - \dim Z(A)$. -/
noncomputable def glOrbitDim (A : V ≃ₗ[ℂ] V) : ℕ :=
  (finrank ℂ V) ^ 2 - finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)})

private theorem finrank_glOrbitTangent_add_centralizer (A : V ≃ₗ[ℂ] V) :
    finrank ℂ (glOrbitTangent A) +
      finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}) = (finrank ℂ V) ^ 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (glAdDiff A)
  rw [ker_glAdDiff_eq_centralizer, finrank_linearMap, ← sq] at h; exact h

/-- The centralizer dimension is at most $r^2$. -/
theorem finrank_centralizer_le_sq (A : V ≃ₗ[ℂ] V) :
    finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}) ≤ (finrank ℂ V) ^ 2 := by
  have h := finrank_glOrbitTangent_add_centralizer A; omega

/-- The orbit dimension equals the dimension of the tangent space `glOrbitTangent A`. -/
theorem glOrbitDim_eq_finrank_range_ad (A : V ≃ₗ[ℂ] V) :
    glOrbitDim A = finrank ℂ (glOrbitTangent A) := by
  have h := finrank_glOrbitTangent_add_centralizer A; rw [glOrbitDim]; omega

/-- Additive identity $\dim C_A + \dim Z(A) = r^2$. -/
theorem glOrbitDim_add_finrank_centralizer (A : V ≃ₗ[ℂ] V) :
    glOrbitDim A + finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}) =
      (finrank ℂ V) ^ 2 := by rw [glOrbitDim, Nat.sub_add_cancel (finrank_centralizer_le_sq A)]

/-- Conjugacy class dimension in terms of the dual Jordan partition:
$\dim C_A = r^2 - \sum (\lambda^j)^2$. -/
theorem glOrbitDim_eq_sub_sumSqParts (A : V ≃ₗ[ℂ] V) :
    glOrbitDim A = (finrank ℂ V) ^ 2 - sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) :=
  by rw [glOrbitDim, finrank_centralizer_eq_sumSqParts_endDualJordanPartition]

/-- Additive identity $\dim C_A + \sum (\lambda^j)^2 = r^2$. -/
theorem glOrbitDim_add_sumSqParts (A : V ≃ₗ[ℂ] V) :
    glOrbitDim A + sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) = (finrank ℂ V) ^ 2 :=
  by rw [← finrank_centralizer_eq_sumSqParts_endDualJordanPartition,
    glOrbitDim_add_finrank_centralizer]

/-- Conjugacy invariance of `glOrbitDim`. -/
theorem glOrbitDim_conj (A g : V ≃ₗ[ℂ] V) : glOrbitDim (g * A * g⁻¹) = glOrbitDim A := by
  rw [glOrbitDim_eq_sub_sumSqParts, glOrbitDim_eq_sub_sumSqParts,
    coe_conj_eq_linearEquiv_conj, endDualJordanPartition_conj]

/-- Remark (`sec/2_minchar.tex:35-37`): for any $A \in GL(V)$ (possibly non-semisimple),
$\dim C_A \ge r^2 - \sum_\mu (\dim V_\mu)^2$. -/
theorem glOrbitDim_ge_semisimple (A : V ≃ₗ[ℂ] V) :
    (finrank ℂ V) ^ 2 - ∑ μ ∈ eigFinset (A : Module.End ℂ V),
      (finrank ℂ (Module.End.maxGenEigenspace (A : Module.End ℂ V) μ)) ^ 2 ≤ glOrbitDim A := by
  rw [glOrbitDim_eq_sub_sumSqParts]
  exact Nat.sub_le_sub_left
    (sumSqParts_endDualJordanPartition_le_sum_sq_genEigenspace (A : Module.End ℂ V)) _

/-- Equality in `glOrbitDim_ge_semisimple` holds whenever $A$ is semisimple. -/
theorem glOrbitDim_eq_semisimple (A : V ≃ₗ[ℂ] V)
    (hss : ∀ μ ∈ eigFinset (A : Module.End ℂ V), nilpotentPartOnMaxGen (A : Module.End ℂ V) μ = 0) :
    glOrbitDim A = (finrank ℂ V) ^ 2 - ∑ μ ∈ eigFinset (A : Module.End ℂ V),
      (finrank ℂ (Module.End.maxGenEigenspace (A : Module.End ℂ V) μ)) ^ 2 := by
  rw [glOrbitDim_eq_sub_sumSqParts,
    sumSqParts_endDualJordanPartition_eq_sum_sq_genEigenspace_of_semisimple _ hss]

/-- Every $GL(V)$-conjugacy class has even dimension. -/
theorem even_glOrbitDim (A : V ≃ₗ[ℂ] V) : Even (glOrbitDim A) := by
  have hadd := glOrbitDim_add_sumSqParts A
  have hmod := sumSqParts_mod_two (endDualJordanPartition (A : Module.End ℂ V))
  have hr2 : (finrank ℂ V) ^ 2 % 2 = finrank ℂ V % 2 := by
    rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one (finrank ℂ V) with h | h <;> simp [h]
  rw [Nat.even_iff]; omega
end OrbitDim

/-! ### Part 2: Zariski Tangent Space and Proposition 2.1 (`prop_dimX`) -/

section TangentSpace
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Prefix product $P_m = A_0 \cdots A_{m-1} \in GL(V)$ of a monodromy representation. -/
def prefixProd (ρ : MonodromyRep k V) (m : ℕ) : V ≃ₗ[ℂ] V := ((List.ofFn ρ.mon).take m).prod

theorem prefixProd_zero (ρ : MonodromyRep k V) : prefixProd ρ 0 = 1 := by simp [prefixProd]
theorem prefixProd_length (ρ : MonodromyRep k V) : prefixProd ρ k = 1 := by
  rw [prefixProd, List.take_of_length_le (by simp), ρ.prod_eq_one]
theorem prefixProd_succ (ρ : MonodromyRep k V) (i : Fin k) :
    prefixProd ρ (i.1 + 1) = prefixProd ρ i.1 * ρ.mon i := by
  have hlt : i.1 < (List.ofFn ρ.mon).length := by simp
  rw [prefixProd, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.prod_append, List.prod_singleton, List.getElem_ofFn]; rfl
theorem prefixProd_conj (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) (m : ℕ) :
    prefixProd (ρ.conj g) m = g * prefixProd ρ m * g⁻¹ := by
  let φ : (V ≃ₗ[ℂ] V) →* (V ≃ₗ[ℂ] V) := MulAut.conj g
  change ((List.ofFn (fun i => φ (ρ.mon i))).take m).prod = φ (prefixProd ρ m)
  rw [show List.ofFn (fun i => φ (ρ.mon i)) = (List.ofFn ρ.mon).map φ by
    simp [List.map_ofFn, Function.comp_def], ← List.map_take, ← map_list_prod]; rfl

/-- Product-relation differential $d\mu : \prod_i T_{A_i} C_i \to \mathrm{End}_\mathbb{C}(V)$,
$(Y_0, \dots, Y_{k-1}) \mapsto \sum_i P_i Y_i P_i^{-1}$. -/
def glTangentMap (ρ : MonodromyRep k V) :
    (∀ i : Fin k, glOrbitTangent (ρ.mon i)) →ₗ[ℂ] Module.End ℂ V where
  toFun Y := ∑ i : Fin k, (prefixProd ρ i.1).conj (Y i : Module.End ℂ V)
  map_add' _ _ := by simp only [Pi.add_apply, Submodule.coe_add, map_add, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply,
    smul_sum]

/-- Infinitesimal $GL(V)$-conjugation differential
$\delta : \mathrm{End}_\mathbb{C}(V) \to \prod_i T_{A_i} C_i$,
$X \mapsto (i \mapsto X - A_i X A_i^{-1})$. -/
def glOrbitMap (ρ : MonodromyRep k V) :
    Module.End ℂ V →ₗ[ℂ] (∀ i : Fin k, glOrbitTangent (ρ.mon i)) :=
  LinearMap.pi fun i => LinearMap.rangeRestrict (glAdDiff (ρ.mon i))

private theorem telescoping_fin_sum {M : Type*} [AddCommGroup M] (k : ℕ) (f : ℕ → M) :
    ∑ i : Fin k, (f i.1 - f (i.1 + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; abel

/-- The composition $d\mu \circ \delta$ vanishes identically by telescoping. -/
theorem glTangentMap_comp_glOrbitMap (ρ : MonodromyRep k V) :
    glTangentMap ρ ∘ₗ glOrbitMap ρ = 0 := by
  refine LinearMap.ext fun X => ?_
  change ∑ i : Fin k, (prefixProd ρ i.1).conj (X - (ρ.mon i).conj X) = 0
  have hterm : ∀ i : Fin k, (prefixProd ρ i.1).conj (X - (ρ.mon i).conj X) =
      (prefixProd ρ i.1).conj X - (prefixProd ρ (i.1 + 1)).conj X := fun i => by
    rw [map_sub, prefixProd_succ, conj_mul_apply]
  simp_rw [hterm]
  rw [telescoping_fin_sum k (fun m => (prefixProd ρ m).conj X),
    prefixProd_zero, prefixProd_length, sub_self]

/-- Infinitesimal deformation space $\ker(d\mu) \subseteq \prod_i T_{A_i} C_i$. -/
def glInfinitesimalDeformations (ρ : MonodromyRep k V) :
    Submodule ℂ (∀ i : Fin k, glOrbitTangent (ρ.mon i)) := LinearMap.ker (glTangentMap ρ)

/-- The image of $\delta$ sits inside `glInfinitesimalDeformations ρ`. -/
theorem range_glOrbitMap_le_infinitesimalDeformations (ρ : MonodromyRep k V) :
    LinearMap.range (glOrbitMap ρ) ≤ glInfinitesimalDeformations ρ := by
  rintro _ ⟨X, rfl⟩; exact congrArg (fun f => f X) (glTangentMap_comp_glOrbitMap ρ)

/-- The infinitesimal $GL(V)$-orbit submodule inside `glInfinitesimalDeformations ρ`. -/
def glOrbitTangentSubmodule (ρ : MonodromyRep k V) :
    Submodule ℂ (glInfinitesimalDeformations ρ) :=
  (LinearMap.range (glOrbitMap ρ)).comap (glInfinitesimalDeformations ρ).subtype

/-- Zariski tangent space
$T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \ker(d\mu) / \mathrm{im}(\delta)$
to the general linear relative character variety at $\rho$. -/
abbrev glCharVarTangentSpace (ρ : MonodromyRep k V) : Type _ :=
  glInfinitesimalDeformations ρ ⧸ glOrbitTangentSubmodule ρ

/-- $GL(V)$-conjugation induces a linear equivalence between Zariski tangent spaces. -/
def glCharVarTangentSpaceEquivConj (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) :
    glCharVarTangentSpace ρ ≃ₗ[ℂ] glCharVarTangentSpace (ρ.conj g) := by
  have hconj_ad : ∀ (A : V ≃ₗ[ℂ] V) (X : Module.End ℂ V),
      g.conj (glAdDiff A X) = glAdDiff (g * A * g⁻¹) (g.conj X) := fun A X => by
    simp only [glAdDiff_apply, map_sub, ← conj_mul_apply]
    congr 1; rw [show g * A * g⁻¹ * g = g * A by group]
  let e_i : ∀ i : Fin k, glOrbitTangent (ρ.mon i) ≃ₗ[ℂ] glOrbitTangent ((ρ.conj g).mon i) :=
    fun i =>
    { toFun := fun ⟨Y, hY⟩ => ⟨g.conj Y, by
        obtain ⟨X, rfl⟩ := hY; exact ⟨g.conj X, (hconj_ad (ρ.mon i) X).symm⟩⟩
      invFun := fun ⟨Y, hY⟩ => ⟨g⁻¹.conj Y, by
        obtain ⟨X, rfl⟩ := hY; refine ⟨g⁻¹.conj X, ?_⟩
        have h1 := congrArg g⁻¹.conj (hconj_ad (ρ.mon i) (g⁻¹.conj X))
        simp only [← conj_mul_apply, inv_mul_cancel, mul_inv_cancel, conj_one_apply] at h1
        exact h1⟩
      map_add' := fun _ _ => Subtype.ext (map_add g.conj _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul g.conj c _)
      left_inv := fun ⟨Y, _⟩ => Subtype.ext (by
        change g⁻¹.conj (g.conj Y) = Y; rw [← conj_mul_apply, inv_mul_cancel, conj_one_apply])
      right_inv := fun ⟨Y, _⟩ => Subtype.ext (by
        change g.conj (g⁻¹.conj Y) = Y; rw [← conj_mul_apply, mul_inv_cancel, conj_one_apply]) }
  let E := LinearEquiv.piCongrRight e_i
  have hE_diff : ∀ Y, glTangentMap (ρ.conj g) (E Y) = g.conj (glTangentMap ρ Y) := fun Y => by
    simp only [glTangentMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, E,
      LinearEquiv.piCongrRight_apply, e_i]
    refine sum_congr rfl fun i _ => ?_
    change (prefixProd (ρ.conj g) i.1).conj (g.conj (Y i : Module.End ℂ V)) =
      g.conj ((prefixProd ρ i.1).conj (Y i : Module.End ℂ V))
    rw [prefixProd_conj, ← conj_mul_apply, ← conj_mul_apply]; congr 1; group
  have hE_orb : ∀ X, E (glOrbitMap ρ X) = glOrbitMap (ρ.conj g) (g.conj X) := fun X => by
    ext i v; change g.conj (glAdDiff (ρ.mon i) X) v = glAdDiff (g * ρ.mon i * g⁻¹) (g.conj X) v
    rw [hconj_ad]
  let Einf : glInfinitesimalDeformations ρ ≃ₗ[ℂ] glInfinitesimalDeformations (ρ.conj g) :=
    { toFun := fun ⟨Y, hY⟩ => ⟨E Y, by
        rw [glInfinitesimalDeformations, LinearMap.mem_ker, hE_diff,
          LinearMap.mem_ker.mp hY, map_zero]⟩
      invFun := fun ⟨Y, hY⟩ => ⟨E.symm Y, by
        rw [glInfinitesimalDeformations, LinearMap.mem_ker]
        exact g.conj.map_eq_zero_iff.mp (by rw [← hE_diff, E.apply_symm_apply]; exact hY)⟩
      map_add' := fun _ _ => Subtype.ext (map_add E _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul E c _)
      left_inv := fun ⟨Y, _⟩ => Subtype.ext (E.symm_apply_apply Y)
      right_inv := fun ⟨Y, _⟩ => Subtype.ext (E.apply_symm_apply Y) }
  refine Submodule.Quotient.equiv (glOrbitTangentSubmodule ρ)
    (glOrbitTangentSubmodule (ρ.conj g)) Einf ?_
  ext ⟨Y, hY⟩
  simp only [Submodule.mem_map, glOrbitTangentSubmodule, Submodule.mem_comap,
    Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨Y₀, _⟩, ⟨X, hX⟩, hEq⟩
    have hEY : E Y₀ = Y := congrArg Subtype.val hEq
    exact ⟨g.conj X, by rw [← hE_orb, hX, hEY]⟩
  · rintro ⟨X, hX⟩
    refine ⟨Einf.symm ⟨Y, hY⟩, ⟨g⁻¹.conj X, E.injective (by
      change E (glOrbitMap ρ (g⁻¹.conj X)) = E (E.symm Y)
      rw [hE_orb, E.apply_symm_apply, ← conj_mul_apply, mul_inv_cancel, conj_one_apply, hX])⟩,
      Einf.apply_symm_apply ⟨Y, hY⟩⟩

/-- $GL(V)$-conjugation preserves the Zariski tangent space dimension. -/
theorem glCharVarTangentSpace_dim_conj (ρ : MonodromyRep k V) (g : V ≃ₗ[ℂ] V) :
    finrank ℂ (glCharVarTangentSpace (ρ.conj g)) = finrank ℂ (glCharVarTangentSpace ρ) :=
  (glCharVarTangentSpaceEquivConj ρ g).finrank_eq.symm

/-- Zariski tangent space dimension descended to the quotient character variety `GLRelCharVar C`. -/
noncomputable def glCharVarTangentDim {C : Fin k → Set (V ≃ₗ[ℂ] V)} : GLRelCharVar C → ℕ :=
  Quotient.lift (fun ρ : GLRelRepSpace C => finrank ℂ (glCharVarTangentSpace ρ.1))
    fun _ _ ⟨g, hg⟩ => by rw [← hg, glCharVarTangentSpace_dim_conj]
end TangentSpace

section PropDimX
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Schur's lemma** for an irreducible complex monodromy representation: any endomorphism
commuting with every local monodromy is a complex scalar multiple of the identity. -/
theorem schur_of_isIrreducible (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible)
    {Z : Module.End ℂ V}
    (hZ : ∀ i : Fin k, (ρ.mon i : Module.End ℂ V) * Z = Z * (ρ.mon i : Module.End ℂ V)) :
    ∃ c : ℂ, Z = c • (1 : Module.End ℂ V) := by
  have : Nontrivial V := hirr.nontrivial
  obtain ⟨c, hc⟩ := Z.exists_eigenvalue
  have hinv : ∀ i : Fin k, ∀ v ∈ Z.eigenspace c, ρ.mon i v ∈ Z.eigenspace c := fun i v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm : ρ.mon i (Z v) = Z (ρ.mon i v) := congrArg (fun f : Module.End ℂ V => f v) (hZ i)
    rw [← hcomm, hv, map_smul]
  have htop : Z.eigenspace c = ⊤ := (hirr.eq_bot_or_eq_top (Z.eigenspace c) hinv).resolve_left hc
  exact ⟨c, LinearMap.ext fun v => Module.End.mem_eigenspace_iff.mp (htop ▸ trivial)⟩

/-- For an irreducible representation, $\ker(\delta) = \mathbb{C} \cdot \mathrm{id}_V$. -/
theorem ker_glOrbitMap_eq_span_one (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    LinearMap.ker (glOrbitMap ρ) = ℂ ∙ (1 : Module.End ℂ V) := by
  ext Z; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hZ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := schur_of_isIrreducible ρ hirr fun i => by
      have hi : glAdDiff (ρ.mon i) Z = 0 := congrArg Subtype.val (congrFun hZ i)
      have hmem : Z ∈ (Subalgebra.centralizer ℂ {(ρ.mon i : Module.End ℂ V)}).toSubmodule :=
        ker_glAdDiff_eq_centralizer (ρ.mon i) ▸ hi
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff] at hmem; exact hmem _ rfl
    exact ⟨c, rfl⟩
  · subst hc; ext i v
    change (c • (1 : Module.End ℂ V) - (ρ.mon i).conj (c • (1 : Module.End ℂ V))) v = 0
    simp [LinearEquiv.conj_apply]

/-- Rank of the infinitesimal $GL(V)$-conjugation differential for an irreducible representation:
$\dim \mathrm{im}(\delta) + 1 = r^2$. -/
theorem finrank_glOrbitTangentSubmodule (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    finrank ℂ (glOrbitTangentSubmodule ρ) + 1 = (finrank ℂ V) ^ 2 := by
  have : Nontrivial V := hirr.nontrivial
  have h1ne : (1 : Module.End ℂ V) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using congrArg (fun f : Module.End ℂ V => f v) h)
  have hker : finrank ℂ (LinearMap.ker (glOrbitMap ρ)) = 1 := by
    rw [ker_glOrbitMap_eq_span_one ρ hirr, finrank_span_singleton h1ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (glOrbitMap ρ)
  rw [hker, finrank_linearMap, ← sq] at hrn
  have hmap : (glOrbitTangentSubmodule ρ).map (glInfinitesimalDeformations ρ).subtype =
      LinearMap.range (glOrbitMap ρ) :=
    Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]; exact range_glOrbitMap_le_infinitesimalDeformations ρ)
  rw [show finrank ℂ (glOrbitTangentSubmodule ρ) = finrank ℂ (LinearMap.range (glOrbitMap ρ)) by
    rw [← hmap, Submodule.finrank_map_subtype_eq]]
  exact hrn

private theorem trace_conj (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    LinearMap.trace ℂ V (e.conj f) = LinearMap.trace ℂ V f := by
  have h : e.conj f = (e.toLinearMap ∘ₗ f) ∘ₗ e.symm.toLinearMap := by ext v; rfl
  rw [h, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext v; simp, LinearMap.id_comp]

private theorem trace_mul_conj (e : V ≃ₗ[ℂ] V) (Z f : Module.End ℂ V) :
    LinearMap.trace ℂ V (Z * e.conj f) = LinearMap.trace ℂ V (e⁻¹.conj Z * f) := by
  have h1 : Z * e.conj f = (Z ∘ₗ e.toLinearMap ∘ₗ f) ∘ₗ e.symm.toLinearMap := by ext v; rfl
  have h2 : e⁻¹.conj Z * f = e.symm.toLinearMap ∘ₗ (Z ∘ₗ e.toLinearMap ∘ₗ f) := by ext v; rfl
  rw [h1, LinearMap.trace_comp_comm', h2]

private theorem finrank_ker_trace_add_one [Nontrivial V] :
    finrank ℂ (LinearMap.ker (LinearMap.trace ℂ V)) + 1 = (finrank ℂ V) ^ 2 := by
  have htr_top : LinearMap.range (LinearMap.trace ℂ V) = ⊤ := by
    rw [eq_top_iff]; intro c _
    have hr : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne'
    exact ⟨(c / (finrank ℂ V : ℂ)) • (1 : Module.End ℂ V), by
      rw [map_smul, LinearMap.trace_one, smul_eq_mul, div_mul_cancel₀ c hr]⟩
  have htr_rn := LinearMap.finrank_range_add_finrank_ker (LinearMap.trace ℂ V)
  rw [htr_top, finrank_top, finrank_self, finrank_linearMap, ← sq] at htr_rn; omega

/-- The image of the product-relation differential $d\mu$ at an irreducible representation equals
the traceless endomorphisms $\mathfrak{sl}(V) = \ker(\mathrm{tr})$. -/
theorem range_glTangentMap_eq_ker_trace (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    LinearMap.range (glTangentMap ρ) = LinearMap.ker (LinearMap.trace ℂ V) := by
  have : Nontrivial V := hirr.nontrivial
  set R := LinearMap.range (glTangentMap ρ)
  have hR_le : R ≤ LinearMap.ker (LinearMap.trace ℂ V) := by
    rintro _ ⟨Y, rfl⟩
    rw [LinearMap.mem_ker]
    change LinearMap.trace ℂ V (∑ i : Fin k, (prefixProd ρ i.1).conj (Y i : Module.End ℂ V)) = 0
    rw [map_sum]; refine sum_eq_zero fun i _ => ?_
    rw [trace_conj]; obtain ⟨X, hX⟩ := (Y i).2
    rw [← hX, glAdDiff_apply, map_sub, trace_conj, sub_self]
  let res : Module.End ℂ V →ₗ[ℂ] Dual ℂ R :=
    ⟨⟨fun Z => ⟨⟨fun U => LinearMap.trace ℂ V (Z * U.1), fun _ _ => by simp [mul_add]⟩,
      fun _ _ => by simp⟩, fun _ _ => by ext U; simp [add_mul]⟩, fun _ _ => by ext U; simp⟩
  have hker_res : LinearMap.ker res ≤ ℂ ∙ (1 : Module.End ℂ V) := by
    intro Z hZ; rw [LinearMap.mem_ker] at hZ
    have horth : ∀ i : Fin k, ∀ X : Module.End ℂ V,
        LinearMap.trace ℂ V (Z * (prefixProd ρ i.1).conj (glAdDiff (ρ.mon i) X)) = 0 := fun i X =>
      by
        let Y : ∀ j : Fin k, glOrbitTangent (ρ.mon j) := Pi.single i ⟨glAdDiff (ρ.mon i) X, X, rfl⟩
        have hU : glTangentMap ρ Y = (prefixProd ρ i.1).conj (glAdDiff (ρ.mon i) X) := by
          change ∑ j : Fin k, (prefixProd ρ j.1).conj (Y j : Module.End ℂ V) = _
          rw [Fintype.sum_eq_single i]
          · simp [Y]
          · intro j hji; simp [Y, Pi.single_eq_of_ne hji]
        simpa [res, hU] using congrArg (fun f : Dual ℂ R => f ⟨glTangentMap ρ Y, Y, rfl⟩) hZ
    have hstep : ∀ i : Fin k,
        (ρ.mon i)⁻¹.conj ((prefixProd ρ i.1)⁻¹.conj Z) = (prefixProd ρ i.1)⁻¹.conj Z := fun i => by
      set W := (prefixProd ρ i.1)⁻¹.conj Z
      have hall : ∀ X : Module.End ℂ V,
          LinearMap.trace ℂ V ((W - (ρ.mon i)⁻¹.conj W) * X) = 0 := fun X => by
        have h0 := horth i X
        rw [trace_mul_conj, glAdDiff_apply, mul_sub, map_sub, trace_mul_conj] at h0
        simpa [W, sub_mul, map_sub] using h0
      exact (sub_eq_zero.mp (LinearMap.forall_trace_mul_eq_zero_iff.mp hall)).symm
    have hconst : ∀ m ≤ k, (prefixProd ρ m)⁻¹.conj Z = Z := fun m hm => by
      induction m with
      | zero => rw [prefixProd_zero, inv_one, conj_one_apply]
      | succ m ih =>
        have hlt : m < k := by omega
        rw [prefixProd_succ ρ ⟨m, hlt⟩, mul_inv_rev, conj_mul_apply]
        exact (hstep ⟨m, hlt⟩).trans (ih (by omega))
    have hcomm : ∀ i : Fin k,
        (ρ.mon i : Module.End ℂ V) * Z = Z * (ρ.mon i : Module.End ℂ V) := fun i => by
      have hi := hstep i; rw [hconst i.1 i.2.le] at hi
      refine LinearMap.ext fun v => ?_
      have hv : ρ.mon i ((ρ.mon i).symm (Z (ρ.mon i v))) = ρ.mon i (Z v) :=
        congrArg (fun f : Module.End ℂ V => ρ.mon i (f v)) hi
      rw [LinearEquiv.apply_symm_apply] at hv; exact hv.symm
    obtain ⟨c, rfl⟩ := schur_of_isIrreducible ρ hirr hcomm
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have h1ne : (1 : Module.End ℂ V) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using congrArg (fun f : Module.End ℂ V => f v) h)
  have hker_le : finrank ℂ (LinearMap.ker res) ≤ 1 :=
    (Submodule.finrank_mono hker_res).trans_eq (finrank_span_singleton h1ne)
  have hres_rn := LinearMap.finrank_range_add_finrank_ker res
  rw [finrank_linearMap, ← sq] at hres_rn
  have hrange_res_le : finrank ℂ (LinearMap.range res) ≤ finrank ℂ R :=
    (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
  have hker_tr : finrank ℂ (LinearMap.ker (LinearMap.trace ℂ V)) + 1 = (finrank ℂ V) ^ 2 :=
    finrank_ker_trace_add_one
  have hR_le_dim : finrank ℂ R ≤ finrank ℂ (LinearMap.ker (LinearMap.trace ℂ V)) :=
    Submodule.finrank_mono hR_le
  exact Submodule.eq_of_le_of_finrank_eq hR_le (le_antisymm hR_le_dim (by linarith))

/-- Rank of the product-relation differential $d\mu$: $\dim \mathrm{im}(d\mu) + 1 = r^2$. -/
theorem finrank_range_glTangentMap (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    finrank ℂ (LinearMap.range (glTangentMap ρ)) + 1 = (finrank ℂ V) ^ 2 := by
  have : Nontrivial V := hirr.nontrivial
  rw [range_glTangentMap_eq_ker_trace ρ hirr]; exact finrank_ker_trace_add_one

/-- Additive `ℕ` Zariski tangent space dimension formula for an irreducible $GL(V)$
representation: $\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} + 2 r^2 = \sum_{i=1}^k \dim C_i + 2$.
-/
theorem prop_dimX_nat (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    finrank ℂ (glCharVarTangentSpace ρ) + 2 * (finrank ℂ V) ^ 2 =
      (∑ i : Fin k, glOrbitDim (ρ.mon i)) + 2 := by
  have hquot := Submodule.finrank_quotient_add_finrank (glOrbitTangentSubmodule ρ)
  have hker := LinearMap.finrank_range_add_finrank_ker (glTangentMap ρ)
  rw [finrank_pi_fintype, show ∑ i : Fin k, finrank ℂ (glOrbitTangent (ρ.mon i)) =
    ∑ i : Fin k, glOrbitDim (ρ.mon i) from
    sum_congr rfl fun i _ => (glOrbitDim_eq_finrank_range_ad (ρ.mon i)).symm] at hker
  have h1 := finrank_range_glTangentMap ρ hirr
  have h2 := finrank_glOrbitTangentSubmodule ρ hirr
  change finrank ℂ (glCharVarTangentSpace ρ) + finrank ℂ (glOrbitTangentSubmodule ρ) =
    finrank ℂ (glInfinitesimalDeformations ρ) at hquot
  change finrank ℂ (LinearMap.range (glTangentMap ρ)) +
    finrank ℂ (glInfinitesimalDeformations ρ) = ∑ i : Fin k, glOrbitDim (ρ.mon i) at hker
  omega

/-- Nonnegativity bound $2 r^2 \le \sum_{i=1}^k \dim C_i + 2$ for irreducible representations. -/
theorem two_mul_sq_le_sum_glOrbitDim_add_two (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    2 * (finrank ℂ V) ^ 2 ≤ (∑ i : Fin k, glOrbitDim (ρ.mon i)) + 2 := by
  have h := prop_dimX_nat ρ hirr; omega

/-- Zariski tangent space dimension formula for an irreducible $GL(V)$ representation:
$\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \sum_{i=1}^k \dim C_i - 2 r^2 + 2$. -/
theorem prop_dimX (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    (finrank ℂ (glCharVarTangentSpace ρ) : ℤ) =
      (∑ i : Fin k, (glOrbitDim (ρ.mon i) : ℤ)) - 2 * (finrank ℂ V : ℤ) ^ 2 + 2 := by
  have hz : (finrank ℂ (glCharVarTangentSpace ρ) : ℤ) + 2 * (finrank ℂ V : ℤ) ^ 2 =
      (∑ i : Fin k, (glOrbitDim (ρ.mon i) : ℤ)) + 2 := by exact_mod_cast prop_dimX_nat ρ hirr
  linarith

/-- The Zariski tangent space dimension at any irreducible representation is always even. -/
theorem even_finrank_glCharVarTangentSpace (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    Even (finrank ℂ (glCharVarTangentSpace ρ)) := by
  obtain ⟨m, hm⟩ := Finset.even_sum _ fun i (_ : i ∈ (univ : Finset (Fin k))) =>
    even_glOrbitDim (ρ.mon i)
  have h := prop_dimX_nat ρ hirr; rw [Nat.even_iff]; omega
end PropDimX

/-! ### Part 3: GL Defect, MC-Minimality, Fitting-into-a-Square, and Theorem 2.8 -/

section GLMCMinimal
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Largest part $\lambda^0$ of the dual Jordan partition of $A \in GL(V)$. -/
noncomputable def glMaxPart (A : V ≃ₗ[ℂ] V) : ℕ :=
  multisetMaxPart (endDualJordanPartition (A : Module.End ℂ V)).parts

theorem glMaxPart_le_finrank (A : V ≃ₗ[ℂ] V) : glMaxPart A ≤ finrank ℂ V := by
  rw [glMaxPart]
  by_cases h0 : (endDualJordanPartition (A : Module.End ℂ V)).parts = 0
  · simp [h0]
  · exact (Multiset.le_sum_of_mem (multisetMaxPart_mem h0)).trans_eq
      (endDualJordanPartition (A : Module.End ℂ V)).parts_sum

theorem glMaxPart_pos [Nontrivial V] (A : V ≃ₗ[ℂ] V) : 0 < glMaxPart A := by
  rw [glMaxPart]
  have hne : (endDualJordanPartition (A : Module.End ℂ V)).parts ≠ 0 := fun h0 => by
    have hsum := (endDualJordanPartition (A : Module.End ℂ V)).parts_sum
    rw [h0, Multiset.sum_zero] at hsum; exact (finrank_pos (R := ℂ) (M := V)).ne hsum
  exact (endDualJordanPartition (A : Module.End ℂ V)).parts_pos (multisetMaxPart_mem hne)

private theorem multisetMaxPart_dualJordanPartsOn (f : Module.End ℂ V) (μ : ℂ) :
    multisetMaxPart (dualJordanPartsOn f μ) = finrank ℂ (LinearMap.ker (f - μ • 1)) := by
  have hker_equiv : LinearMap.ker (nilpotentPartOnMaxGen f μ) ≃ₗ[ℂ]
      LinearMap.ker (f - μ • (1 : Module.End ℂ V)) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, by
        rw [LinearMap.mem_ker] at hx ⊢
        simpa [nilpotentPartOnMaxGen_eq_sub, coe_restrictOnMaxGen_apply] using
          congrArg Subtype.val hx⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨⟨v, f.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr
          (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)))⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext
        simpa [nilpotentPartOnMaxGen_eq_sub, coe_restrictOnMaxGen_apply] using
          LinearMap.mem_ker.mp hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← hker_equiv.finrank_eq]
  set N := nilpotentPartOnMaxGen f μ
  have hN : IsNilpotent N := isNilpotent_nilpotentPartOnMaxGen f μ
  set p := N.jordanPartition hN
  rw [multisetMaxPart_def, dualJordanPartsOn_def, Nat.Partition.conjugate_parts_sort p]
  cases hl : (YoungDiagram.ofPartition p).transpose.rowLens with
  | nil =>
    simp only [List.headD_nil]
    have hzero : p.conjugate.parts = 0 := by
      rw [← Multiset.sort_eq p.conjugate.parts (· ≥ ·), Nat.Partition.conjugate_parts_sort, hl]; rfl
    have hsum : finrank ℂ (f.maxGenEigenspace μ) = 0 := by
      have hs := p.conjugate.parts_sum; rw [hzero, Multiset.sum_zero] at hs; exact hs.symm
    have : Subsingleton (f.maxGenEigenspace μ) := Module.finrank_zero_iff.mp hsum
    exact (finrank_zero_of_subsingleton (R := ℂ) (M := LinearMap.ker N)).symm
  | cons a t =>
    simp only [List.headD_cons]
    have h0 : a = ((YoungDiagram.ofPartition p).transpose.rowLens)[0]'(by rw [hl]; simp) := by
      simp [hl]
    rw [h0]
    simp only [YoungDiagram.rowLens, List.getElem_map, List.getElem_range,
      YoungDiagram.rowLen_transpose]
    rw [YoungDiagram.colLen_ofPartition, N.card_filter_jordanPartition_parts hN 0, pow_one,
      pow_zero, show LinearMap.ker (1 : Module.End ℂ _) = ⊥ from LinearMap.ker_id, finrank_bot,
      Nat.sub_zero]

private theorem multisetMaxPart_finset_sum {α : Type*} (s : Finset α) (F : α → Multiset ℕ) :
    multisetMaxPart (∑ a ∈ s, F a) = s.sup (fun a => multisetMaxPart (F a)) := by
  refine le_antisymm (multisetMaxPart_le_iff.mpr fun x hx => ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨a, ha, hxa⟩ := mem_finset_sum_multiset.mp hx
    exact (le_multisetMaxPart hxa).trans (Finset.le_sup (f := fun a => multisetMaxPart (F a)) ha)
  · by_cases h0 : F a = 0
    · simp [h0]
    · exact le_multisetMaxPart (mem_finset_sum_multiset.mpr ⟨a, ha, multisetMaxPart_mem h0⟩)

/-- **Largest dual Jordan part equals maximum geometric multiplicity**:
$\lambda^0(A) = \max_{\mu \in \mathrm{Spec}(A)} \dim_\mathbb{C} \ker(A - \mu I)$. -/
theorem glMaxPart_eq_max_eigDim (A : V ≃ₗ[ℂ] V) :
    glMaxPart A = (eigFinset (A : Module.End ℂ V)).sup
      (fun μ => finrank ℂ (LinearMap.ker ((A : Module.End ℂ V) - μ • 1))) := by
  rw [glMaxPart, endDualJordanPartition_parts, multisetMaxPart_finset_sum]
  exact Finset.sup_congr rfl fun μ _ => multisetMaxPart_dualJordanPartsOn (A : Module.End ℂ V) μ

/-- Every geometric eigenspace dimension of $A$ is bounded above by `glMaxPart A`. -/
theorem finrank_ker_sub_smul_le_glMaxPart (A : V ≃ₗ[ℂ] V) (μ : ℂ) :
    finrank ℂ (LinearMap.ker ((A : Module.End ℂ V) - μ • 1)) ≤ glMaxPart A := by
  rw [glMaxPart_eq_max_eigDim]
  by_cases hμ : μ ∈ eigFinset (A : Module.End ℂ V)
  · exact Finset.le_sup (f := fun ν =>
      finrank ℂ (LinearMap.ker ((A : Module.End ℂ V) - ν • 1))) hμ
  · have hbot : LinearMap.ker ((A : Module.End ℂ V) - μ • 1) = ⊥ := by
      have heig : Module.End.eigenspace (A : Module.End ℂ V) μ =
          LinearMap.ker ((A : Module.End ℂ V) - μ • 1) := by
        ext v; simp [LinearMap.mem_ker, sub_eq_zero]
      rw [← heig]; exact not_not.mp ((mem_eigFinset_iff (A : Module.End ℂ V) μ).not.mp hμ)
    rw [hbot, finrank_bot]; exact Nat.zero_le _

/-- For a semisimple $A \in GL(V)$, `glMaxPart A` equals the maximum eigenvalue multiplicity. -/
theorem glMaxPart_eq_max_genEigenspace_of_semisimple (A : V ≃ₗ[ℂ] V)
    (hss : ∀ μ ∈ eigFinset (A : Module.End ℂ V), nilpotentPartOnMaxGen (A : Module.End ℂ V) μ = 0) :
    glMaxPart A = (eigFinset (A : Module.End ℂ V)).sup
      (fun μ => finrank ℂ (Module.End.maxGenEigenspace (A : Module.End ℂ V) μ)) := by
  set f : Module.End ℂ V := (A : Module.End ℂ V)
  rw [glMaxPart_eq_max_eigDim]
  refine Finset.sup_congr rfl fun μ hμ => ?_
  have heq : LinearMap.ker (f - μ • 1) = f.maxGenEigenspace μ :=
    le_antisymm
      (fun v hv => f.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))))
      (fun v hv => by
        have h0 := congrArg (fun g : Module.End ℂ (f.maxGenEigenspace μ) => (g ⟨v, hv⟩ : V))
          (hss μ hμ)
        simpa [f, LinearMap.mem_ker, nilpotentPartOnMaxGen_eq_sub, coe_restrictOnMaxGen_apply]
          using h0)
  rw [heq]

/-- Box lower bound $\dim C_A \ge r (r - \lambda^0)$ (`sec/2_minchar.tex:57`). -/
theorem mul_sub_glMaxPart_le_glOrbitDim (A : V ≃ₗ[ℂ] V) :
    finrank ℂ V * (finrank ℂ V - glMaxPart A) ≤ glOrbitDim A := by
  have hsum : sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) ≤
      finrank ℂ V * glMaxPart A := sumSqParts_le_mul _ fun _ hx => le_multisetMaxPart hx
  have hadd := glOrbitDim_add_sumSqParts A
  have hle := glMaxPart_le_finrank A
  rw [Nat.mul_sub_left_distrib, ← sq]; omega

/-- The general linear defect $\delta(\rho) = (k - 2) r - \sum_{i=1}^k \lambda_i^0$. -/
noncomputable def glDefect (ρ : MonodromyRep k V) : ℤ :=
  ((k : ℤ) - 2) * (finrank ℂ V : ℤ) - ∑ i : Fin k, (glMaxPart (ρ.mon i) : ℤ)

/-- Dimension lower bound in terms of the defect:
$\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} \ge 2 + r \cdot \delta(\rho)$. -/
theorem finrank_glCharVarTangentSpace_ge_defect (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible) :
    2 + (finrank ℂ V : ℤ) * glDefect ρ ≤ (finrank ℂ (glCharVarTangentSpace ρ) : ℤ) := by
  rw [prop_dimX ρ hirr, glDefect]
  have hbound : ∀ i : Fin k,
      (finrank ℂ V : ℤ) * ((finrank ℂ V : ℤ) - (glMaxPart (ρ.mon i) : ℤ)) ≤
        (glOrbitDim (ρ.mon i) : ℤ) := fun i => by
    have h2 : ((finrank ℂ V * (finrank ℂ V - glMaxPart (ρ.mon i)) : ℕ) : ℤ) ≤
        (glOrbitDim (ρ.mon i) : ℤ) := Nat.cast_le.mpr (mul_sub_glMaxPart_le_glOrbitDim (ρ.mon i))
    rwa [Nat.cast_mul, Nat.cast_sub (glMaxPart_le_finrank (ρ.mon i))] at h2
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin k))) => hbound i
  simp only [mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum] at hsum
  linarith

/-- A monodromy representation is GL MC-minimal when $\delta(\rho) \ge 0$. -/
def MonodromyRep.IsGLMCMinimal (ρ : MonodromyRep k V) : Prop := 0 ≤ glDefect ρ

@[simp] theorem MonodromyRep.isGLMCMinimal_iff (ρ : MonodromyRep k V) :
    ρ.IsGLMCMinimal ↔ 0 ≤ glDefect ρ := Iff.rfl

/-- Fitting-into-a-square property for $GL(V)$: for $k = 3$, GL MC-minimality implies
$\lambda_0^0 + \lambda_1^0 + \lambda_2^0 \le r$. -/
theorem lem_glrfitsquareproperty (ρ : MonodromyRep 3 V) (hmc : ρ.IsGLMCMinimal) :
    glMaxPart (ρ.mon 0) + glMaxPart (ρ.mon 1) + glMaxPart (ρ.mon 2) ≤ finrank ℂ V := by
  rw [MonodromyRep.isGLMCMinimal_iff, glDefect, Fin.sum_univ_three] at hmc; omega

/-- Associated $GL(r)$-configuration constructed from a GL MC-minimal 3-puncture monodromy
representation on a nontrivial finite-dimensional complex vector space. -/
noncomputable def glConfigOfMCMinimal (ρ : MonodromyRep 3 V) [Nontrivial V]
    (hmc : ρ.IsGLMCMinimal) : GLConfig (finrank ℂ V) where
  q := ![finrank ℂ V - (glMaxPart (ρ.mon 1) + glMaxPart (ρ.mon 2)),
    glMaxPart (ρ.mon 1), glMaxPart (ρ.mon 2)]
  q_pos i := by
    have hfit := lem_glrfitsquareproperty ρ hmc
    have h0 := glMaxPart_pos (ρ.mon 0); have h1 := glMaxPart_pos (ρ.mon 1)
    have h2 := glMaxPart_pos (ρ.mon 2); fin_cases i <;> simp <;> omega
  q_sum := by have hfit := lem_glrfitsquareproperty ρ hmc; simp; omega
  col i := endDualJordanPartition (ρ.mon i : Module.End ℂ V)
  part_le i x hx := by
    have hfit := lem_glrfitsquareproperty ρ hmc
    have hle : x ≤ glMaxPart (ρ.mon i) := le_multisetMaxPart hx
    fin_cases i <;> simp at hle ⊢ <;> omega

/-- Additive `ℕ` relation between character variety and box dimensions: for an irreducible GL
MC-minimal 3-puncture representation, $\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \Delta + 2$.
-/
theorem eq_dim_charvar_nat (ρ : MonodromyRep 3 V) (hirr : ρ.IsIrreducible)
    (hmc : ρ.IsGLMCMinimal) :
    have : Nontrivial V := hirr.nontrivial
    finrank ℂ (glCharVarTangentSpace ρ) = (glConfigOfMCMinimal ρ hmc).boxDim + 2 := by
  have : Nontrivial V := hirr.nontrivial
  set c := glConfigOfMCMinimal ρ hmc
  have hdim := prop_dimX_nat ρ hirr; rw [Fin.sum_univ_three] at hdim
  have ho0 := glOrbitDim_add_sumSqParts (ρ.mon 0)
  have ho1 := glOrbitDim_add_sumSqParts (ρ.mon 1)
  have ho2 := glOrbitDim_add_sumSqParts (ρ.mon 2)
  have hc0 := columnBoxDim_add_sumSqParts (c.col 0) (c.part_le 0)
  have hc1 := columnBoxDim_add_sumSqParts (c.col 1) (c.part_le 1)
  have hc2 := columnBoxDim_add_sumSqParts (c.col 2) (c.part_le 2)
  have hq : finrank ℂ V * c.q 0 + finrank ℂ V * c.q 1 + finrank ℂ V * c.q 2 =
      (finrank ℂ V) ^ 2 := by have := c.q_sum; nlinarith
  have hbox : c.boxDim = columnBoxDim (finrank ℂ V) (c.q 0) (c.col 0) +
      columnBoxDim (finrank ℂ V) (c.q 1) (c.col 1) +
      columnBoxDim (finrank ℂ V) (c.q 2) (c.col 2) := by
    rw [GLConfig.boxDim_def, GLConfig.colDim_def, GLConfig.colDim_def, GLConfig.colDim_def]
  change glOrbitDim (ρ.mon 0) + sumSqParts (c.col 0) = (finrank ℂ V) ^ 2 at ho0
  change glOrbitDim (ρ.mon 1) + sumSqParts (c.col 1) = (finrank ℂ V) ^ 2 at ho1
  change glOrbitDim (ρ.mon 2) + sumSqParts (c.col 2) = (finrank ℂ V) ^ 2 at ho2
  change finrank ℂ (glCharVarTangentSpace ρ) = c.boxDim + 2; omega

/-- Integer-valued relation between character variety and box dimensions:
$\dim T_{[\rho]} \mathscr{X}^{\mathrm{irred}} = \Delta + 2$. -/
theorem eq_dim_charvar (ρ : MonodromyRep 3 V) (hirr : ρ.IsIrreducible)
    (hmc : ρ.IsGLMCMinimal) :
    have : Nontrivial V := hirr.nontrivial
    (finrank ℂ (glCharVarTangentSpace ρ) : ℤ) = ((glConfigOfMCMinimal ρ hmc).boxDim : ℤ) + 2 := by
  have : Nontrivial V := hirr.nontrivial; exact_mod_cast eq_dim_charvar_nat ρ hirr hmc

/-- General linear character-variety rank bound: for $d > 2$, any irreducible GL MC-minimal
3-puncture monodromy representation whose relative character variety has Zariski tangent space
dimension $d$ satisfies $r \le 3 d$. (The dimension $d$ is automatically even by
`even_finrank_glCharVarTangentSpace`.) -/
theorem thm_GLrbound_charvarversion (ρ : MonodromyRep 3 V) (hirr : ρ.IsIrreducible)
    (hmc : ρ.IsGLMCMinimal) {d : ℕ} (hd : 2 < d)
    (hdim : finrank ℂ (glCharVarTangentSpace ρ) = d) : finrank ℂ V ≤ 3 * d := by
  have : Nontrivial V := hirr.nontrivial
  have hbox := eq_dim_charvar_nat ρ hirr hmc
  have hle := glConfig_rank_le_of_boxDim_pos (glConfigOfMCMinimal ρ hmc) (by omega)
  omega
end GLMCMinimal

/-! ### Part 4: Intended-Domain Non-Vacuity Witness (Rank 4, Dimension $d = 6$) -/

section Witness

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

private theorem glOrbitDim_and_glMaxPart_of_finrank_centralizer_le {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (A : V ≃ₗ[ℂ] V)
    (hle : finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}) ≤ finrank ℂ V) :
    glOrbitDim A = (finrank ℂ V) ^ 2 - finrank ℂ V ∧ glMaxPart A = 1 := by
  have hge : finrank ℂ V ≤ sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) := by
    calc finrank ℂ V = (endDualJordanPartition (A : Module.End ℂ V)).parts.sum :=
          (endDualJordanPartition (A : Module.End ℂ V)).parts_sum.symm
      _ ≤ ((endDualJordanPartition (A : Module.End ℂ V)).parts.map (· ^ 2)).sum :=
          sum_le_sum_map_sq _
      _ = sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) := (sumSqParts_def _).symm
  rw [← finrank_centralizer_eq_sumSqParts_endDualJordanPartition] at hge
  change finrank ℂ V ≤ finrank ℂ (Subalgebra.centralizer ℂ {(A : Module.End ℂ V)}) at hge
  have heq := le_antisymm hle hge
  have hsq : sumSqParts (endDualJordanPartition (A : Module.End ℂ V)) = finrank ℂ V := by
    rw [← finrank_centralizer_eq_sumSqParts_endDualJordanPartition, heq]
  have hmax_le : glMaxPart A ≤ 1 :=
    multisetMaxPart_le_iff.mpr fun _ hx => (parts_eq_one_of_sumSqParts_eq _ hsq hx).le
  have hmax_pos := glMaxPart_pos A
  exact ⟨by rw [glOrbitDim, heq], by omega⟩

/-- Explicit irreducible GL MC-minimal rank-4 monodromy triple on $\mathbb{C}^4$:
$A_0 = \mathrm{diag}(1, 2, -1, -1/2)$, $A_1$ the 4-cycle $(v_3, v_0, v_1, v_2)$, and
$A_2 = (A_0 A_1)^{-1}$. -/
noncomputable def irredRep4 : MonodromyRep 3 (Fin 4 → ℂ) :=
  let A0 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    ⟨⟨⟨fun v => ![v 0, 2 * v 1, -v 2, -(2 : ℂ)⁻¹ * v 3],
        fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun v => ![v 0, (2 : ℂ)⁻¹ * v 1, -v 2, -2 * v 3],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  let A1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    ⟨⟨⟨fun v => ![v 3, v 0, v 1, v 2], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun v => ![v 1, v 2, v 3, v 0],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  ⟨![A0, A1, (A0 * A1).symm], LinearEquiv.ext fun v => funext fun i =>
    congrFun ((A0 * A1).apply_symm_apply v) i⟩

private noncomputable abbrev irredRep4Diag : Fin 4 → ℂ := ![1, 2, -1, -(2 : ℂ)⁻¹]

private theorem irredRep4_mon0_apply (v : Fin 4 → ℂ) (l : Fin 4) :
    irredRep4.mon 0 v l = irredRep4Diag l * v l := by
  fin_cases l <;> simp [irredRep4, irredRep4Diag]

private theorem irredRep4_mon1_single (j : Fin 4) :
    irredRep4.mon 1 (Pi.single j (1 : ℂ)) = Pi.single (j + 1) 1 := by
  fin_cases j <;> ext l <;> fin_cases l <;> simp [irredRep4]

private theorem eq_zero_of_apply_single {X : Module.End ℂ (Fin 4 → ℂ)}
    (hbasis : ∀ j : Fin 4, X (Pi.single j 1) = 0) : X = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [show v = ∑ j : Fin 4, v j • Pi.single j (1 : ℂ) by ext l; simp [Pi.single_apply], map_sum]
  simp [hbasis]

private theorem finrank_centralizer_le_of_cyclic {B : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)}
    (c : Fin 4 → ℂ) (hc : ∀ j, c j ≠ 0)
    (hB : ∀ j, B (Pi.single j (1 : ℂ)) = c j • Pi.single (j + 1) (1 : ℂ)) :
    finrank ℂ (Subalgebra.centralizer ℂ {(B : Module.End ℂ (Fin 4 → ℂ))}) ≤ 4 := by
  let ev0 : Subalgebra.centralizer ℂ {(B : Module.End ℂ (Fin 4 → ℂ))} →ₗ[ℂ] (Fin 4 → ℂ) :=
    ⟨⟨fun X => X.1 (Pi.single 0 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hinj : Function.Injective ev0 := by
    rw [injective_iff_map_eq_zero]; intro X hX; apply Subtype.ext
    have hstep : ∀ j : Fin 4, X.1 (Pi.single j 1) = 0 → X.1 (Pi.single (j + 1) 1) = 0 :=
      fun j hj => by
        have h1 : B (X.1 (Pi.single j 1)) = X.1 (B (Pi.single j 1)) :=
          congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => f (Pi.single j 1))
            (X.2 (B : Module.End ℂ (Fin 4 → ℂ)) rfl)
        rw [hj, map_zero, hB j, map_smul] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_left (hc j)
    have h0 : X.1 (Pi.single 0 1) = 0 := hX
    have h1 := hstep 0 h0; have h2 := hstep 1 h1; have h3 := hstep 2 h2
    exact eq_zero_of_apply_single fun j => by fin_cases j <;> assumption
  simpa [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj

private theorem irredRep4_isIrreducible : irredRep4.IsIrreducible := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; rw [eq_top_iff]
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, v j ≠ 0 := by
      by_contra h; exact hv0 (funext fun l => Classical.not_not.mp fun hnl => h ⟨l, hnl⟩)
    have hshift : ∀ (c : ℂ) (w : Fin 4 → ℂ), w ∈ W → irredRep4.mon 0 w - c • w ∈ W :=
      fun c w hw => W.sub_mem (hW 0 w hw) (W.smul_mem c hw)
    have hproj : ∀ (a b c : Fin 4),
        (fun l => (irredRep4Diag l - irredRep4Diag a) * (irredRep4Diag l - irredRep4Diag b) *
          (irredRep4Diag l - irredRep4Diag c) * v l) ∈ W := fun a b c => by
      convert hshift (irredRep4Diag a) _
        (hshift (irredRep4Diag b) _ (hshift (irredRep4Diag c) v hvW)) using 1
      ext l; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, irredRep4_mon0_apply]; ring
    have hej : Pi.single j (1 : ℂ) ∈ W := by
      have hscale : ∀ (a b c : Fin 4), (∀ l : Fin 4, l ≠ j → l = a ∨ l = b ∨ l = c) →
          (irredRep4Diag j - irredRep4Diag a) * (irredRep4Diag j - irredRep4Diag b) *
            (irredRep4Diag j - irredRep4Diag c) ≠ 0 → Pi.single j (1 : ℂ) ∈ W :=
        fun a b c hcov hnz => by
          set s := (irredRep4Diag j - irredRep4Diag a) * (irredRep4Diag j - irredRep4Diag b) *
            (irredRep4Diag j - irredRep4Diag c)
          convert W.smul_mem (s * v j)⁻¹ (hproj a b c) using 1
          ext l; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hlj : l = j
          · subst hlj; simp only [↓reduceIte]; exact (inv_mul_cancel₀ (mul_ne_zero hnz hj)).symm
          · rcases hcov l hlj with rfl | rfl | rfl <;> simp [hlj]
      fin_cases j
      · exact hscale 1 2 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [irredRep4Diag])
      · exact hscale 0 2 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [irredRep4Diag])
      · exact hscale 0 1 3 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [irredRep4Diag])
      · exact hscale 0 1 2 (fun l hl => by fin_cases l <;> simp_all) (by norm_num [irredRep4Diag])
    have he1 : Pi.single (j + 1) (1 : ℂ) ∈ W := irredRep4_mon1_single j ▸ hW 1 _ hej
    have he2 : Pi.single (j + 2) (1 : ℂ) ∈ W := by
      have h : Pi.single (j + 1 + 1) (1 : ℂ) ∈ W := irredRep4_mon1_single (j + 1) ▸ hW 1 _ he1
      rwa [add_assoc] at h
    have he3 : Pi.single (j + 3) (1 : ℂ) ∈ W := by
      have h : Pi.single (j + 2 + 1) (1 : ℂ) ∈ W := irredRep4_mon1_single (j + 2) ▸ hW 1 _ he2
      rwa [add_assoc] at h
    have hall : ∀ l : Fin 4, Pi.single l (1 : ℂ) ∈ W := fun l => by
      fin_cases j <;> fin_cases l <;> assumption
    intro u _
    rw [show u = ∑ l : Fin 4, u l • Pi.single l (1 : ℂ) by ext l; simp [Pi.single_apply]]
    exact W.sum_mem fun l _ => W.smul_mem _ (hall l)

private theorem irredRep4_finrank_centralizer_le (i : Fin 3) :
    finrank ℂ (Subalgebra.centralizer ℂ {(irredRep4.mon i : Module.End ℂ (Fin 4 → ℂ))}) ≤ 4 := by
  fin_cases i
  · let diagMap : Subalgebra.centralizer ℂ
        {(irredRep4.mon 0 : Module.End ℂ (Fin 4 → ℂ))} →ₗ[ℂ] (Fin 4 → ℂ) :=
      ⟨⟨fun X j => X.1 (Pi.single j 1) j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hinj : Function.Injective diagMap := by
      rw [injective_iff_map_eq_zero]; intro X hX; apply Subtype.ext
      refine eq_zero_of_apply_single fun j => funext fun l => ?_
      by_cases hlj : l = j
      · subst hlj; exact congrFun hX l
      · have h1 : irredRep4.mon 0 (X.1 (Pi.single j 1)) l =
            X.1 (irredRep4.mon 0 (Pi.single j 1)) l :=
          congrFun (congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => f (Pi.single j 1))
            (X.2 (irredRep4.mon 0 : Module.End ℂ (Fin 4 → ℂ)) rfl)) l
        have hsingle : irredRep4.mon 0 (Pi.single j (1 : ℂ)) =
            irredRep4Diag j • Pi.single j (1 : ℂ) := funext fun m => by
          rw [irredRep4_mon0_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with h <;> simp [h]
        rw [irredRep4_mon0_apply, hsingle, map_smul, Pi.smul_apply, smul_eq_mul] at h1
        have hne : irredRep4Diag l - irredRep4Diag j ≠ 0 := by
          fin_cases l <;> fin_cases j <;> simp_all [irredRep4Diag] <;> norm_num
        exact (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero]; exact h1)).resolve_left hne
    simpa [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  · exact finrank_centralizer_le_of_cyclic (fun _ => 1) (fun _ => one_ne_zero)
      fun j => by simpa using irredRep4_mon1_single j
  · have hce : Subalgebra.centralizer ℂ {(irredRep4.mon 2 : Module.End ℂ (Fin 4 → ℂ))} =
        Subalgebra.centralizer ℂ
          {((irredRep4.mon 0 * irredRep4.mon 1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :
            Module.End ℂ (Fin 4 → ℂ))} := by
      ext X; simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      refine ⟨fun h => LinearMap.ext fun w => ?_, fun h => LinearMap.ext fun w => ?_⟩
      · have h1 := congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) =>
          (irredRep4.mon 0 * irredRep4.mon 1) (f ((irredRep4.mon 0 * irredRep4.mon 1) w))) h
        change (irredRep4.mon 0 * irredRep4.mon 1) ((irredRep4.mon 0 * irredRep4.mon 1).symm
            (X ((irredRep4.mon 0 * irredRep4.mon 1) w))) =
          (irredRep4.mon 0 * irredRep4.mon 1) (X ((irredRep4.mon 0 * irredRep4.mon 1).symm
            ((irredRep4.mon 0 * irredRep4.mon 1) w))) at h1
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h1; exact h1.symm
      · have h1 := congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) =>
          (irredRep4.mon 0 * irredRep4.mon 1).symm (f ((irredRep4.mon 0 * irredRep4.mon 1).symm w)))
          h
        change (irredRep4.mon 0 * irredRep4.mon 1).symm ((irredRep4.mon 0 * irredRep4.mon 1)
            (X ((irredRep4.mon 0 * irredRep4.mon 1).symm w))) =
          (irredRep4.mon 0 * irredRep4.mon 1).symm (X ((irredRep4.mon 0 * irredRep4.mon 1)
            ((irredRep4.mon 0 * irredRep4.mon 1).symm w))) at h1
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h1; exact h1.symm
    change finrank ℂ (Subalgebra.centralizer ℂ
      {(irredRep4.mon 2 : Module.End ℂ (Fin 4 → ℂ))}) ≤ 4
    rw [hce]
    exact finrank_centralizer_le_of_cyclic (fun j => irredRep4Diag (j + 1))
      (fun j => by fin_cases j <;> simp [irredRep4Diag]) fun j => by
        change irredRep4.mon 0 (irredRep4.mon 1 (Pi.single j 1)) = _
        rw [irredRep4_mon1_single j]
        ext l; rw [irredRep4_mon0_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with h <;> simp [h]

/-- **Joint intended-domain non-vacuity witness**: `irredRep4` is an irreducible, GL MC-minimal
rank-4 monodromy representation with $\dim C_i = 12$, $\lambda_i^0 = 1$, defect $\delta = 1$,
Zariski tangent space dimension $d = 6 > 2$ (even), and rank $4 \le 3 \cdot 6$, jointly
inhabiting the hypotheses of `prop_dimX`, `lem_glrfitsquareproperty`, `eq_dim_charvar`, and
`thm_GLrbound_charvarversion`. -/
theorem irredRep4_witness :
    irredRep4.IsIrreducible ∧
    finrank ℂ (Fin 4 → ℂ) = 4 ∧
    (∀ i : Fin 3, glOrbitDim (irredRep4.mon i) = 12) ∧
    (∀ i : Fin 3, glMaxPart (irredRep4.mon i) = 1) ∧
    glDefect irredRep4 = 1 ∧
    irredRep4.IsGLMCMinimal ∧
    finrank ℂ (glCharVarTangentSpace irredRep4) = 6 ∧
    2 < finrank ℂ (glCharVarTangentSpace irredRep4) ∧
    Even (finrank ℂ (glCharVarTangentSpace irredRep4)) ∧
    finrank ℂ (Fin 4 → ℂ) ≤ 3 * finrank ℂ (glCharVarTangentSpace irredRep4) := by
  have hirr : irredRep4.IsIrreducible := irredRep4_isIrreducible
  have horb_max : ∀ i : Fin 3,
      glOrbitDim (irredRep4.mon i) = 12 ∧ glMaxPart (irredRep4.mon i) = 1 := fun i => by
    have h := glOrbitDim_and_glMaxPart_of_finrank_centralizer_le (irredRep4.mon i)
      (by simpa [finrank_fin_fun] using irredRep4_finrank_centralizer_le i)
    simpa [finrank_fin_fun] using h
  have horb : ∀ i : Fin 3, glOrbitDim (irredRep4.mon i) = 12 := fun i => (horb_max i).1
  have hmax : ∀ i : Fin 3, glMaxPart (irredRep4.mon i) = 1 := fun i => (horb_max i).2
  have hdef : glDefect irredRep4 = 1 := by
    rw [glDefect, finrank_fin_fun, Fin.sum_univ_three]; simp [hmax]
  have hmc : irredRep4.IsGLMCMinimal := by rw [MonodromyRep.isGLMCMinimal_iff, hdef]; norm_num
  have hdim : finrank ℂ (glCharVarTangentSpace irredRep4) = 6 := by
    have h := prop_dimX_nat irredRep4 hirr
    rw [finrank_fin_fun, Fin.sum_univ_three] at h; simp only [horb] at h; omega
  exact ⟨hirr, finrank_fin_fun ℂ, horb, hmax, hdef, hmc, hdim, by omega,
    even_finrank_glCharVarTangentSpace irredRep4 hirr,
    thm_GLrbound_charvarversion irredRep4 hirr hmc (by omega) rfl⟩

end Witness

end Papers.arxiv_2602_16877
