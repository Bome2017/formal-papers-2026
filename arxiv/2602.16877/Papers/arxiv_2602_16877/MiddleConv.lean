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
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2602_16877.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rank-1 Middle Convolution, Dual Isomorphism, and Quadratic Preservation

Formalizes Subsection 2.3 (`sec/2_minchar.tex`: Definition 2.20, Principle 2.21, Proposition 2.22)
via its Dettweiler–Reiter algebraic monodromy realization over $\mathbb{C}$: `RankOneConvKernel`,
`SpectralPartition`/`mcTransform`, `MonodromyRep`, `scott_ineq_of_isIrreducible`,
`principle_2_21_repaired`, `MCSpace`/`middleConv`, `finrank_middleConv`, `mcDualEquiv`
(`mcDualEquiv_equivariant`), `middleConv_preservesEpsSymmForm`, and `middleConv_isQuadratic`.

## Formalization Notes (`arXiv:2602.16877`, 2026-02-18)
* `sec/2_minchar.tex:404, 408`: L404 states the $k=3$ formula $\delta = r - \sum_i \delta_i$; L408
  writes $\lambda_j(i) + \delta_i$ instead of $\lambda_j(i) + \delta$, giving total sum
  $r + \delta_i \neq r + \delta$ (`erratum_408_distPart_plus_delta_i_ne_newRank`).
* `sec/2_minchar.tex:415-417`: Principle 2.21 places $\delta < 0$ in the conclusion rather than as
  hypothesis implying $\beta^T \neq 1$ (`erratum_415_irred_defect_nonneg`; repaired in
  `principle_2_21_repaired`).
-/

public section
namespace Papers.arxiv_2602_16877
open Finset Module

/-! ### Part 1: Rank-1 Middle Convolution Monodromy Kernels -/

/-- Monodromy parameters $(\beta^{H_i}, \beta^{V_i}, \beta^T)$ of a rank-1 convolution kernel. -/
@[ext] structure RankOneConvKernel (k : ℕ) where
  /-- Horizontal monodromy scalars $\beta^{H_i} \in \mathbb{C}^\times$. -/
  βH : Fin k → ℂˣ
  /-- Vertical monodromy scalars $\beta^{V_i} \in \mathbb{C}^\times$. -/
  βV : Fin k → ℂˣ
  /-- Diagonal monodromy scalar $\beta^T \in \mathbb{C}^\times$. -/
  βT : ℂˣ
  /-- Horizontal divisor relation $\beta^{H_1} \cdots \beta^{H_k} \beta^T = 1$. -/
  rel_H : (∏ i : Fin k, βH i) * βT = 1
  /-- Vertical divisor relation $\beta^{V_1} \cdots \beta^{V_k} \beta^T = 1$. -/
  rel_V : (∏ i : Fin k, βV i) * βT = 1

namespace RankOneConvKernel
variable {k : ℕ} (L : RankOneConvKernel k)
/-- Exceptional divisor monodromy scalar $\beta^{U_i} = \beta^{H_i} \beta^{V_i} \beta^T$. -/
def βU (i : Fin k) : ℂˣ := L.βH i * L.βV i * L.βT
theorem βU_def (i : Fin k) : L.βU i = L.βH i * L.βV i * L.βT := (rfl)
/-- Distinguished eigenvalue $\alpha_i := (\beta^{H_i})^{-1}$ at puncture $t_i$. -/
def distinguishedEig (i : Fin k) : ℂˣ := (L.βH i)⁻¹
theorem distinguishedEig_def (i : Fin k) : L.distinguishedEig i = (L.βH i)⁻¹ := (rfl)
theorem prod_distinguishedEig : ∏ i : Fin k, L.distinguishedEig i = L.βT := by
  simpa [distinguishedEig_def, prod_inv_distrib] using inv_eq_of_mul_eq_one_right L.rel_H
theorem prod_βH_eq_inv_βT : ∏ i : Fin k, L.βH i = L.βT⁻¹ := eq_inv_of_mul_eq_one_left L.rel_H
theorem prod_βV_eq_inv_βT : ∏ i : Fin k, L.βV i = L.βT⁻¹ := eq_inv_of_mul_eq_one_left L.rel_V
theorem pos_of_βT_ne_one (hT : L.βT ≠ 1) : 0 < k :=
  (Nat.eq_zero_or_pos k).resolve_left fun hk => by subst hk; exact hT (by simpa using L.rel_H)
/-- Dual rank-1 convolution kernel $L^\vee$ inverting all monodromy scalars. -/
def dual : RankOneConvKernel k :=
  ⟨fun i => (L.βH i)⁻¹, fun i => (L.βV i)⁻¹, L.βT⁻¹,
    by rw [prod_inv_distrib, ← mul_inv, L.rel_H, inv_one],
    by rw [prod_inv_distrib, ← mul_inv, L.rel_V, inv_one]⟩
@[simp] theorem dual_βH (i : Fin k) : L.dual.βH i = (L.βH i)⁻¹ := (rfl)
@[simp] theorem dual_βV (i : Fin k) : L.dual.βV i = (L.βV i)⁻¹ := (rfl)
@[simp] theorem dual_βT : L.dual.βT = L.βT⁻¹ := (rfl)
@[simp] theorem dual_βU (i : Fin k) : L.dual.βU i = (L.βU i)⁻¹ := by simp [βU_def, mul_comm]
@[simp] theorem dual_distinguishedEig (i : Fin k) :
    L.dual.distinguishedEig i = (L.distinguishedEig i)⁻¹ := by simp [distinguishedEig_def]
@[simp] theorem dual_dual : L.dual.dual = L := by ext i <;> simp
/-- Self-duality predicate $L^\vee = L$ for quadratic rank-1 convolution kernels. -/
def IsQuadratic : Prop := L.dual = L
theorem isQuadratic_iff :
    L.IsQuadratic ↔ (∀ i, L.βH i ^ 2 = 1) ∧ (∀ i, L.βV i ^ 2 = 1) ∧ L.βT ^ 2 = 1 := by
  have h : ∀ u : ℂˣ, u⁻¹ = u ↔ u ^ 2 = 1 := fun u => by rw [sq, inv_eq_iff_mul_eq_one]
  exact ⟨fun hq => ⟨fun i => (h _).mp (congrArg (·.βH i) hq),
      fun i => (h _).mp (congrArg (·.βV i) hq), (h _).mp (congrArg (·.βT) hq)⟩,
    fun ⟨hH, hV, hT⟩ => RankOneConvKernel.ext (funext fun i => (h _).mpr (hH i))
      (funext fun i => (h _).mpr (hV i)) ((h _).mpr hT)⟩
theorem IsQuadratic.βT_eq_neg_one {L : RankOneConvKernel k} (hQ : L.IsQuadratic) (hT : L.βT ≠ 1) :
    L.βT = -1 := Units.ext <| (sq_eq_one_iff.mp (by
  simpa using congrArg Units.val (L.isQuadratic_iff.mp hQ).2.2)).resolve_left fun h =>
    hT (Units.ext h)
/-- Inverse rank-1 convolution kernel $((\beta^V)^{-1}, (\beta^H)^{-1}, (\beta^T)^{-1})$. -/
def invKernel : RankOneConvKernel k :=
  ⟨fun i => (L.βV i)⁻¹, fun i => (L.βH i)⁻¹, L.βT⁻¹,
    by rw [prod_inv_distrib, ← mul_inv, L.rel_V, inv_one],
    by rw [prod_inv_distrib, ← mul_inv, L.rel_H, inv_one]⟩
@[simp] theorem invKernel_βH (i : Fin k) : L.invKernel.βH i = (L.βV i)⁻¹ := (rfl)
@[simp] theorem invKernel_βV (i : Fin k) : L.invKernel.βV i = (L.βH i)⁻¹ := (rfl)
@[simp] theorem invKernel_βT : L.invKernel.βT = L.βT⁻¹ := (rfl)
@[simp] theorem invKernel_βU (i : Fin k) : L.invKernel.βU i = (L.βU i)⁻¹ := by
  simp [βU_def, mul_comm]
@[simp] theorem invKernel_distinguishedEig (i : Fin k) :
    L.invKernel.distinguishedEig i = L.βV i := by simp [distinguishedEig_def]
@[simp] theorem invKernel_invKernel : L.invKernel.invKernel = L := by ext i <;> simp
@[simp] theorem invKernel_dual : L.invKernel.dual = L.dual.invKernel := by ext i <;> simp
theorem invKernel_βT_ne_one : L.invKernel.βT ≠ 1 ↔ L.βT ≠ 1 := by simp [invKernel_βT]
end RankOneConvKernel

/-! ### Part 2: Spectral Partitions and Rank-1 MC Conjugacy-Class Transformation -/

/-- Eigenvalue-labelled dual Jordan partition of rank $r$ ($GL(r, \mathbb{C})$ conjugacy class). -/
@[ext] structure SpectralPartition (r : ℕ) where
  /-- Multiset of positive dual Jordan parts at each nonzero scalar. -/
  parts : ℂˣ →₀ Multiset ℕ
  /-- Positivity of all parts. -/
  parts_pos : ∀ a : ℂˣ, ∀ x ∈ parts a, 0 < x
  /-- Total size equals $r$. -/
  sum_parts : (parts.sum fun _ s => s.sum) = r

namespace SpectralPartition
/-- Underlying `Nat.Partition r` forgetting eigenvalue labels. -/
def toPartition {r : ℕ} (S : SpectralPartition r) : Nat.Partition r where
  parts := S.parts.sum fun _ s => s
  parts_pos hx := by
    rw [Finsupp.sum, Multiset.mem_sum] at hx; obtain ⟨a, _, ha⟩ := hx; exact S.parts_pos a _ ha
  parts_sum := (map_sum (⟨⟨Multiset.sum, Multiset.sum_zero⟩, Multiset.sum_add⟩ : Multiset ℕ →+ ℕ)
    (fun a => S.parts a) S.parts.support).trans S.sum_parts
/-- Largest dual Jordan part at eigenvalue `a`, or `0` if absent. -/
def maxPartAt {r : ℕ} (S : SpectralPartition r) (a : ℂˣ) : ℕ := multisetMaxPart (S.parts a)
theorem maxPartAt_def {r : ℕ} (S : SpectralPartition r) (a : ℂˣ) :
    S.maxPartAt a = multisetMaxPart (S.parts a) := (rfl)
theorem maxPartAt_le_rank {r : ℕ} (S : SpectralPartition r) (a : ℂˣ) : S.maxPartAt a ≤ r := by
  by_cases ha : S.parts a = 0; · simp [maxPartAt_def, ha]
  · exact (Multiset.le_sum_of_mem (multisetMaxPart_mem ha)).trans ((single_le_sum
      (f := fun b => (S.parts b).sum) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr ha)).trans_eq S.sum_parts)
end SpectralPartition

/-- Distinguished part $\delta_i$ at puncture $t_i$. -/
def mcDistPart {k r : ℕ} (S : Fin k → SpectralPartition r) (L : RankOneConvKernel k) (i : Fin k) :
    ℕ := (S i).maxPartAt (L.distinguishedEig i)
/-- General-$k$ rank-1 middle convolution defect $\delta = (k - 2) r - \sum_i \delta_i$. -/
def mcDefect {k r : ℕ} (S : Fin k → SpectralPartition r) (L : RankOneConvKernel k) : ℤ :=
  ((k : ℤ) - 2) * (r : ℤ) - ∑ i : Fin k, (mcDistPart S L i : ℤ)
theorem mcDefect_three {r : ℕ} (S : Fin 3 → SpectralPartition r) (L : RankOneConvKernel 3) :
    mcDefect S L = (r : ℤ) - ∑ i : Fin 3, (mcDistPart S L i : ℤ) := by simp [mcDefect]

private theorem sum_erase_maxPart (f : ℂˣ →₀ Multiset ℕ) (a : ℂˣ) :
    ((f.update a ((f a).erase (multisetMaxPart (f a)))).sum fun _ s => s.sum) +
      multisetMaxPart (f a) = f.sum fun _ s => s.sum := by
  classical
  set d := multisetMaxPart (f a); set g := f.update a ((f a).erase d)
  by_cases ha : f a = 0
  · rw [show g = f from Finsupp.ext fun b => by
      simp only [g, Finsupp.update_apply]; split_ifs with h <;> simp [h, ha]]; simp [d, ha]
  · conv_rhs => rw [show f = g + Finsupp.single a {d} from Finsupp.ext fun b => by
      by_cases h : b = a
      · subst h; simp only [g, Finsupp.add_apply, Finsupp.update_apply, ↓reduceIte,
          Finsupp.single_eq_same]; rw [add_comm, Multiset.singleton_add]
        exact (Multiset.cons_erase (multisetMaxPart_mem ha)).symm
      · simp [g, h]]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => Multiset.sum_add _ _),
      Finsupp.sum_single_index rfl, Multiset.sum_singleton]

/-- Rank-1 MC transformation of `S` at puncture `i`, replacing $\delta_i$ at $\alpha_i$ by
$\delta_i + \delta$ at $\beta^{V_i}$ and scaling other eigenvalues by $\beta^{U_i}$ (repaired
`sec/2_minchar.tex:405-411`). -/
noncomputable def mcTransformAt {k r : ℕ} (S : SpectralPartition r) (L : RankOneConvKernel k)
    (i : Fin k) (δ : ℤ) (hδ : 0 ≤ (S.maxPartAt (L.distinguishedEig i) : ℤ) + δ) :
    SpectralPartition ((r : ℤ) + δ).toNat := by
  classical
  set d := S.maxPartAt (L.distinguishedEig i); set m := ((d : ℤ) + δ).toNat
  set g := S.parts.update (L.distinguishedEig i) ((S.parts (L.distinguishedEig i)).erase d)
  set sh := Finsupp.equivMapDomain (Equiv.mulLeft (L.βU i)) g
  set extra : ℂˣ →₀ Multiset ℕ := if m = 0 then 0 else Finsupp.single (L.βV i) {m}
  refine ⟨sh + extra, fun a x hx => (Multiset.mem_add.mp hx).elim (fun hy => ?_) (fun hy => ?_), ?_⟩
  · simp only [sh, Finsupp.equivMapDomain_apply, g, Finsupp.update_apply] at hy
    split_ifs at hy; · exact S.parts_pos _ _ (Multiset.mem_of_mem_erase hy)
    · exact S.parts_pos _ _ hy
  · by_cases hm : m = 0; · simp [extra, hm] at hy
    · simp only [extra, hm, ↓reduceIte, Finsupp.single_apply] at hy
      split_ifs at hy; · rw [Multiset.mem_singleton] at hy; omega
      · exact (Multiset.notMem_zero _ hy).elim
  · have hsg : (g.sum fun _ s => s.sum) + d = r := by
      simpa [g, d, SpectralPartition.maxPartAt_def, S.sum_parts] using
        sum_erase_maxPart S.parts (L.distinguishedEig i)
    have hssh : (sh.sum fun _ s => s.sum) = g.sum fun _ s => s.sum := by
      simp only [sh, Finsupp.equivMapDomain_eq_mapDomain]
      exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => Multiset.sum_add _ _)
    have hex : (extra.sum fun _ s => s.sum) = m := by
      by_cases hm : m = 0; · simp [extra, hm]
      · simp only [extra, hm, ↓reduceIte]; rw [Finsupp.sum_single_index rfl, Multiset.sum_singleton]
    have := S.maxPartAt_le_rank (L.distinguishedEig i)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => Multiset.sum_add _ _), hssh, hex]; omega

/-- Rank-1 middle convolution transformation on a $k$-tuple of spectral partitions. -/
noncomputable def mcTransform {k r : ℕ} (S : Fin k → SpectralPartition r) (L : RankOneConvKernel k)
    (hδ : ∀ i : Fin k, 0 ≤ (mcDistPart S L i : ℤ) + mcDefect S L) :
    Fin k → SpectralPartition ((r : ℤ) + mcDefect S L).toNat :=
  fun i => mcTransformAt (S i) L i (mcDefect S L) (hδ i)

theorem mcTransform_rank {k r : ℕ} (hk : 0 < k) (S : Fin k → SpectralPartition r)
    (L : RankOneConvKernel k) (hδ : ∀ i : Fin k, 0 ≤ (mcDistPart S L i : ℤ) + mcDefect S L) :
    (((r : ℤ) + mcDefect S L).toNat : ℤ) = (r : ℤ) + mcDefect S L := by
  have := hδ ⟨0, hk⟩; have := (S ⟨0, hk⟩).maxPartAt_le_rank (L.distinguishedEig ⟨0, hk⟩)
  unfold mcDistPart at *; omega

theorem mcDefect_mcTransform_invKernel {k r : ℕ} (hk : 0 < k) (S : Fin k → SpectralPartition r)
    (L : RankOneConvKernel k) (hδ : ∀ i : Fin k, 0 ≤ (mcDistPart S L i : ℤ) + mcDefect S L)
    (hdom : ∀ i : Fin k, mcDistPart (mcTransform S L hδ) L.invKernel i =
        ((mcDistPart S L i : ℤ) + mcDefect S L).toNat) :
    mcDefect (mcTransform S L hδ) L.invKernel = -mcDefect S L := by
  rw [mcDefect, mcTransform_rank hk S L hδ, show ∑ i : Fin k,
      (mcDistPart (mcTransform S L hδ) L.invKernel i : ℤ) =
      ∑ i : Fin k, ((mcDistPart S L i : ℤ) + mcDefect S L) from
    sum_congr rfl fun i _ => by rw [hdom i]; have := hδ i; omega,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mcDefect]; ring

/-! ### Part 3: Monodromy Representations, Scott's Lemma, and Principle 2.21 -/

/-- Monodromy representation of $\pi_1(\mathbb{P}^1 \setminus \{t_1, \dots, t_k\})$ on $V$. -/
@[ext] structure MonodromyRep (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Local monodromy automorphism $A_i \in GL(V)$ around $t_i$. -/
  mon : Fin k → (V ≃ₗ[ℂ] V)
  /-- Global relation $A_0 \cdots A_{k-1} = \mathrm{id}_V$. -/
  prod_eq_one : (List.ofFn mon).prod = 1

namespace MonodromyRep
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Irreducibility: $V$ is nontrivial and has no proper nonzero invariant subspace. -/
def IsIrreducible (ρ : MonodromyRep k V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ i, ∀ v ∈ W, ρ.mon i v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Geometric multiplicity $\dim_\mathbb{C} \ker(A_i - a \cdot \mathrm{id})$ at puncture $i$. -/
noncomputable def eigDim (ρ : MonodromyRep k V) (i : Fin k) (a : ℂˣ) : ℕ :=
  finrank ℂ (LinearMap.ker ((ρ.mon i : End ℂ V) - (a : ℂ) • LinearMap.id))
/-- Defect $\delta = (k - 2) \dim V - \sum_i \dim \ker(A_i - a_i \cdot \mathrm{id})$. -/
noncomputable def defect (ρ : MonodromyRep k V) (a : Fin k → ℂˣ) : ℤ :=
  ((k : ℤ) - 2) * (finrank ℂ V : ℤ) - ∑ i : Fin k, (ρ.eigDim i (a i) : ℤ)
/-- Contragredient (dual) monodromy representation on $V^\vee$ with $A_i^\vee = (A_i^{-1})^*$. -/
def dual (ρ : MonodromyRep k V) : MonodromyRep k (Dual ℂ V) where
  mon i := (ρ.mon i).symm.dualMap
  prod_eq_one := by
    let φ : (V ≃ₗ[ℂ] V) →* (Dual ℂ V ≃ₗ[ℂ] Dual ℂ V) :=
      ⟨⟨fun e => e.symm.dualMap, by ext f v; rfl⟩, fun _ _ => by ext f v; rfl⟩
    rw [show List.ofFn (fun i => (ρ.mon i).symm.dualMap) = (List.ofFn ρ.mon).map φ by
      simp [List.map_ofFn, Function.comp_def, φ], ← map_list_prod, ρ.prod_eq_one, map_one]
@[simp] theorem dual_mon_apply (ρ : MonodromyRep k V) (i : Fin k) (f : Dual ℂ V) (v : V) :
    ρ.dual.mon i f v = f ((ρ.mon i).symm v) := (rfl)
/-- Preservation of a nondegenerate $\varepsilon$-symmetric bilinear form $B$. -/
@[ext] structure PreservesEpsSymmForm (ρ : MonodromyRep k V) (ε : ℤˣ)
    (B : LinearMap.BilinForm ℂ V) : Prop where
  /-- Nondegeneracy of $B$. -/
  nondegenerate : B.Nondegenerate
  /-- $\varepsilon$-symmetry $B(y, x) = \varepsilon B(x, y)$. -/
  symm : ∀ x y : V, B y x = (ε : ℂ) * B x y
  /-- Invariance under all local monodromies. -/
  inv : ∀ i : Fin k, ∀ x y : V, B (ρ.mon i x) (ρ.mon i y) = B x y
/-- Quadratic predicate: preservation of some nondegenerate $\pm 1$-symmetric bilinear form. -/
def IsQuadratic (ρ : MonodromyRep k V) : Prop :=
  ∃ ε : ℤˣ, ∃ B : LinearMap.BilinForm ℂ V, ρ.PreservesEpsSymmForm ε B
end MonodromyRep

section Helpers
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {k : ℕ}
private abbrev ltFin (k m : ℕ) : Finset (Fin k) := univ.filter (fun j : Fin k => j.1 < m)
private abbrev geFin (k m : ℕ) : Finset (Fin k) := univ.filter (fun j : Fin k => ¬ j.1 < m)
private def suffixProd (B : Fin k → V ≃ₗ[ℂ] V) (m : ℕ) : V ≃ₗ[ℂ] V := ((List.ofFn B).drop m).prod
private theorem suffixProd_of_ge (B : Fin k → V ≃ₗ[ℂ] V) {m : ℕ} (hm : k ≤ m) :
    suffixProd B m = 1 := by
  simp [suffixProd, List.drop_of_length_le (show (List.ofFn B).length ≤ m by simpa using hm)]
private theorem suffixProd_eq_mul_succ (B : Fin k → V ≃ₗ[ℂ] V) (i : Fin k) :
    suffixProd B i.1 = B i * suffixProd B (i.1 + 1) := by
  unfold suffixProd; rw [List.drop_eq_getElem_cons (by simp), List.prod_cons, List.getElem_ofFn]

private theorem list_prod_map_comm (f : V →ₗ[ℂ] W) (B : Fin k → V ≃ₗ[ℂ] V)
    (C : Fin k → W ≃ₗ[ℂ] W) (h : ∀ i x, f (B i x) = C i (f x)) :
    ∀ (l : List (Fin k)) (x : V), f ((l.map B).prod x) = (l.map C).prod (f x)
  | [], _ => rfl
  | i :: t, x => by
    change f (B i ((t.map B).prod x)) = C i ((t.map C).prod (f x))
    rw [h, list_prod_map_comm f B C h t]

private theorem sum_lt_sub_suffixProd (B : Fin k → V ≃ₗ[ℂ] V) : ∀ m ≤ k, ∀ x : V,
    ∑ j ∈ ltFin k m, (B j (suffixProd B (j.1 + 1) x) - suffixProd B (j.1 + 1) x) =
      suffixProd B 0 x - suffixProd B m x := by
  intro m hm x; induction m with | zero => simp [ltFin] | succ m ih =>
    let i : Fin k := ⟨m, Nat.lt_of_succ_le hm⟩
    rw [show ltFin k (m + 1) = insert i (ltFin k m) by
      ext j; simp only [ltFin, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i]; omega,
      sum_insert (by simp [ltFin, i]), ih (Nat.le_of_succ_le hm),
      show B i (suffixProd B (m + 1) x) = suffixProd B m x from by
        simpa [i] using (congrArg (fun e : V ≃ₗ[ℂ] V => e x) (suffixProd_eq_mul_succ B i)).symm]
    abel

private theorem sum_ge_sub_suffixProd (B : Fin k → V ≃ₗ[ℂ] V) {m : ℕ} (hm : m ≤ k) (x : V) :
    ∑ j ∈ geFin k m, (B j (suffixProd B (j.1 + 1) x) - suffixProd B (j.1 + 1) x) =
      suffixProd B m x - x := by
  have hall := sum_lt_sub_suffixProd B k le_rfl x
  rw [show ltFin k k = univ by ext j; simp [ltFin], suffixProd_of_ge B le_rfl] at hall
  have hsp := sum_filter_add_sum_filter_not univ (fun j : Fin k => j.1 < m)
    (fun j : Fin k => B j (suffixProd B (j.1 + 1) x) - suffixProd B (j.1 + 1) x)
  change (∑ j ∈ ltFin k m, _) + (∑ j ∈ geFin k m, _) = _ at hsp
  rw [sum_lt_sub_suffixProd B m hm x, hall] at hsp
  exact add_left_cancel (a := suffixProd B 0 x - suffixProd B m x) (by rw [hsp]; abel)

private theorem suffixProd_eq_self_of_step (B : Fin k → V ≃ₗ[ℂ] V) (x : V)
    (hstep : ∀ i : Fin k, B i (suffixProd B (i.1 + 1) x) = suffixProd B (i.1 + 1) x) :
    ∀ m ≤ k, suffixProd B m x = x := by
  intro m hm; obtain ⟨d, hd⟩ : ∃ d, k - m = d := ⟨k - m, rfl⟩
  induction d generalizing m with
  | zero => exact congrArg (fun e : V ≃ₗ[ℂ] V => e x) (suffixProd_of_ge B (by omega))
  | succ d ih =>
    have hlt : m < k := by omega
    have hnext := ih (m + 1) (by omega) (by omega)
    simpa [hnext] using (congrArg (fun e : V ≃ₗ[ℂ] V => e x)
      (suffixProd_eq_mul_succ B ⟨m, hlt⟩)).trans ((hstep ⟨m, hlt⟩).trans hnext)

private def scaleEquiv (c : ℂˣ) (e : V ≃ₗ[ℂ] V) : V ≃ₗ[ℂ] V := e.trans (LinearEquiv.smulOfUnit c)
private theorem scaleEquiv_apply (c : ℂˣ) (e : V ≃ₗ[ℂ] V) (x : V) :
    scaleEquiv c e x = (c : ℂ) • e x := (rfl)
private theorem scaleEquiv_symm_apply (c : ℂˣ) (e : V ≃ₗ[ℂ] V) (x : V) :
    (scaleEquiv c e).symm x = ((c⁻¹ : ℂˣ) : ℂ) • e.symm x := map_smul e.symm _ x

private theorem ker_scaleEquiv_sub_id (c : ℂˣ) (e : V ≃ₗ[ℂ] V) :
    LinearMap.ker ((scaleEquiv c e : End ℂ V) - LinearMap.id) =
      LinearMap.ker ((e : End ℂ V) - ((c⁻¹ : ℂˣ) : ℂ) • LinearMap.id) := by
  ext v; simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, scaleEquiv_apply, sub_eq_zero]
  exact ⟨fun h => by simpa [smul_smul] using congrArg (fun w => ((c⁻¹ : ℂˣ) : ℂ) • w) h,
    fun h => by rw [h, smul_smul]; simp⟩

private theorem list_prod_scaleEquiv (c : Fin k → ℂˣ) (e : Fin k → V ≃ₗ[ℂ] V) :
    (List.ofFn fun i => scaleEquiv (c i) (e i)).prod =
      scaleEquiv (∏ i : Fin k, c i) (List.ofFn e).prod := by
  induction k with
  | zero => ext x; simp [scaleEquiv_apply]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
    refine LinearEquiv.ext fun x => ?_
    change (c 0 : ℂ) • e 0 (((∏ i : Fin k, c i.succ : ℂˣ) : ℂ) • _) =
      ((c 0 * ∏ i : Fin k, c i.succ : ℂˣ) : ℂ) • e 0 _
    rw [map_smul, smul_smul, Units.val_mul]
end Helpers

/-- **Scott's Lemma** for irreducible monodromy representations of rank $r \ge 2$: if
$\prod_i a_i = 1$, then $\delta = (k - 2) r - \sum_i \lambda_i \ge 0$. -/
theorem scott_ineq_of_isIrreducible {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible)
    (hr : 2 ≤ finrank ℂ V) (a : Fin k → ℂˣ) (hprod : ∏ i : Fin k, a i = 1) : 0 ≤ ρ.defect a := by
  have : Nontrivial V := hirr.1
  let B : Fin k → V ≃ₗ[ℂ] V := fun i => scaleEquiv (a i)⁻¹ (ρ.mon i)
  have hBprod : (List.ofFn B).prod = 1 := by
    rw [list_prod_scaleEquiv, ρ.prod_eq_one, prod_inv_distrib, hprod, inv_one]
    ext x; simp [scaleEquiv_apply]
  have hAj : ∀ i x, ρ.mon i x = (a i : ℂ) • B i x :=
    fun i x => by simp [B, scaleEquiv_apply, smul_smul]
  let T : Fin k → End ℂ V := fun i => (B i : End ℂ V) - LinearMap.id
  have hnot0 : ¬ ∀ i, T i = 0 := fun hall => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rcases hirr.2 (ℂ ∙ v) (fun i w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hBi : B i v = v := sub_eq_zero.mp (congrArg (· v) (hall i))
      exact Submodule.mem_span_singleton.mpr ⟨c * (a i : ℂ), by
        rw [map_smul, hAj, hBi, smul_smul]⟩) with hb | ht
    · exact hv (Submodule.span_singleton_eq_bot.mp hb)
    · have hdim := finrank_span_singleton (K := ℂ) hv; rw [ht, finrank_top] at hdim; omega
  let W : Submodule ℂ V := ⨆ i : Fin k, LinearMap.range (T i)
  have hW_top : W = ⊤ := (hirr.2 W fun j x hx => by
    have hTx : T j x ∈ W := le_iSup (fun i => LinearMap.range (T i)) j ⟨x, rfl⟩
    have hBx : B j x ∈ W := by simpa [T] using W.add_mem hTx hx
    rw [hAj]; exact W.smul_mem _ hBx).resolve_left fun hb =>
      hnot0 fun i => LinearMap.ext fun x => by
        have h : T i x ∈ W := le_iSup (fun j => LinearMap.range (T j)) i ⟨x, rfl⟩
        rw [hb] at h; simpa using h
  let sumMap : (∀ i : Fin k, LinearMap.range (T i)) →ₗ[ℂ] V :=
    ⟨⟨fun w => ∑ i : Fin k, (w i : V), fun _ _ => sum_add_distrib⟩, fun _ _ => by simp [smul_sum]⟩
  have hsum_top : LinearMap.range sumMap = ⊤ :=
    eq_top_iff.mpr <| hW_top ▸ iSup_le fun i _ ⟨x, hx⟩ => ⟨Pi.single i ⟨T i x, x, rfl⟩, by
      rw [← hx]; change ∑ j : Fin k, (Pi.single (M := fun j => LinearMap.range (T j))
        i ⟨T i x, x, rfl⟩ j : V) = T i x
      rw [Fintype.sum_eq_single i fun j hji => by simp [Pi.single_eq_of_ne hji]]; simp⟩
  let Ψ : V →ₗ[ℂ] (∀ i : Fin k, LinearMap.range (T i)) :=
    LinearMap.pi fun i => LinearMap.rangeRestrict (T i) ∘ₗ (suffixProd B (i.1 + 1)).toLinearMap
  have hΨ_le : LinearMap.range Ψ ≤ LinearMap.ker sumMap := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; have h := sum_lt_sub_suffixProd B k le_rfl x
    rw [show ltFin k k = univ by ext j; simp [ltFin], suffixProd, List.drop_zero,
      suffixProd_of_ge B le_rfl, hBprod] at h; simpa [sumMap, Ψ, T] using h
  have hΨ_inj : Function.Injective Ψ := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx => by
    have hfix := suffixProd_eq_self_of_step B x fun i =>
      sub_eq_zero.mp (congrArg (fun f => (f i : V)) (LinearMap.mem_ker.mp hx))
    let K : Submodule ℂ V := ⨅ i : Fin k, LinearMap.ker (T i)
    have hKbot : K = ⊥ := (hirr.2 K fun j y hy => by
      have hBj : B j y = y := sub_eq_zero.mp ((Submodule.mem_iInf _).mp hy j)
      rw [hAj, hBj]; exact K.smul_mem _ hy).resolve_right
      fun ht => hnot0 fun i => LinearMap.ext fun y =>
        (Submodule.mem_iInf _).mp (show y ∈ K by rw [ht]; trivial) i
    exact hKbot ▸ (Submodule.mem_iInf _).mpr fun i => sub_eq_zero.mpr <| by
      simpa [hfix i.1 (Nat.le_of_lt i.2), hfix (i.1 + 1) i.2] using
        (congrArg (fun e : V ≃ₗ[ℂ] V => e x) (suffixProd_eq_mul_succ B i)).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  have hΨd : finrank ℂ V ≤ finrank ℂ (LinearMap.ker sumMap) :=
    (LinearMap.finrank_range_of_inj hΨ_inj) ▸ Submodule.finrank_mono hΨ_le
  rw [hsum_top, finrank_top, finrank_pi_fintype ℂ] at hrn
  have hrk : ∀ i : Fin k, finrank ℂ (LinearMap.range (T i)) + ρ.eigDim i (a i) = finrank ℂ V :=
    fun i => by
      rw [MonodromyRep.eigDim, show LinearMap.ker ((ρ.mon i : End ℂ V) - (a i : ℂ) • LinearMap.id) =
        LinearMap.ker (T i) by simpa [T, B] using (ker_scaleEquiv_sub_id (a i)⁻¹ (ρ.mon i)).symm]
      exact LinearMap.finrank_range_add_finrank_ker (T i)
  have hcast : (∑ i : Fin k, (finrank ℂ (LinearMap.range (T i)) : ℤ)) +
      (∑ i : Fin k, (ρ.eigDim i (a i) : ℤ)) = (k : ℤ) * (finrank ℂ V : ℤ) := by
    exact_mod_cast (show (∑ i : Fin k, finrank ℂ (LinearMap.range (T i))) +
      ∑ i : Fin k, ρ.eigDim i (a i) = k * finrank ℂ V by rw [← sum_add_distrib]; simp [hrk])
  have h2Z : 2 * (finrank ℂ V : ℤ) ≤ ∑ i : Fin k, (finrank ℂ (LinearMap.range (T i)) : ℤ) := by
    exact_mod_cast (by omega)
  rw [MonodromyRep.defect]; linarith

/-- For an irreducible representation of rank $r \ge 2$ with negative defect $\delta(\rho, a) < 0$,
the product of distinguished eigenvalues satisfies $\prod_i a_i \neq 1$, and every rank-1
convolution kernel with $\beta^{H_i} = a_i^{-1}$ has $\beta^T \neq 1$. -/
theorem principle_2_21_repaired {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : MonodromyRep k V) (hirr : ρ.IsIrreducible)
    (hr : 2 ≤ finrank ℂ V) (a : Fin k → ℂˣ) (hneg : ρ.defect a < 0) :
    (∏ i : Fin k, a i) ≠ 1 ∧ ∀ L : RankOneConvKernel k, (∀ i, L.βH i = (a i)⁻¹) → L.βT ≠ 1 := by
  have hne : (∏ i : Fin k, a i) ≠ 1 := fun h1 =>
    not_le_of_gt hneg (scott_ineq_of_isIrreducible ρ hirr hr a h1)
  refine ⟨hne, fun L hH => ?_⟩
  rw [show L.βT = ∏ i : Fin k, a i from L.prod_distinguishedEig.symm.trans <|
    prod_congr rfl fun i _ => by rw [RankOneConvKernel.distinguishedEig_def, hH i, inv_inv]]
  exact hne

/-! ### Part 4: Dettweiler–Reiter Algebraic Middle Convolution & Proposition 2.22 -/

section DettweilerReiter
variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ρ : MonodromyRep k V) (L : RankOneConvKernel k)

/-- Twisted local monodromy automorphisms $B_i = \beta^{H_i} A_i$. -/
def mcTwisted (i : Fin k) : V ≃ₗ[ℂ] V := scaleEquiv (L.βH i) (ρ.mon i)
private theorem prod_mcTwisted :
    (List.ofFn (mcTwisted ρ L)).prod = scaleEquiv L.βT⁻¹ (1 : V ≃ₗ[ℂ] V) := by
  change (List.ofFn fun i => scaleEquiv (L.βH i) (ρ.mon i)).prod = _
  rw [list_prod_scaleEquiv, ρ.prod_eq_one, L.prod_βH_eq_inv_βT]
private theorem mcTwisted_dual_eq (i : Fin k) :
    mcTwisted ρ.dual L.dual i = (mcTwisted ρ L i).symm.dualMap := by
  ext f v; rw [mcTwisted, scaleEquiv_apply, RankOneConvKernel.dual_βH, LinearEquiv.dualMap_apply,
    LinearMap.smul_apply, MonodromyRep.dual_mon_apply, mcTwisted, scaleEquiv_symm_apply, map_smul]
private def mcCoeff (i j : Fin k) : ℂ := if j ≤ i then (L.βT : ℂ) else 1
private theorem mcCoeff_dual_rel (j i : Fin k) :
    mcCoeff L j i = (L.βT : ℂ) * mcCoeff L.dual i j + if j = i then (L.βT : ℂ) - 1 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [mcCoeff, le_of_lt h, not_le.mpr h, ne_of_gt h]
  · simp [mcCoeff, Units.val_inv_eq_inv_val]
  · simp [mcCoeff, le_of_lt h, not_le.mpr h, ne_of_lt h, Units.val_inv_eq_inv_val]
private def mcDiffSum (s : Finset (Fin k)) (i : Fin k) : (Fin k → V) →ₗ[ℂ] V :=
  ∑ j ∈ s, (mcCoeff L i j • ((mcTwisted ρ L j : End ℂ V) - LinearMap.id)) ∘ₗ LinearMap.proj j
private def mcRowDiff (i : Fin k) : (Fin k → V) →ₗ[ℂ] V :=
  (((L.βT : ℂ) - 1) • LinearMap.proj i) + mcDiffSum ρ L univ i
private theorem mcRowDiff_apply (i : Fin k) (v : Fin k → V) : mcRowDiff ρ L i v =
    ((L.βT : ℂ) - 1) • v i + ∑ j : Fin k, mcCoeff L i j • (mcTwisted ρ L j (v j) - v j) := by
  simp [mcRowDiff, mcDiffSum]

/-- Lifted Dettweiler–Reiter automorphism $G_i \in GL(V^k)$. -/
def mcLift (i : Fin k) : (Fin k → V) ≃ₗ[ℂ] (Fin k → V) :=
  let off := mcDiffSum ρ L (univ.erase i) i
  have hoff : ∀ u v : Fin k → V, (∀ j ≠ i, u j = v j) → off u = off v := fun u v h => by
    simp only [off, mcDiffSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  have hrow : ∀ v : Fin k → V, v i + mcRowDiff ρ L i v =
      (L.βT : ℂ) • mcTwisted ρ L i (v i) + off v := fun v => by
    rw [mcRowDiff_apply, ← add_sum_erase _ _ (mem_univ i)]
    simp only [mcCoeff, le_refl, ↓reduceIte, sub_smul, one_smul, smul_sub, off, mcDiffSum,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe]; abel
  { toFun := fun v m => if m = i then v i + mcRowDiff ρ L i v else v m
    invFun := fun w m => if m = i then ((L.βT⁻¹ : ℂˣ) : ℂ) • (mcTwisted ρ L i).symm (w i - off w)
      else w m
    map_add' := fun _ _ => funext fun m => by
      dsimp only [Pi.add_apply]; split_ifs
      · rw [map_add]; abel
      · rfl
    map_smul' := fun _ _ => funext fun m => by
      dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
      · rw [map_smul, smul_add]
      · rfl
    left_inv := fun v => funext fun m => by
      let u : Fin k → V := fun l => if l = i then v i + mcRowDiff ρ L i v else v l
      change (if m = i then ((L.βT⁻¹ : ℂˣ) : ℂ) • (mcTwisted ρ L i).symm (u i - off u)
        else u m) = v m
      by_cases h : m = i
      · subst h
        simp only [↓reduceIte, hoff u v (fun j hj => by simp [u, hj])]
        simp [u, hrow, add_sub_cancel_right, map_smul, LinearEquiv.symm_apply_apply, smul_smul]
      · simp [u, h]
    right_inv := fun w => funext fun m => by
      let u : Fin k → V := fun l =>
        if l = i then ((L.βT⁻¹ : ℂˣ) : ℂ) • (mcTwisted ρ L i).symm (w i - off w) else w l
      change (if m = i then u i + mcRowDiff ρ L i u else u m) = w m
      by_cases h : m = i
      · subst h
        simp only [↓reduceIte, hrow u, hoff u w (fun j hj => by simp [u, hj])]
        simp [u, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
      · simp [u, h] }

private theorem mcLift_apply_self (i : Fin k) (v : Fin k → V) :
    mcLift ρ L i v i = v i + mcRowDiff ρ L i v := by simp [mcLift]
private theorem mcLift_apply_ne {i m : Fin k} (h : m ≠ i) (v : Fin k → V) :
    mcLift ρ L i v m = v m := by simp [mcLift, h]

/-- First invariant subspace $\mathcal{K} = \bigoplus_i \ker(B_i - 1) \subseteq V^k$. -/
def mcKernel : Submodule ℂ (Fin k → V) where
  carrier := { v | ∀ i : Fin k, mcTwisted ρ L i (v i) = v i }
  add_mem' hu hv i := by simp [map_add, hu i, hv i]
  zero_mem' i := by simp
  smul_mem' _ _ hv i := by simp [map_smul, hv i]

private def mcDiagEmb : V →ₗ[ℂ] (Fin k → V) :=
  LinearMap.pi fun i => (suffixProd (mcTwisted ρ L) (i.1 + 1)).toLinearMap
/-- Second invariant subspace $\mathcal{L} = \mathrm{im}(\iota) \subseteq V^k$. -/
def mcDiag : Submodule ℂ (Fin k → V) := LinearMap.range (mcDiagEmb ρ L)
/-- Combined invariant subspace $\mathcal{K} + \mathcal{L} \subseteq V^k$. -/
abbrev mcSub : Submodule ℂ (Fin k → V) := mcKernel ρ L ⊔ mcDiag ρ L

private theorem sum_mcCoeff_split (i : Fin k) (f : Fin k → V) :
    ∑ j : Fin k, mcCoeff L i j • f j =
      (L.βT : ℂ) • (∑ j ∈ ltFin k (i.1 + 1), f j) + ∑ j ∈ geFin k (i.1 + 1), f j := by
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin k => j.1 < i.1 + 1), smul_sum]; congr 1
  · exact sum_congr rfl fun j hj => by
      simp [mcCoeff, show j ≤ i from Nat.le_of_lt_succ (mem_filter.mp hj).2]
  · exact sum_congr rfl fun j hj => by
      simp [mcCoeff, show ¬ j ≤ i from fun h => (mem_filter.mp hj).2 (Nat.lt_succ_of_le h)]

private theorem mcRowDiff_of_mem_mcKernel {v : Fin k → V} (hv : v ∈ mcKernel ρ L) (i : Fin k) :
    mcRowDiff ρ L i v = ((L.βT : ℂ) - 1) • v i := by
  rw [mcRowDiff_apply]; simp [show ∀ j, mcTwisted ρ L j (v j) = v j from hv]

private theorem mcRowDiff_mcDiagEmb (i : Fin k) (x : V) :
    mcRowDiff ρ L i (mcDiagEmb ρ L x) = 0 := by
  rw [mcRowDiff_apply, sum_mcCoeff_split]
  simp only [mcDiagEmb, LinearMap.pi_apply, LinearEquiv.coe_coe]
  rw [sum_lt_sub_suffixProd _ (i.1 + 1) i.2 x, sum_ge_sub_suffixProd _ i.2 x, sub_smul, one_smul,
    smul_sub, show (L.βT : ℂ) • suffixProd (mcTwisted ρ L) 0 x = x by
      rw [suffixProd, List.drop_zero, prod_mcTwisted, scaleEquiv_apply]; simp [smul_smul]]; abel

private theorem mcLift_mcDiagEmb (i : Fin k) (x : V) :
    mcLift ρ L i (mcDiagEmb ρ L x) = mcDiagEmb ρ L x := funext fun m => by
  by_cases h : m = i; · subst h; rw [mcLift_apply_self, mcRowDiff_mcDiagEmb, add_zero]
  · rw [mcLift_apply_ne ρ L h]

private theorem prod_mcLift_apply (v : Fin k → V) :
    (List.ofFn (mcLift ρ L)).prod v = (L.βT : ℂ) • v +
      mcDiagEmb ρ L ((L.βT : ℂ) • ∑ l : Fin k, (mcTwisted ρ L l (v l) - v l)) := by
  let x := (L.βT : ℂ) • ∑ l : Fin k, (mcTwisted ρ L l (v l) - v l)
  suffices h : ∀ m ≤ k, ∀ j : Fin k, suffixProd (mcLift ρ L) m v j =
      if j.1 < m then v j else (L.βT : ℂ) • v j + mcDiagEmb ρ L x j by
    ext j; simpa [suffixProd, x] using h 0 (Nat.zero_le k) j
  intro m hm; obtain ⟨d, hd⟩ : ∃ d, k - m = d := ⟨k - m, rfl⟩
  induction d generalizing m with
  | zero => intro j; rw [suffixProd_of_ge _ (by omega : k ≤ m)]; simp [show j.1 < m by omega]
  | succ d ih =>
    have hm_lt : m < k := by omega
    let i : Fin k := ⟨m, hm_lt⟩; have hstep := ih (m + 1) (by omega) (by omega)
    let w := suffixProd (mcLift ρ L) (m + 1) v
    have hmul : suffixProd (mcLift ρ L) m v = mcLift ρ L i w := by
      simpa [i, w] using congrArg (fun e : (Fin k → V) ≃ₗ[ℂ] (Fin k → V) => e v)
        (suffixProd_eq_mul_succ (mcLift ρ L) i)
    intro j; rw [hmul]; by_cases hji : j = i
    · subst hji; rw [mcLift_apply_self, mcRowDiff_apply, sum_mcCoeff_split]
      let S1 := ∑ l ∈ ltFin k (m + 1), (mcTwisted ρ L l (v l) - v l)
      let S2 := ∑ l ∈ geFin k (m + 1), (mcTwisted ρ L l (v l) - v l)
      have h1 : ∑ l ∈ ltFin k (m + 1), (mcTwisted ρ L l (w l) - w l) = S1 :=
        sum_congr rfl fun l hl => by
          rw [show w l = v l by simpa [w, (mem_filter.mp hl).2] using hstep l]
      have h2 : ∑ l ∈ geFin k (m + 1), (mcTwisted ρ L l (w l) - w l) =
          (L.βT : ℂ) • S2 + (mcDiagEmb ρ L x i - x) := by
        rw [sum_congr rfl (fun l hl => by
          rw [show w l = (L.βT : ℂ) • v l + mcDiagEmb ρ L x l by
              simpa [w, (mem_filter.mp hl).2] using hstep l,
            map_add, map_smul, add_sub_add_comm, ← smul_sub]), sum_add_distrib, ← smul_sum]
        exact congrArg _ (sum_ge_sub_suffixProd (mcTwisted ρ L) (by omega) x)
      have hsum : (L.βT : ℂ) • S1 + (L.βT : ℂ) • S2 = x := by
        rw [← smul_add, sum_filter_add_sum_filter_not]
      rw [show w i = v i by simpa [w, i] using hstep i]
      change v i + (((L.βT : ℂ) - 1) • v i + ((L.βT : ℂ) • _ + _)) = _
      rw [h1, h2]; simp only [i, lt_irrefl, ↓reduceIte, sub_smul, one_smul]
      rw [show v i + ((L.βT : ℂ) • v i - v i + ((L.βT : ℂ) • S1 + ((L.βT : ℂ) • S2 +
        (mcDiagEmb ρ L x i - x)))) = (L.βT : ℂ) • v i + ((L.βT : ℂ) • S1 + (L.βT : ℂ) • S2) +
        (mcDiagEmb ρ L x i - x) by abel, hsum]; abel
    · rw [mcLift_apply_ne ρ L hji]; have hne : j.1 ≠ m := fun h => hji (Fin.ext h)
      simpa [w, show j.1 < m + 1 ↔ j.1 < m by omega] using hstep j

/-- Underlying quotient vector space $MC(\rho, L) = V^k / (\mathcal{K} + \mathcal{L})$. -/
abbrev MCSpace : Type _ := (Fin k → V) ⧸ mcSub ρ L

private def mcQuotLift (i : Fin k) : MCSpace ρ L ≃ₗ[ℂ] MCSpace ρ L :=
  have hS : ∀ f : (Fin k → V) ≃ₗ[ℂ] (Fin k → V), (∀ u ∈ mcKernel ρ L, f u ∈ mcKernel ρ L) →
      (∀ x, f (mcDiagEmb ρ L x) = mcDiagEmb ρ L x) → mcSub ρ L ≤ (mcSub ρ L).comap f.toLinearMap :=
    fun f hK hD v hv => by
      obtain ⟨u, hu, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
      exact Submodule.mem_sup.mpr ⟨_, hK u hu, _, ⟨x, rfl⟩, by
        change _ = f _; rw [map_add, hD]⟩
  have hfwd := hS (mcLift ρ L i) (fun u hu m => by
    by_cases h : m = i
    · subst h; rw [mcLift_apply_self, mcRowDiff_of_mem_mcKernel ρ L hu, map_add, map_smul, hu m]
    · rw [mcLift_apply_ne ρ L h, hu m]) (mcLift_mcDiagEmb ρ L i)
  have hinv := hS (mcLift ρ L i).symm (fun u hu => by
    let u' : Fin k → V := fun m => if m = i then ((L.βT⁻¹ : ℂˣ) : ℂ) • u i else u m
    have hmem : u' ∈ mcKernel ρ L := fun j => by
      by_cases hj : j = i; · subst hj; simp [u', map_smul, hu j]
      · simp [u', hj, hu j]
    rwa [show (mcLift ρ L i).symm u = u' from (mcLift ρ L i).injective <| by
      rw [LinearEquiv.apply_symm_apply]; ext m; by_cases h : m = i
      · subst h; rw [mcLift_apply_self, mcRowDiff_of_mem_mcKernel ρ L hmem, sub_smul, one_smul,
          add_sub_cancel]; simp [u', smul_smul]
      · simp [mcLift_apply_ne ρ L h, u', h]])
    (fun x => (mcLift ρ L i).symm_apply_eq.mpr (mcLift_mcDiagEmb ρ L i x).symm)
  LinearEquiv.ofLinearMap (Submodule.mapQ _ _ (mcLift ρ L i).toLinearMap hfwd)
    (Submodule.mapQ _ _ (mcLift ρ L i).symm.toLinearMap hinv)
    (LinearMap.ext fun q => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [Submodule.mapQ_apply])
    (LinearMap.ext fun q => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [Submodule.mapQ_apply])

/-- **Dettweiler–Reiter Algebraic Middle Convolution** $MC(\rho, L)$ as a monodromy representation
on the quotient space `MCSpace ρ L`. -/
def middleConv : MonodromyRep k (MCSpace ρ L) where
  mon i := scaleEquiv (L.βV i) (mcQuotLift ρ L i)
  prod_eq_one := by
    rw [list_prod_scaleEquiv, L.prod_βV_eq_inv_βT]; refine LinearEquiv.ext fun q => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) q
    change ((L.βT⁻¹ : ℂˣ) : ℂ) • ((List.ofFn (mcQuotLift ρ L)).prod (Submodule.mkQ _ v)) = _
    have hmem : mcDiagEmb ρ L ((L.βT : ℂ) • ∑ l : Fin k, (mcTwisted ρ L l (v l) - v l)) ∈
        mcSub ρ L := Submodule.mem_sup_right ⟨_, rfl⟩
    rw [List.ofFn_eq_map, ← list_prod_map_comm (Submodule.mkQ (mcSub ρ L)) (mcLift ρ L)
        (mcQuotLift ρ L) (fun _ _ => rfl), ← List.ofFn_eq_map, prod_mcLift_apply, map_add,
      Submodule.mkQ_apply (mcSub ρ L) (mcDiagEmb ρ L _),
      (Submodule.Quotient.mk_eq_zero (mcSub ρ L)).mpr hmem,
      add_zero, map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl

/-- **Rank Formula for Middle Convolution**: whenever $\beta^T \neq 1$,
$\dim MC(\rho, L) = \dim V + \delta(\rho, \alpha)$. -/
theorem finrank_middleConv [FiniteDimensional ℂ V] (hT : L.βT ≠ 1) :
    (finrank ℂ (MCSpace ρ L) : ℤ) = (finrank ℂ V : ℤ) + ρ.defect L.distinguishedEig := by
  have hk : 0 < k := L.pos_of_βT_ne_one hT
  have hdisj : Disjoint (mcKernel ρ L) (mcDiag ρ L) := Submodule.disjoint_def.mpr <| by
    rintro v hvK ⟨x, rfl⟩
    have hx0 : ((L.βT⁻¹ : ℂˣ) : ℂ) • x = x := by
      simpa [suffixProd, prod_mcTwisted, scaleEquiv_apply] using
        suffixProd_eq_self_of_step (mcTwisted ρ L) x hvK 0 (Nat.zero_le k)
    have hx : x = 0 := (smul_eq_zero.mp (by
      rw [sub_smul, Units.val_one, one_smul, hx0, sub_self])).resolve_left
      fun h => hT (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h)))
    simp [hx]
  have hq := Submodule.finrank_quotient_add_finrank (mcSub ρ L)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (mcKernel ρ L) (mcDiag ρ L)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have hdim_diag : finrank ℂ (mcDiag ρ L) = finrank ℂ V :=
    LinearMap.finrank_range_of_inj fun _ _ hxy => by
      simpa [mcDiagEmb, suffixProd_of_ge _ (by omega : k ≤ k - 1 + 1)] using
        congrFun hxy ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let eK : mcKernel ρ L ≃ₗ[ℂ]
      ∀ i : Fin k, LinearMap.ker ((mcTwisted ρ L i : End ℂ V) - LinearMap.id) :=
    ⟨⟨⟨fun v i => ⟨v.1 i, by simp [v.2 i]⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun w => ⟨fun i => (w i).1, fun i => sub_eq_zero.mp (w i).2⟩, fun _ => rfl, fun _ => rfl⟩
  have hdim_K : finrank ℂ (mcKernel ρ L) = ∑ i : Fin k, ρ.eigDim i (L.distinguishedEig i) := by
    rw [eK.finrank_eq, finrank_pi_fintype]
    exact sum_congr rfl fun i _ => by rw [MonodromyRep.eigDim, mcTwisted, ker_scaleEquiv_sub_id,
      RankOneConvKernel.distinguishedEig_def]
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsup, hdim_K,
    hdim_diag] at hq
  have hqZ : (finrank ℂ (MCSpace ρ L) : ℤ) +
      ((∑ i : Fin k, (ρ.eigDim i (L.distinguishedEig i) : ℤ)) + (finrank ℂ V : ℤ)) =
      (k : ℤ) * (finrank ℂ V : ℤ) := by exact_mod_cast hq
  rw [MonodromyRep.defect]; linarith

/-! #### Pairing Operator, Equivariant Duality & Quadratic Preservation (Proposition 2.22) -/

private def mcPairingOp : (Fin k → V) →ₗ[ℂ] (Fin k → V) :=
  LinearMap.pi fun j => (((mcTwisted ρ L j).symm : End ℂ V) - LinearMap.id) ∘ₗ mcRowDiff ρ L j

private theorem ker_mcPairingOp (hT : L.βT ≠ 1) :
    LinearMap.ker (mcPairingOp ρ L) = mcSub ρ L := by
  refine le_antisymm (fun v hv => ?_) (sup_le (fun v hv => by
      rw [LinearMap.mem_ker]; ext j; simp [mcPairingOp, mcRowDiff_of_mem_mcKernel ρ L hv j,
        map_smul, (mcTwisted ρ L j).symm_apply_eq.mpr (hv j).symm])
    (fun _ ⟨x, hx⟩ => by
      rw [← hx, LinearMap.mem_ker]; ext j; simp [mcPairingOp, mcRowDiff_mcDiagEmb]))
  rw [LinearMap.mem_ker] at hv; let d : Fin k → V := fun j => mcRowDiff ρ L j v
  have hdK : d ∈ mcKernel ρ L := fun j => by
    simpa [d, mcPairingOp] using (congrArg (mcTwisted ρ L j) (sub_eq_zero.mp (congrFun hv j))).symm
  have hlam : (L.βT : ℂ) - 1 ≠ 0 := fun h => hT (Units.ext (sub_eq_zero.mp h))
  let c : ℂ := ((L.βT : ℂ) - 1)⁻¹; let u : Fin k → V := v - c • d
  have hufix : ∀ j : Fin k, mcLift ρ L j u = u := fun j => by
    have hd0 : mcRowDiff ρ L j u = 0 := by
      rw [map_sub, map_smul, mcRowDiff_of_mem_mcKernel ρ L hdK j, smul_smul]
      simp [c, d, inv_mul_cancel₀ hlam]
    ext m; by_cases h : m = j; · subst h; rw [mcLift_apply_self, hd0, add_zero]
    · rw [mcLift_apply_ne ρ L h]
  have hpu : (List.ofFn (mcLift ρ L)).prod u = u := by
    rw [List.ofFn_eq_map]
    simpa using (list_prod_map_comm (LinearMap.toSpanSingleton ℂ (Fin k → V) u)
      (fun _ => (1 : ℂ ≃ₗ[ℂ] ℂ)) (mcLift ρ L) (fun i _ => by simp [map_smul, hufix i])
      (List.finRange k) 1).symm
  have huL : u ∈ mcDiag ρ L := by
    have hp := prod_mcLift_apply ρ L u; rw [hpu] at hp
    let x := (L.βT : ℂ) • ∑ l : Fin k, (mcTwisted ρ L l (u l) - u l)
    have h1 := congrArg (fun w => c • w) (show ((L.βT : ℂ) - 1) • u = -mcDiagEmb ρ L x by
      rw [sub_smul, one_smul]; exact eq_neg_of_add_eq_zero_left (by
        simpa [x, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          sub_eq_zero.mpr hp.symm))
    rw [smul_smul, inv_mul_cancel₀ hlam, one_smul] at h1
    exact ⟨-c • x, by simpa [map_smul, neg_smul] using h1.symm⟩
  rw [show v = c • d + u by simp [u]]
  exact Submodule.add_mem_sup ((mcKernel ρ L).smul_mem c hdK) huL

private def mcRawPairing : (Fin k → V) →ₗ[ℂ] (Fin k → Dual ℂ V) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v φ => ∑ j : Fin k, φ j (mcPairingOp ρ L v j))
    (fun _ _ _ => by simp [map_add, sum_add_distrib]) (fun _ _ _ => by simp [map_smul, mul_sum])
    (fun _ _ _ => by simp [sum_add_distrib]) (fun _ _ _ => by simp [mul_sum])

private theorem mcRawPairing_adjoint (v : Fin k → V) (φ : Fin k → Dual ℂ V) :
    mcRawPairing ρ L v φ = (L.βT : ℂ) * ∑ i : Fin k, mcPairingOp ρ.dual L.dual φ i (v i) := by
  let B := mcTwisted ρ L; let dv i := B i (v i) - v i
  let dφ j := mcTwisted ρ.dual L.dual j (φ j) - φ j; have hBd := mcTwisted_dual_eq ρ L
  have hL : mcRawPairing ρ L v φ = (∑ j : Fin k, ((L.βT : ℂ) - 1) * dφ j (v j)) +
      ∑ j : Fin k, ∑ i : Fin k, mcCoeff L j i * dφ j (dv i) := by
    change ∑ j : Fin k, φ j (mcPairingOp ρ L v j) = _; rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show φ j (mcPairingOp ρ L v j) = dφ j (mcRowDiff ρ L j v) by
      simp [mcPairingOp, dφ, hBd, LinearEquiv.dualMap_apply, map_sub], mcRowDiff_apply]
    simp [dv, B, map_add, map_sum, map_smul, smul_eq_mul]
  have hR : (L.βT : ℂ) * ∑ i : Fin k, mcPairingOp ρ.dual L.dual φ i (v i) =
      (∑ i : Fin k, (1 - (L.βT : ℂ)) * φ i (dv i)) +
      ∑ j : Fin k, ∑ i : Fin k, ((L.βT : ℂ) * mcCoeff L.dual i j) * dφ j (dv i) := by
    rw [mul_sum, sum_comm, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [show mcPairingOp ρ.dual L.dual φ i (v i) = mcRowDiff ρ.dual L.dual i φ (dv i) by
      simp [mcPairingOp, dv, B, hBd, LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, map_sub],
      mcRowDiff_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      show (∑ j : Fin k, mcCoeff L.dual i j • dφ j) (dv i) =
        ∑ j : Fin k, mcCoeff L.dual i j * dφ j (dv i) by simp,
      mul_add, mul_sum, ← mul_assoc, RankOneConvKernel.dual_βT, Units.val_inv_eq_inv_val]
    congr 1; · field_simp [L.βT.ne_zero]
    · exact sum_congr rfl fun j _ => by ring
  rw [hL, hR, show ∑ j : Fin k, ∑ i : Fin k, mcCoeff L j i * dφ j (dv i) =
      (∑ j : Fin k, ∑ i : Fin k, ((L.βT : ℂ) * mcCoeff L.dual i j) * dφ j (dv i)) +
      ∑ j : Fin k, ((L.βT : ℂ) - 1) * dφ j (dv j) by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    simp only [mcCoeff_dual_rel L j, add_mul, sum_add_distrib]; congr 1; simp [ite_mul],
    ← add_assoc, add_right_comm]
  congr 1; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
  have hdiag : dφ j (v j) + dφ j (dv j) = -φ j (dv j) := by
    rw [← map_add, show v j + dv j = B j (v j) by simp [dv]]
    simp [dφ, dv, B, hBd, LinearEquiv.dualMap_apply, map_sub]
  linear_combination ((L.βT : ℂ) - 1) * hdiag

private theorem mcRawPairing_mcLift (m : Fin k) (v : Fin k → V) (φ : Fin k → Dual ℂ V) :
    mcRawPairing ρ L (mcLift ρ L m v) (mcLift ρ.dual L.dual m φ) = mcRawPairing ρ L v φ := by
  let r := mcRowDiff ρ L m v; let r' := mcRowDiff ρ.dual L.dual m φ; let B := mcTwisted ρ L
  let e : Fin k → V := Pi.single m r; let e' : Fin k → Dual ℂ V := Pi.single m r'
  have hv : mcLift ρ L m v = v + e := funext fun l => by
    by_cases h : l = m <;> simp [mcLift, h, e, r]
  have hφ : mcLift ρ.dual L.dual m φ = φ + e' := funext fun l => by
    by_cases h : l = m <;> simp [mcLift, h, e', r']
  have h1 : mcRawPairing ρ L e φ = (L.βT : ℂ) * r' (B m r - r) := by
    rw [mcRawPairing_adjoint, Fintype.sum_eq_single m fun i h => by simp [e, Pi.single_eq_of_ne h]]
    simp [e, mcPairingOp, mcTwisted_dual_eq, LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply,
      map_sub, B, r']
  have h2 : mcRawPairing ρ L v e' = r' ((B m).symm r - r) := by
    change ∑ j : Fin k, e' j (mcPairingOp ρ L v j) = _
    rw [Fintype.sum_eq_single m fun j h => by simp [e', Pi.single_eq_of_ne h]]
    simp [e', mcPairingOp, B, r]
  have h3 : mcRawPairing ρ L e e' =
      (L.βT : ℂ) * r' r - r' ((B m).symm r) - (L.βT : ℂ) * r' (B m r) + r' r := by
    change ∑ j : Fin k, e' j (mcPairingOp ρ L e j) = _
    rw [Fintype.sum_eq_single m fun j h => by simp [e', Pi.single_eq_of_ne h]]
    have hrm : mcRowDiff ρ L m e = (L.βT : ℂ) • B m r - r := by
      rw [mcRowDiff_apply, Fintype.sum_eq_single m fun j h => by simp [e, Pi.single_eq_of_ne h]]
      simp [e, mcCoeff, sub_smul, smul_sub, B]
    simp [e', mcPairingOp, hrm, map_sub, map_smul, LinearEquiv.symm_apply_apply, B]; ring
  rw [hv, hφ, map_add (mcRawPairing ρ L), LinearMap.add_apply, map_add, map_add, h1, h2, h3,
    map_sub, map_sub]; ring

/-- Descended bilinear pairing $MC(\rho, L) \times MC(\rho^\vee, L^\vee) \to \mathbb{C}$. -/
def mcPairing (hT : L.βT ≠ 1) : MCSpace ρ L →ₗ[ℂ] MCSpace ρ.dual L.dual →ₗ[ℂ] ℂ :=
  Submodule.liftQ (mcSub ρ L) (LinearMap.flip (Submodule.liftQ (mcSub ρ.dual L.dual)
      (LinearMap.flip (mcRawPairing ρ L)) fun φ hφ =>
        LinearMap.mem_ker.mpr <| LinearMap.ext fun v => by
          have hk : mcPairingOp ρ.dual L.dual φ = 0 := by
            rwa [← LinearMap.mem_ker, ker_mcPairingOp ρ.dual L.dual (by simp [hT])]
          change mcRawPairing ρ L v φ = 0; simp [mcRawPairing_adjoint, hk]))
    fun v hv => LinearMap.mem_ker.mpr <| LinearMap.ext fun q => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hk : mcPairingOp ρ L v = 0 := by rwa [← LinearMap.mem_ker, ker_mcPairingOp ρ L hT]
      change mcRawPairing ρ L v φ = 0; simp [mcRawPairing, hk]

/-- Dual isomorphism (linear equivalence): $MC(\rho^\vee, L^\vee) \simeq_\mathbb{C}
MC(\rho, L)^\vee$ whenever $\beta^T \neq 1$. -/
noncomputable def mcDualEquiv [FiniteDimensional ℂ V] (hT : L.βT ≠ 1) :
    MCSpace ρ.dual L.dual ≃ₗ[ℂ] Dual ℂ (MCSpace ρ L) :=
  LinearEquiv.ofBijective (mcPairing ρ L hT).flip <| by
    have hΦ : Function.Injective (mcPairing ρ L hT).flip :=
      LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq => by
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero,
          ← ker_mcPairingOp ρ.dual L.dual (by simp [hT]), LinearMap.mem_ker]; ext i x
        have h0 : mcRawPairing ρ L (Pi.single (M := fun _ => V) i x) φ = 0 := by
          simpa [mcPairing] using congrArg (fun f : Dual ℂ _ =>
            f (Submodule.Quotient.mk (Pi.single (M := fun _ => V) i x))) (LinearMap.mem_ker.mp hq)
        rw [mcRawPairing_adjoint, mul_eq_zero] at h0
        have hs := h0.resolve_left L.βT.ne_zero
        rw [Fintype.sum_eq_single i fun l h => by simp [Pi.single_eq_of_ne h]] at hs; simpa using hs
    have hΨ : Function.Injective (mcPairing ρ L hT) :=
      LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, ← ker_mcPairingOp ρ L hT,
          LinearMap.mem_ker]; ext i
        refine (bijective_dual_eval ℂ V).1 <| (LinearMap.ext fun f => ?_).trans (map_zero _).symm
        have h0 : mcRawPairing ρ L v (Pi.single (M := fun _ => Dual ℂ V) i f) = 0 := by
          simpa [mcPairing] using congrArg (fun g : Dual ℂ _ =>
            g (Submodule.Quotient.mk (Pi.single (M := fun _ => Dual ℂ V) i f)))
            (LinearMap.mem_ker.mp hq)
        change ∑ l : Fin k, Pi.single (M := fun _ => Dual ℂ V) i f l (mcPairingOp ρ L v l) = 0 at h0
        rw [Fintype.sum_eq_single i fun l h => by simp [Pi.single_eq_of_ne h]] at h0; simpa using h0
    have hfin : finrank ℂ (MCSpace ρ.dual L.dual) = finrank ℂ (Dual ℂ (MCSpace ρ L)) := by
      rw [Subspace.dual_finrank_eq]; exact le_antisymm
        (by simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hΦ)
        (by simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hΨ)
    exact ⟨hΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ⟩

@[simp] theorem mcDualEquiv_apply [FiniteDimensional ℂ V] (hT : L.βT ≠ 1)
    (x : MCSpace ρ.dual L.dual) (y : MCSpace ρ L) :
    mcDualEquiv ρ L hT x y = mcPairing ρ L hT y x := (rfl)

/-- Equivariance of `mcDualEquiv` for all local monodromies, yielding
$MC(\rho^\vee, L^\vee) \cong MC(\rho, L)^\vee$. -/
theorem mcDualEquiv_equivariant [FiniteDimensional ℂ V] (hT : L.βT ≠ 1) (i : Fin k)
    (x : MCSpace ρ.dual L.dual) :
    mcDualEquiv ρ L hT ((middleConv ρ.dual L.dual).mon i x) =
      (middleConv ρ L).dual.mon i (mcDualEquiv ρ L hT x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ.dual L.dual) x
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := ((middleConv ρ L).mon i).surjective y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) z
  rw [mcDualEquiv_apply, MonodromyRep.dual_mon_apply, LinearEquiv.symm_apply_apply,
    mcDualEquiv_apply]
  change mcRawPairing ρ L ((L.βV i : ℂ) • mcLift ρ L i v)
      ((((L.βV i)⁻¹ : ℂˣ) : ℂ) • mcLift ρ.dual L.dual i φ) = mcRawPairing ρ L v φ
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mcRawPairing_mcLift]
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem flip_mcTwisted_eq (hQ : L.IsQuadratic) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ i x y, B (ρ.mon i x) (ρ.mon i y) = B x y) (i : Fin k) (x : V) :
    B.flip (mcTwisted ρ L i x) = mcTwisted ρ.dual L.dual i (B.flip x) := by
  ext y; have hBy := hB i ((ρ.mon i).symm y) x; rw [LinearEquiv.apply_symm_apply] at hBy
  have hHi : (L.βH i)⁻¹ = L.βH i := congrArg (·.βH i) hQ
  change B y ((L.βH i : ℂ) • ρ.mon i x) = (((L.βH i)⁻¹ : ℂˣ) : ℂ) • B ((ρ.mon i).symm y) x
  rw [map_smul, hBy, hHi]

/-- Induced bilinear form on $MC(\rho, L)$ from a $\rho$-invariant bilinear form $B$ and
quadratic kernel $L$. -/
def mcBilinForm (hT : L.βT ≠ 1) (hQ : L.IsQuadratic) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ i x y, B (ρ.mon i x) (ρ.mon i y) = B x y) : LinearMap.BilinForm ℂ (MCSpace ρ L) :=
  have hθ := flip_mcTwisted_eq ρ L hQ B hB
  let Θ : (Fin k → V) →ₗ[ℂ] (Fin k → Dual ℂ V) := LinearMap.pi fun j => B.flip ∘ₗ LinearMap.proj j
  have hsub : mcSub ρ L ≤ (mcSub ρ.dual L.dual).comap Θ :=
    sup_le (fun w hw => Submodule.mem_sup_left fun i => by
        change mcTwisted ρ.dual L.dual i (B.flip (w i)) = B.flip (w i); rw [← hθ i, hw i])
      (fun _ ⟨x, hx⟩ => by
        rw [← hx]; refine Submodule.mem_sup_right ⟨B.flip x, funext fun j => ?_⟩
        change suffixProd (mcTwisted ρ.dual L.dual) (j.1 + 1) (B.flip x) =
          B.flip (suffixProd (mcTwisted ρ L) (j.1 + 1) x)
        simp only [suffixProd, List.ofFn_eq_map, ← List.map_drop]
        exact (list_prod_map_comm B.flip _ _ hθ _ x).symm)
  (mcPairing ρ L hT).compl₂ (Submodule.mapQ _ _ Θ hsub)

/-- Quadratic preservation with sign flip: if $\rho$ preserves a nondegenerate
$\varepsilon$-symmetric form $B$ and $L$ is quadratic with $\beta^T \neq 1$, then $MC(\rho, L)$
preserves the nondegenerate $(-\varepsilon)$-symmetric form `mcBilinForm`. -/
theorem middleConv_preservesEpsSymmForm (hT : L.βT ≠ 1) (hQ : L.IsQuadratic) {ε : ℤˣ}
    {B : LinearMap.BilinForm ℂ V} (hB : ρ.PreservesEpsSymmForm ε B) :
    (middleConv ρ L).PreservesEpsSymmForm (-ε) (mcBilinForm ρ L hT hQ B hB.inv) := by
  have hTneg : L.βT = -1 := hQ.βT_eq_neg_one hT; have hθ := flip_mcTwisted_eq ρ L hQ B hB.inv
  have hθ_inv : ∀ i x, B.flip ((mcTwisted ρ L i).symm x) =
      (mcTwisted ρ.dual L.dual i).symm (B.flip x) := fun i x =>
    (mcTwisted ρ.dual L.dual i).injective (by
      rw [LinearEquiv.apply_symm_apply, ← hθ i, LinearEquiv.apply_symm_apply])
  have hθ_row : ∀ i v, B.flip (mcRowDiff ρ L i v) =
      mcRowDiff ρ.dual L.dual i (fun l => B.flip (v l)) := fun i v => by
    rw [mcRowDiff_apply, mcRowDiff_apply, map_add, map_smul, map_sum, RankOneConvKernel.dual_βT,
      hTneg]; simp only [inv_neg, inv_one]; congr 1
    exact sum_congr rfl fun j _ => by rw [map_smul, map_sub, hθ]; simp [mcCoeff, hTneg]
  have hsymm : ∀ x y, mcBilinForm ρ L hT hQ B hB.inv y x =
      ((-ε : ℤˣ) : ℂ) * mcBilinForm ρ L hT hQ B hB.inv x y := fun x y => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) y
    change mcRawPairing ρ L w (fun l => B.flip (v l)) =
      ((-ε : ℤˣ) : ℂ) * mcRawPairing ρ L v (fun l => B.flip (w l))
    rw [mcRawPairing_adjoint, congrArg Units.val hTneg,
      show ∑ i : Fin k, mcPairingOp ρ.dual L.dual (fun l => B.flip (v l)) i (w i) =
          ((ε : ℤˣ) : ℂ) * mcRawPairing ρ L v (fun l => B.flip (w l)) by
        change _ = ((ε : ℤˣ) : ℂ) * ∑ i : Fin k, B (mcPairingOp ρ L v i) (w i)
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [show mcPairingOp ρ.dual L.dual (fun l => B.flip (v l)) i = B.flip (mcPairingOp ρ L v i)
          by simp [mcPairingOp, map_sub, hθ_inv, hθ_row]]; exact hB.symm _ _]
    push_cast; ring
  have hsepL : (mcBilinForm ρ L hT hQ B hB.inv).SeparatingLeft := fun x hx => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) x
    rw [Submodule.Quotient.mk_eq_zero, ← ker_mcPairingOp ρ L hT, LinearMap.mem_ker]
    ext i; refine hB.nondegenerate.1 _ fun u => ?_
    have h0 : ∑ l : Fin k, B (mcPairingOp ρ L v l) (Pi.single (M := fun _ => V) i u l) = 0 := by
      simpa [mcBilinForm, mcPairing, mcRawPairing] using
        hx (Submodule.Quotient.mk (p := mcSub ρ L) (Pi.single (M := fun _ => V) i u))
    rw [Fintype.sum_eq_single i fun l h => by simp [Pi.single_eq_of_ne h]] at h0; simpa using h0
  refine ⟨⟨hsepL, fun y hy => hsepL y fun x => by rw [hsymm x y, hy x, mul_zero]⟩, hsymm, ?_⟩
  intro i x y; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (mcSub ρ L) y
  have hVsq : (L.βV i : ℂ) * (L.βV i : ℂ) = 1 := by
    simpa [sq] using congrArg Units.val ((L.isQuadratic_iff.mp hQ).2.1 i)
  have hG : (fun l => B.flip (((L.βV i : ℂ) • mcLift ρ L i w) l)) =
      (L.βV i : ℂ) • mcLift ρ.dual L.dual i (fun l => B.flip (w l)) := funext fun l => by
    by_cases h : l = i; · subst h; simp [mcLift_apply_self, map_smul, map_add, hθ_row]
    · simp [mcLift_apply_ne _ _ h, map_smul]
  change mcRawPairing ρ L ((L.βV i : ℂ) • mcLift ρ L i v)
      (fun l => B.flip (((L.βV i : ℂ) • mcLift ρ L i w) l)) =
    mcRawPairing ρ L v (fun l => B.flip (w l))
  rw [hG, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mcRawPairing_mcLift]
  linear_combination hVsq * mcRawPairing ρ L v (fun l => B.flip (w l))

/-- Quadratic preservation corollary: if $\rho$ and $L$ are quadratic with $\beta^T \neq 1$, then
$MC(\rho, L)$ is quadratic. -/
theorem middleConv_isQuadratic (hT : L.βT ≠ 1) (hQ : L.IsQuadratic) (hρ : ρ.IsQuadratic) :
    (middleConv ρ L).IsQuadratic :=
  let ⟨ε, B, hB⟩ := hρ
  ⟨-ε, mcBilinForm ρ L hT hQ B hB.inv, middleConv_preservesEpsSymmForm ρ L hT hQ hB⟩
end DettweilerReiter

/-! ### Part 5: Explicit Irreducible Witnesses & Compiled-Source Discrepancy Counterexamples -/

/-- Quadratic rank-1 convolution kernel on 3 punctures with $\beta^H = \beta^V = (1, 1, -1)$
and $\beta^T = -1 \neq 1$. -/
def quadKernel3 : RankOneConvKernel 3 :=
  ⟨![1, 1, -1], ![1, 1, -1], -1, by simp [Fin.prod_univ_three], by simp [Fin.prod_univ_three]⟩

/-- Standard symplectic form $\omega(x, y) = x_0 y_1 - x_1 y_0$ on $\mathbb{C}^2$. -/
def symplecticForm2 : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

private def mkSL2 (a b c d : ℂ) (h : a * d - b * c = 1) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  invFun v := ![d * v 0 - b * v 1, -c * v 0 + a * v 1]
  map_add' _ _ := funext fun i => by fin_cases i <;> simp <;> ring
  map_smul' _ _ := funext fun i => by fin_cases i <;> simp <;> ring
  left_inv v := funext fun i => by
    fin_cases i; · change d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1) = v 0
                   linear_combination v 0 * h
    · change -c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1) = v 1; linear_combination v 1 * h
  right_inv v := funext fun i => by
    fin_cases i; · change a * (d * v 0 - b * v 1) + b * (-c * v 0 + a * v 1) = v 0
                   linear_combination v 0 * h
    · change c * (d * v 0 - b * v 1) + d * (-c * v 0 + a * v 1) = v 1; linear_combination v 1 * h

private theorem mkSL2_symp {a b c d : ℂ} (h : a * d - b * c = 1) (x y : Fin 2 → ℂ) :
    symplecticForm2 (mkSL2 a b c d h x) (mkSL2 a b c d h y) = symplecticForm2 x y := by
  simp [symplecticForm2, mkSL2]; linear_combination (x 0 * y 1 - x 1 * y 0) * h

private theorem eigDim_eq_one_fin2 {k : ℕ} (ρ : MonodromyRep k (Fin 2 → ℂ)) (i : Fin k) (a : ℂˣ)
    (v0 w : Fin 2 → ℂ) (hv0 : v0 ≠ 0) (h0 : ρ.mon i v0 = (a : ℂ) • v0)
    (hw : ρ.mon i w ≠ (a : ℂ) • w) : ρ.eigDim i a = 1 := by
  let K := LinearMap.ker ((ρ.mon i : End ℂ (Fin 2 → ℂ)) - (a : ℂ) • LinearMap.id)
  have h1 : 1 ≤ finrank ℂ K := by
    rw [← finrank_span_singleton (K := ℂ) hv0]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      simp [K, h0])))
  have hlt : finrank ℂ K < 2 := by
    have hne : K ≠ ⊤ := fun ht => hw (sub_eq_zero.mp (show w ∈ K by rw [ht]; trivial))
    simpa [finrank_fin_fun] using Submodule.finrank_lt hne
  change finrank ℂ K = 1; omega

/-- Explicit irreducible symplectic ($SL_2(\mathbb{C}) = Sp_2(\mathbb{C})$) monodromy triple
$A_0 = \bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$,
$A_1 = \bigl(\begin{smallmatrix}1&0\\-4&1\end{smallmatrix}\bigr)$,
$A_2 = \bigl(\begin{smallmatrix}1&-1\\4&-3\end{smallmatrix}\bigr)$ with $A_0 A_1 A_2 = I$. -/
def legendreRep : MonodromyRep 3 (Fin 2 → ℂ) :=
  let A0 := mkSL2 1 1 0 1 (by norm_num); let A1 := mkSL2 1 0 (-4) 1 (by norm_num)
  let A2 := mkSL2 1 (-1) 4 (-3) (by norm_num)
  ⟨![A0, A1, A2], LinearEquiv.ext fun v => funext fun i => by
    change A0 (A1 (A2 v)) i = v i; fin_cases i <;> simp [A0, A1, A2, mkSL2] <;> ring⟩

/-- Joint intended-domain witness and `sec/2_minchar.tex:408` discrepancy counterexample. -/
theorem erratum_408_distPart_plus_delta_i_ne_newRank :
    legendreRep.IsIrreducible ∧ legendreRep.PreservesEpsSymmForm (-1) symplecticForm2 ∧
    quadKernel3.IsQuadratic ∧ quadKernel3.βT ≠ 1 ∧
    (∀ i : Fin 3, legendreRep.eigDim i (quadKernel3.distinguishedEig i) = 1) ∧
    legendreRep.defect quadKernel3.distinguishedEig = -1 ∧
    finrank ℂ (MCSpace legendreRep quadKernel3) = 1 ∧
    (middleConv legendreRep quadKernel3).IsQuadratic ∧
    (∀ i : Fin 3, (2 : ℤ) + (legendreRep.eigDim i (quadKernel3.distinguishedEig i) : ℤ) ≠
      (2 : ℤ) + legendreRep.defect quadKernel3.distinguishedEig) := by
  have hQ : quadKernel3.IsQuadratic := quadKernel3.isQuadratic_iff.mpr
    ⟨fun i => by fin_cases i <;> simp [quadKernel3],
      fun i => by fin_cases i <;> simp [quadKernel3], by simp [quadKernel3]⟩
  have hT : quadKernel3.βT ≠ 1 := fun h => by
    have := congrArg Units.val h; norm_num [quadKernel3] at this
  have hsep : symplecticForm2.SeparatingLeft := fun x hx => funext fun j => by
    fin_cases j; · simpa [symplecticForm2] using hx ![0, 1]
    · simpa [symplecticForm2] using hx ![1, 0]
  have hsymm : ∀ x y, symplecticForm2 y x = ((-1 : ℤˣ) : ℂ) * symplecticForm2 x y :=
    fun _ _ => by simp [symplecticForm2]; ring
  have hSymp : legendreRep.PreservesEpsSymmForm (-1) symplecticForm2 :=
    ⟨⟨hsep, fun y hy => hsep y fun x => by rw [hsymm x y, hy x, mul_zero]⟩, hsymm,
      fun i x y => by fin_cases i <;> exact mkSL2_symp (by norm_num) x y⟩
  have hirr : legendreRep.IsIrreducible := ⟨inferInstance, fun W hW => by
    by_cases hbot : W = ⊥; · exact Or.inl hbot
    · right; rw [eq_top_iff]; obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have he0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
        by_cases hv1 : v 1 = 0
        · have hv0' : v 0 ≠ 0 := fun h => hv0 (funext fun j => by fin_cases j <;> assumption)
          convert W.smul_mem (v 0)⁻¹ hvW using 1
          ext j; fin_cases j <;> simp [hv1, inv_mul_cancel₀ hv0']
        · convert W.smul_mem (v 1)⁻¹ (W.sub_mem (hW 0 v hvW) hvW) using 1
          ext j; fin_cases j
          · change (1 : ℂ) = (v 1)⁻¹ * (1 * v 0 + 1 * v 1 - v 0)
            rw [one_mul, one_mul, add_sub_cancel_left, inv_mul_cancel₀ hv1]
          · change (0 : ℂ) = (v 1)⁻¹ * (0 * v 0 + 1 * v 1 - v 1); simp
      have he1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
        convert W.smul_mem (-4 : ℂ)⁻¹ (W.sub_mem (hW 1 _ he0) he0) using 1
        ext j; fin_cases j <;> simp [legendreRep, mkSL2]
      intro u _; rw [show u = u 0 • (![1, 0] : Fin 2 → ℂ) + u 1 • (![0, 1] : Fin 2 → ℂ) by
        ext j; fin_cases j <;> simp]; exact W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)⟩
  have heig : ∀ i : Fin 3, legendreRep.eigDim i (quadKernel3.distinguishedEig i) = 1 := fun i => by
    fin_cases i
    · exact eigDim_eq_one_fin2 _ 0 _ ![1, 0] ![0, 1] (fun h => one_ne_zero (congrFun h 0))
        (funext fun j => by fin_cases j <;> simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def])
        (fun h => by have := congrFun h 0; simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def] at this)
    · exact eigDim_eq_one_fin2 _ 1 _ ![0, 1] ![1, 0] (fun h => one_ne_zero (congrFun h 1))
        (funext fun j => by fin_cases j <;> simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def])
        (fun h => by have := congrFun h 1; simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def] at this)
    · exact eigDim_eq_one_fin2 _ 2 _ ![1, 2] ![1, 0] (fun h => one_ne_zero (congrFun h 0))
        (funext fun j => by fin_cases j <;> simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def] <;> norm_num)
        (fun h => by have := congrFun h 0; simp [legendreRep, mkSL2, quadKernel3,
          RankOneConvKernel.distinguishedEig_def] at this; norm_num at this)
  have hdef : legendreRep.defect quadKernel3.distinguishedEig = -1 := by
    rw [MonodromyRep.defect, finrank_fin_fun, Fin.sum_univ_three]; simp [heig]
  have hfin : finrank ℂ (MCSpace legendreRep quadKernel3) = 1 := by
    have h := finrank_middleConv legendreRep quadKernel3 hT; rw [finrank_fin_fun, hdef] at h; omega
  exact ⟨hirr, hSymp, hQ, hT, heig, hdef, hfin,
    middleConv_isQuadratic legendreRep quadKernel3 hT hQ ⟨-1, symplecticForm2, hSymp⟩,
    fun i => by rw [heig i, hdef]; norm_num⟩

/-- Explicit irreducible rank-3 monodromy triple: $A_0 = \mathrm{diag}(1, 2, 1/2)$,
$A_1$ the 3-cycle $(v_2, v_0, v_1)$, and $A_2 = (A_0 A_1)^{-1}$. -/
noncomputable def irredRep3 : MonodromyRep 3 (Fin 3 → ℂ) :=
  let A0 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨⟨fun v => ![v 0, 2 * v 1, (2 : ℂ)⁻¹ * v 2],
        fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp <;> ring⟩,
      fun v => ![v 0, (2 : ℂ)⁻¹ * v 1, 2 * v 2],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  let A1 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨⟨fun v => ![v 2, v 0, v 1], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩, fun v => ![v 1, v 2, v 0],
      fun _ => funext fun i => by fin_cases i <;> simp,
      fun _ => funext fun i => by fin_cases i <;> simp⟩
  ⟨![A0, A1, (A0 * A1).symm], LinearEquiv.ext fun v => funext fun i =>
    congrFun ((A0 * A1).apply_symm_apply v) i⟩

/-- Counterexample showing that an irreducible rank-3 representation can have nonnegative defect
$\delta = 0$ and $\beta^T = 1$ for every rank-1 kernel with $\beta^{H_i} = 1$. -/
theorem erratum_415_irred_defect_nonneg :
    irredRep3.IsIrreducible ∧ finrank ℂ (Fin 3 → ℂ) = 3 ∧
    (∀ i : Fin 3, irredRep3.eigDim i 1 = 1) ∧ irredRep3.defect (fun _ => 1) = 0 ∧
    ¬ (irredRep3.defect (fun _ => 1) < 0) ∧
    ∀ L : RankOneConvKernel 3, (∀ i : Fin 3, L.βH i = 1) → L.βT = 1 := by
  have hirr : irredRep3.IsIrreducible := ⟨inferInstance, fun W hW => by
    by_cases hbot : W = ⊥; · exact Or.inl hbot
    · right; rw [eq_top_iff]; obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let v1 := irredRep3.mon 0 v; let v2 := irredRep3.mon 0 v1
      have hlin : ∀ c2 c1 c0 : ℂ, c2 • v2 + c1 • v1 + c0 • v ∈ W := fun c2 c1 c0 =>
        W.add_mem (W.add_mem (W.smul_mem c2 (hW 0 _ (hW 0 _ hvW)))
          (W.smul_mem c1 (hW 0 _ hvW))) (W.smul_mem c0 hvW)
      have hrot : ∀ j : Fin 3, irredRep3.mon 1 (Pi.single j (1 : ℂ)) = Pi.single (j + 1) 1 :=
        fun j => by fin_cases j <;> ext l <;> fin_cases l <;> simp [irredRep3]
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, v j ≠ 0 := by
        by_contra h; exact hv0 (funext fun l => Classical.not_not.mp fun hnl => h ⟨l, hnl⟩)
      have hproj : v j • Pi.single j (1 : ℂ) ∈ W := by
        fin_cases j
        · convert hlin (-2) 5 (-2) using 1; ext l; fin_cases l <;> simp [v2, v1, irredRep3] <;> ring
        · convert hlin (2 / 3) (-1) (1 / 3) using 1
          ext l; fin_cases l <;> simp [v2, v1, irredRep3] <;> ring
        · convert hlin (4 / 3) (-4) (8 / 3) using 1
          ext l; fin_cases l <;> simp [v2, v1, irredRep3] <;> ring
      have hej : Pi.single j (1 : ℂ) ∈ W := by
        have h := W.smul_mem (v j)⁻¹ hproj; rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at h
      have he1 : Pi.single (j + 1) (1 : ℂ) ∈ W := hrot j ▸ hW 1 _ hej
      have he2 : Pi.single (j + 2) (1 : ℂ) ∈ W := by
        have h : Pi.single (j + 1 + 1) (1 : ℂ) ∈ W := hrot (j + 1) ▸ hW 1 _ he1
        rwa [add_assoc] at h
      have hall : ∀ l : Fin 3, Pi.single l (1 : ℂ) ∈ W := fun l => by
        fin_cases j <;> fin_cases l <;> assumption
      intro u _
      rw [show u = ∑ l : Fin 3, u l • Pi.single l (1 : ℂ) by ext l; simp [Pi.single_apply]]
      exact W.sum_mem fun l _ => W.smul_mem _ (hall l)⟩
  have h1D : ∀ (i : Fin 3) (v0 : Fin 3 → ℂ), v0 0 = 1 →
      (∀ v, irredRep3.mon i v = v ↔ ∃ c : ℂ, c • v0 = v) → irredRep3.eigDim i 1 = 1 :=
    fun i v0 hv0 hker => by
      rw [MonodromyRep.eigDim, show LinearMap.ker _ = ℂ ∙ v0 by
        ext v; simpa [LinearMap.mem_ker, sub_eq_zero, Submodule.mem_span_singleton] using hker v]
      exact finrank_span_singleton (fun h => one_ne_zero (hv0 ▸ congrFun h 0))
  have heig : ∀ i : Fin 3, irredRep3.eigDim i 1 = 1 := fun i => by
    fin_cases i
    · exact h1D 0 ![1, 0, 0] rfl fun v => ⟨fun h => ⟨v 0, by
        have h1 : v 1 = 0 := by
          have := congrFun h 1; simp [irredRep3] at this; linear_combination this
        have h2 : v 2 = 0 := by
          have := congrFun h 2; simp [irredRep3] at this; linear_combination -2 * this
        ext l; fin_cases l <;> simp [h1, h2]⟩,
      fun ⟨c, hc⟩ => by rw [← hc]; ext l; fin_cases l <;> simp [irredRep3]⟩
    · exact h1D 1 ![1, 1, 1] rfl fun v => ⟨fun h => ⟨v 0, by
        have h0 : v 2 = v 0 := by simpa [irredRep3] using congrFun h 0
        have h1 : v 0 = v 1 := by simpa [irredRep3] using congrFun h 1
        ext l; fin_cases l <;> simp [h0, h1]⟩,
      fun ⟨c, hc⟩ => by rw [← hc]; ext l; fin_cases l <;> simp [irredRep3]⟩
    · exact h1D 2 ![1, 2, 1] rfl fun v => by
        rw [show irredRep3.mon 2 = (irredRep3.mon 0 * irredRep3.mon 1).symm from rfl,
          LinearEquiv.symm_apply_eq, eq_comm]
        exact ⟨fun h => ⟨v 0, by
            have h0 : v 2 = v 0 := by simpa [irredRep3] using congrFun h 0
            have h1 : 2 * v 0 = v 1 := by simpa [irredRep3] using congrFun h 1
            ext l; fin_cases l <;> simp [h0, ← h1, mul_comm]⟩,
          fun ⟨c, hc⟩ => by rw [← hc]; ext l; fin_cases l <;> simp [irredRep3] <;> ring⟩
  have hdef : irredRep3.defect (fun _ => 1) = 0 := by
    rw [MonodromyRep.defect, finrank_fin_fun, Fin.sum_univ_three]; simp [heig]
  exact ⟨hirr, finrank_fin_fun ℂ, heig, hdef, by omega, fun L hH => by simpa [hH] using L.rel_H⟩

end Papers.arxiv_2602_16877
