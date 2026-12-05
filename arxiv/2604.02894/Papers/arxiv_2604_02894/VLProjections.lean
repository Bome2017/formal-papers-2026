module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.FishySetup

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_02894.KneserLemmas
import Papers.arxiv_2604_02894.Lem3dim

/-!
# Projection Weights, Stabilizer Rigidity, and Lifting Prototype Fishy Projections

This module formalizes projection weights along linear epimorphisms onto low-dimensional spaces,
their Kneser stabilizer rigidity on tight three-term triples, and the lifting of prototype fishy
projections to `VL`-sets from Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite
vector spaces II"* (`arXiv:2604.02894`), under standard Lean axioms:

1. **Fibers and projection weights**: `fiberSet` ($A^\phi_P = A \cap \phi^{-1}(P)$) and
   `projWeight` ($f^A_\phi(P) = |A \cap \phi^{-1}(P)| / 5^{n - 3}$), together with nonnegativity,
   summation over the codomain, and invariance under linear automorphisms.
2. **Stabilizer rigidity on tight triples**: `cor_1500` proving that if points
   $P, Q, R = P + \varepsilon Q$ have weights in $\{1, 2, 3, 4\}$ summing to $6$, then
   $A^\phi_P$, $A^\phi_Q$, and $A^\phi_R$ share a common $(n - 3)$-dimensional stabilizer
   subspace $K \le \ker(\phi)$ and each is a union of $f^A_\phi(X)$ translates of $K$.
3. **Lifting prototype fishy weights to `VL`-sets**: `lem_VL` and `lem_VL_comp_equiv` showing that
   any sum-free set $A \subseteq \mathbb{F}_5^n$ with $f^A_\phi = f_\tau$ (or $f_\tau \circ \psi$)
   for $\tau \in \{\alpha, \beta, \gamma\}$ is a `VL`-set.

## Source correspondence

- `VL-configurations.tex`:
  - `\label{sec:overview}`: `fiberSet`, `projWeight`, `sum_projWeight_eq`,
    `projWeight_comp_linearEquiv`
  - `\label{lem:1500}`: `cor_1500`
  - `\label{lem:VL}`: `lem_VL`, `lem_VL_comp_equiv`

## Formalization notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Fiber Sets and Projection Weights -/

/-- The fiber subset $A^\phi_P = A \cap \phi^{-1}(\{P\})$ of $A$ over a point $P$ along $\phi$. -/
def fiberSet {V W : Type*} (A : Set V) (φ : V → W) (P : W) : Set V :=
  A ∩ (φ ⁻¹' {P})

/-- Definitional unfolding of `fiberSet`. -/
theorem fiberSet_def {V W : Type*} (A : Set V) (φ : V → W) (P : W) :
    fiberSet A φ P = A ∩ (φ ⁻¹' {P}) := by rfl

/-- Membership characterization for `fiberSet`. -/
@[simp]
theorem mem_fiberSet_iff {V W : Type*} {A : Set V} {φ : V → W} {P : W} {x : V} :
    x ∈ fiberSet A φ P ↔ x ∈ A ∧ φ x = P := by rfl

/-- The normalized projection weight $f^A_\phi(P) = |A \cap \phi^{-1}(P)| / 5^{n - 3}$ associated
with a subset $A \subseteq \mathbb{F}_5^n$ and a linear map
$\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^m$. -/
noncomputable def projWeight {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5)) (P : Fin m → ZMod 5) : ℝ :=
  ((fiberSet A φ P).ncard : ℝ) / (5 : ℝ) ^ ((n : ℤ) - 3)

/-- Function-level unfolding of `projWeight`. -/
theorem projWeight_def {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5)) :
    projWeight A φ = fun P ↦ ((fiberSet A φ P).ncard : ℝ) / (5 : ℝ) ^ ((n : ℤ) - 3) := by rfl

/-- Pointwise evaluation formula for `projWeight`. -/
@[simp]
theorem projWeight_apply {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5)) (P : Fin m → ZMod 5) :
    projWeight A φ P = ((fiberSet A φ P).ncard : ℝ) / (5 : ℝ) ^ ((n : ℤ) - 3) := by rfl

/-- Every value of `projWeight` is nonnegative. -/
theorem projWeight_nonneg {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5)) (P : Fin m → ZMod 5) :
    0 ≤ projWeight A φ P := by
  rw [projWeight_apply]; exact div_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le

private lemma sum_ncard_fiberSet_eq {V W : Type*} [Finite V] [Fintype W]
    (A : Set V) (φ : V → W) : ∑ P : W, (fiberSet A φ P).ncard = A.ncard := by
  classical
  let Af : Finset V := (Set.toFinite A).toFinset
  have hAf : (Af : Set V) = A := (Set.toFinite A).coe_toFinset
  have hcard := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Af) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hA_card : A.ncard = Af.card := by rw [← hAf, Set.ncard_coe_finset]
  have hterm : ∀ P : W, (Af.filter fun x ↦ φ x = P).card = (fiberSet A φ P).ncard := fun P ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext x
    simp only [Finset.mem_coe, Finset.mem_filter, mem_fiberSet_iff, ← hAf]
  rw [hA_card, hcard]; exact (Finset.sum_congr rfl fun P _ ↦ hterm P).symm

/-- The sum of `projWeight A φ P` over all $P \in \mathbb{F}_5^m$ equals $|A| / 5^{n - 3}$. -/
theorem sum_projWeight_eq {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5)) :
    ∑ P : Fin m → ZMod 5, projWeight A φ P = (A.ncard : ℝ) / (5 : ℝ) ^ ((n : ℤ) - 3) := by
  simp_rw [projWeight_apply, ← Finset.sum_div, ← Nat.cast_sum, sum_ncard_fiberSet_eq]

/-- Postcomposing $\phi$ with a linear automorphism $e$ of $\mathbb{F}_5^m$ precomposes
`projWeight A φ` with $e^{-1}$. -/
theorem projWeight_comp_linearEquiv {n m : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin m → ZMod 5))
    (e : (Fin m → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    projWeight A (e.toLinearMap.comp φ) = projWeight A φ ∘ e.symm := by
  ext P; simp only [Function.comp_apply, projWeight_apply]
  have hfib : fiberSet A (e.toLinearMap.comp φ) P = fiberSet A φ (e.symm P) := by
    ext x; simp only [mem_fiberSet_iff, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact and_congr_right fun _ ↦ (e.toEquiv.eq_symm_apply (x := P) (y := φ x)).symm
  rw [hfib]

/-! ### 2. Kernel Parametrization and Dimension Bounds -/

private lemma prime_five : Nat.Prime 5 := by decide

private lemma finrank_ker_codim2_and_le {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ) :
    2 ≤ n ∧ Module.finrank (ZMod 5) (LinearMap.ker φ) = n - 2 := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrk
  exact ⟨by omega, by omega⟩

private lemma exists_ker_emb {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ) :
    ∃ ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5),
      Function.Injective ι ∧ LinearMap.range ι = LinearMap.ker φ := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hdim : Module.finrank (ZMod 5) (LinearMap.ker φ) =
      Module.finrank (ZMod 5) (Fin (n - 2) → ZMod 5) := by
    rw [(finrank_ker_codim2_and_le hφ).2, Module.finrank_fin_fun]
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨(LinearMap.ker φ).subtype.comp e.symm.toLinearMap,
    Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext v; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (e.symm w).2,
    fun hv ↦ ⟨e ⟨v, hv⟩, congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)⟩⟩

private def posPull {n : ℕ} (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    (A : Set (Fin n → ZMod 5)) (u : Fin n → ZMod 5) : Set (Fin (n - 2) → ZMod 5) :=
  {w | u + ι w ∈ A}

private lemma image_posPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)}
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (fun w ↦ u + ι w) '' posPull ι A u = fiberSet A φ P := by
  ext x; simp only [Set.mem_image, posPull, Set.mem_ofPred_eq, mem_fiberSet_iff]
  refine ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ hw, ?_⟩, fun ⟨hxA, hxP⟩ ↦ ?_⟩
  · have h0 : φ (ι w) = 0 := LinearMap.mem_ker.mp (hι_range ▸ LinearMap.mem_range_self ι w)
    rw [← hwx, map_add, hu, h0, add_zero]
  · have hker : x - u ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, map_sub, hxP, hu, sub_self]
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hι_range.symm ▸ hker)
    exact ⟨w, by rwa [hw, add_sub_cancel], by rw [hw, add_sub_cancel]⟩

private lemma ncard_posPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)} (hι_inj : Function.Injective ι)
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (posPull ι A u).ncard = (fiberSet A φ P).ncard := by
  have hinj : Function.Injective fun w ↦ u + ι w := fun _ _ h ↦ hι_inj (add_left_cancel h)
  rw [← image_posPull hι_range A hu, Set.ncard_image_of_injective _ hinj]

private lemma disjoint_posPull_add {n : ℕ} (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (u₁ u₂ : Fin n → ZMod 5) :
    Disjoint (posPull ι A u₁ + posPull ι A u₂) (posPull ι A (u₁ + u₂)) := by
  rw [Set.disjoint_left]; rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩ hw₃
  have hsum : (u₁ + ι w₁) + (u₂ + ι w₂) = (u₁ + u₂) + ι (w₁ + w₂) := by rw [map_add]; abel
  exact hA hw₁ hw₂ (hsum ▸ hw₃)

private lemma ncard_preimage_singleton_fin2 {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    (P : Fin 2 → ZMod 5) : (φ ⁻¹' {P}).ncard = 5 ^ (n - 2) := by
  obtain ⟨ι, hι_inj, hι_range⟩ := exists_ker_emb hφ
  obtain ⟨u, hu⟩ := hφ P
  have huniv : fiberSet Set.univ φ P = φ ⁻¹' {P} := Set.univ_inter _
  have hpull : posPull ι Set.univ u = Set.univ := Set.eq_univ_of_forall fun _ ↦ trivial
  rw [← huniv, ← ncard_posPull hι_inj hι_range Set.univ hu, hpull, Set.ncard_univ,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma three_le_of_projWeight_ne {n : ℕ} {A : Set (Fin n → ZMod 5)}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {P : Fin 2 → ZMod 5} (h0 : projWeight A φ P ≠ 0) (h5 : projWeight A φ P ≠ 5) : 3 ≤ n := by
  have hn2 := (finrank_ker_codim2_and_le hφ).1
  by_contra hlt
  have hn_eq : n = 2 := by omega
  subst hn_eq
  have hle : (fiberSet A φ P).ncard ≤ 1 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
      (ncard_preimage_singleton_fin2 hφ P)
  rcases (by omega : (fiberSet A φ P).ncard = 0 ∨ (fiberSet A φ P).ncard = 1) with hc | hc
  · exact h0 (by rw [projWeight_apply, hc]; norm_num)
  · exact h5 (by rw [projWeight_apply, hc]; norm_num)

private lemma ncard_fiberSet_of_projWeight_eq_nat {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {P : Fin 2 → ZMod 5} {k : ℕ} (hk : projWeight A φ P = (k : ℝ)) :
    (fiberSet A φ P).ncard = k * 5 ^ (n - 3) := by
  rw [projWeight_apply, show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast] at hk
  have hpos : (0 : ℝ) < (5 : ℝ) ^ (n - 3) := by positivity
  have hmul := (div_eq_iff hpos.ne').mp hk
  exact_mod_cast (show ((fiberSet A φ P).ncard : ℝ) = ((k * 5 ^ (n - 3) : ℕ) : ℝ) by
    push_cast; exact hmul)

/-! ### 3. Stabilizer Rigidity on Tight Triples -/

private lemma ncard_preimage_set_functional {ℓ : ℕ}
    (ψ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hψ : Function.Surjective ψ)
    (S : Set (ZMod 5)) :
    (ψ ⁻¹' S).ncard = S.ncard * 5 ^ (ℓ - 1) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨v₀, hv₀⟩ := hψ 1
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrk
  let g : ZMod 5 × LinearMap.ker ψ → Fin ℓ → ZMod 5 := fun p ↦ p.1 • v₀ + (p.2 : Fin ℓ → ZMod 5)
  have hg_ψ : ∀ p, ψ (g p) = p.1 := fun p ↦ by
    simp [g, map_add, map_smul, hv₀, LinearMap.mem_ker.mp p.2.2]
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    have h1 : p.1 = q.1 := by rw [← hg_ψ p, hpq, hg_ψ q]
    exact Prod.ext h1 (Subtype.ext (add_left_cancel (a := q.1 • v₀) (by simpa [g, h1] using hpq)))
  have himg : g '' (S ×ˢ Set.univ) = ψ ⁻¹' S := by
    ext x; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage]
    refine ⟨fun ⟨p, hpS, hpx⟩ ↦ hpx ▸ (hg_ψ p).symm ▸ hpS, fun hxS ↦ ?_⟩
    have hker : x - ψ x • v₀ ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hv₀, smul_eq_mul, mul_one, sub_self]
    exact ⟨(ψ x, ⟨x - ψ x • v₀, hker⟩), hxS, add_sub_cancel _ _⟩
  rw [← himg, Set.ncard_image_of_injective _ hg_inj, Set.ncard_prod, Set.ncard_univ,
    Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod]
  congr 2; omega

private lemma fiber_stabilizer_and_cosets {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)} (hι_inj : Function.Injective ι)
    (hι_range : LinearMap.range ι = LinearMap.ker φ)
    (ψ : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hψ : Function.Surjective ψ)
    {A : Set (Fin n → ZMod 5)} {u : Fin n → ZMod 5} {X : Fin 2 → ZMod 5} (hu : φ u = X)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hcard : (posPull ι A u).ncard = k * 5 ^ ((n - 2) - 1))
    (himg : (ψ '' posPull ι A u).ncard = k) :
    let K : Submodule (ZMod 5) (Fin n → ZMod 5) := Submodule.map ι (LinearMap.ker ψ)
    AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ X) = K.toAddSubgroup ∧
      ∃ S : Finset (Fin n → ZMod 5),
        S.card = k ∧ fiberSet A φ X = ⋃ v ∈ S, v +ᵥ (K : Set (Fin n → ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  intro K
  have hpre : (ψ ⁻¹' (ψ '' posPull ι A u)).ncard = (posPull ι A u).ncard := by
    rw [ncard_preimage_set_functional ψ hψ, himg, hcard]
  have hT_eq : posPull ι A u = ψ ⁻¹' (ψ '' posPull ι A u) :=
    Set.eq_of_subset_of_ncard_le (Set.subset_preimage_image ψ _) hpre.le (Set.toFinite _)
  have hact : ∀ z, ψ z = 0 → ∀ x ∈ fiberSet A φ X, ι z + x ∈ fiberSet A φ X := by
    intro z hz x hx
    rw [← image_posPull hι_range A hu] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨z + w, ?_, by dsimp only; rw [map_add]; abel⟩
    rw [hT_eq] at hw ⊢; simpa [map_add, hz] using hw
  have hstab : AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ X) = K.toAddSubgroup := by
    ext g; rw [AddAction.mem_stabilizer_iff]
    change g +ᵥ fiberSet A φ X = fiberSet A φ X ↔ g ∈ K
    refine ⟨fun hg ↦ ?_, fun ⟨z, hz, hgz⟩ ↦ ?_⟩
    · obtain ⟨w₀, hw₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcard]; positivity)
      have hx₀ : u + ι w₀ ∈ fiberSet A φ X := by
        rw [← image_posPull hι_range A hu]; exact ⟨w₀, hw₀, rfl⟩
      have hgx₀ : g + (u + ι w₀) ∈ fiberSet A φ X := by rw [← hg]; exact ⟨_, hx₀, rfl⟩
      have hg_ker : g ∈ LinearMap.ker φ := by
        have h2 := (mem_fiberSet_iff.mp hgx₀).2
        rw [map_add, (mem_fiberSet_iff.mp hx₀).2] at h2
        exact LinearMap.mem_ker.mpr (by simpa using h2)
      obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp (hι_range.symm ▸ hg_ker)
      refine ⟨z, LinearMap.mem_ker.mpr ?_, rfl⟩
      by_contra hz0
      have himg_univ : ψ '' posPull ι A u = Set.univ := by
        ext c; simp only [Set.mem_univ, iff_true, Set.mem_image]
        let m : ℕ := ((c - ψ w₀) * (ψ z)⁻¹).val
        have hm := nsmul_mem (AddAction.mem_stabilizer_iff.mpr hg) m
        have hm_fib : m • ι z + (u + ι w₀) ∈ fiberSet A φ X := by
          rw [← AddAction.mem_stabilizer_iff.mp hm]; exact ⟨_, hx₀, rfl⟩
        rw [show m • ι z + (u + ι w₀) = u + ι (m • z + w₀) by rw [← map_nsmul, map_add]; abel]
          at hm_fib
        refine ⟨m • z + w₀, (mem_fiberSet_iff.mp hm_fib).1, ?_⟩
        rw [map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
          mul_assoc, inv_mul_cancel₀ hz0, mul_one, sub_add_cancel]
      have h5 : (ψ '' posPull ι A u).ncard = 5 := by rw [himg_univ, Set.ncard_univ, Nat.card_zmod]
      omega
    · subst hgz; ext x; rw [Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hact z hz y hy,
        fun hx ↦ ⟨ι (-z) + x, hact (-z) (by simp [LinearMap.mem_ker.mp hz]) x hx,
          by simp [vadd_eq_add]⟩⟩
  classical
  let If : Finset (ZMod 5) := (Set.toFinite (ψ '' posPull ι A u)).toFinset
  have hIf : (If : Set (ZMod 5)) = ψ '' posPull ι A u := (Set.toFinite _).coe_toFinset
  let sec : ZMod 5 → Fin (n - 2) → ZMod 5 := Function.surjInv hψ
  have hsec : ∀ c, ψ (sec c) = c := Function.surjInv_eq hψ
  have hinj : Function.Injective fun c ↦ u + ι (sec c) :=
    fun _ _ h ↦ Function.LeftInverse.injective hsec (hι_inj (add_left_cancel h))
  refine ⟨hstab, If.image fun c ↦ u + ι (sec c), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset, hIf, himg]
  · rw [← image_posPull hι_range A hu]
    ext x; simp only [Set.mem_image, Set.mem_iUnion, exists_prop, Finset.mem_image,
      Set.mem_vadd_set, vadd_eq_add, K, SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨u + ι (sec (ψ w)), ⟨ψ w, (Set.Finite.mem_toFinset _).mpr ⟨w, hw, rfl⟩, rfl⟩,
        ι (w - sec (ψ w)), ⟨w - sec (ψ w), by rw [map_sub, hsec, sub_self], rfl⟩, ?_⟩
      rw [map_sub]; abel
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨sec c + z, ?_, by rw [map_add]; abel⟩
      rw [hT_eq, Set.mem_preimage, ← hIf, map_add, hsec, hz, add_zero]; exact hc

private lemma mem_one_two_three_four_iff {r : ℝ} :
    r ∈ ({1, 2, 3, 4} : Set ℝ) ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ r = (k : ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨k, hk1, hk4, hr⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by omega, by omega, by norm_num⟩
    · exact ⟨2, by omega, by omega, by norm_num⟩
    · exact ⟨3, by omega, by omega, by norm_num⟩
    · exact ⟨4, by omega, by omega, by norm_num⟩
  · subst hr
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> norm_num

private def stabSubmodule {n : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (P : Fin 2 → ZMod 5) :
    Submodule (ZMod 5) (Fin n → ZMod 5) :=
  AddSubgroup.toZModSubmodule 5 (AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P))

private def TripleRigid {n : ℕ} (A : Set (Fin n → ZMod 5))
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (P Q R : Fin 2 → ZMod 5) : Prop :=
  3 ≤ n ∧ stabSubmodule A φ P ≤ LinearMap.ker φ ∧
  Module.finrank (ZMod 5) (stabSubmodule A φ P) = n - 3 ∧
  AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ Q) =
    AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ∧
  AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ R) =
    AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ∧
  ∀ X ∈ ({P, Q, R} : Set (Fin 2 → ZMod 5)),
    ∃ S : Finset (Fin n → ZMod 5), (S.card : ℝ) = projWeight A φ X ∧
      fiberSet A φ X = ⋃ v ∈ S, v +ᵥ (stabSubmodule A φ P : Set (Fin n → ZMod 5))

private lemma cor_1500_add {n : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : A.IsSumFree) {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    (hφ : Function.Surjective φ) {P Q R : Fin 2 → ZMod 5} (hR : R = P + Q)
    (hP : projWeight A φ P ∈ ({1, 2, 3, 4} : Set ℝ))
    (hQ : projWeight A φ Q ∈ ({1, 2, 3, 4} : Set ℝ))
    (hR_mem : projWeight A φ R ∈ ({1, 2, 3, 4} : Set ℝ))
    (hsum : projWeight A φ P + projWeight A φ Q + projWeight A φ R = 6) :
    TripleRigid A φ P Q R := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨a, ha1, ha4, ha_eq⟩ := mem_one_two_three_four_iff.mp hP
  obtain ⟨b, hb1, hb4, hb_eq⟩ := mem_one_two_three_four_iff.mp hQ
  obtain ⟨c, hc1, hc4, hc_eq⟩ := mem_one_two_three_four_iff.mp hR_mem
  have hn : 3 ≤ n := three_le_of_projWeight_ne hφ
    (by rw [ha_eq]; positivity) (by rw [ha_eq]; exact_mod_cast (by omega : a ≠ 5))
  have habc : a + b + c = 6 := by
    exact_mod_cast (show ((a + b + c : ℕ) : ℝ) = 6 by push_cast; linarith)
  obtain ⟨ι, hι_inj, hι_range⟩ := exists_ker_emb hφ
  obtain ⟨u_P, hu_P⟩ := hφ P
  obtain ⟨u_Q, hu_Q⟩ := hφ Q
  have hu_R : φ (u_P + u_Q) = R := by rw [hR, map_add, hu_P, hu_Q]
  have hℓ : 1 ≤ n - 2 := by omega
  have hexp : (n - 2) - 1 = n - 3 := by omega
  have hX₀_card : (posPull ι A u_P).ncard = a * 5 ^ ((n - 2) - 1) := by
    rw [ncard_posPull hι_inj hι_range A hu_P, hexp, ncard_fiberSet_of_projWeight_eq_nat hn ha_eq]
  have hY₀_card : (posPull ι A u_Q).ncard = b * 5 ^ ((n - 2) - 1) := by
    rw [ncard_posPull hι_inj hι_range A hu_Q, hexp, ncard_fiberSet_of_projWeight_eq_nat hn hb_eq]
  have hZ₀_card : (posPull ι A (u_P + u_Q)).ncard = c * 5 ^ ((n - 2) - 1) := by
    rw [ncard_posPull hι_inj hι_range A hu_R, hexp, ncard_fiberSet_of_projWeight_eq_nat hn hc_eq]
  have hX₀_ne := Set.nonempty_of_ncard_ne_zero (by rw [hX₀_card]; positivity)
  have hY₀_ne := Set.nonempty_of_ncard_ne_zero (by rw [hY₀_card]; positivity)
  have hZ₀_ne := Set.nonempty_of_ncard_ne_zero (by rw [hZ₀_card]; positivity)
  have hcard26 : 26 * 5 ^ ((n - 2) - 1) <
      5 * ((posPull ι A u_P).ncard + (posPull ι A u_Q).ncard +
        (posPull ι A (u_P + u_Q)).ncard) := by
    have hpos : 0 < 5 ^ ((n - 2) - 1) := by positivity
    rw [hX₀_card, hY₀_card, hZ₀_card,
      show a * 5 ^ ((n - 2) - 1) + b * 5 ^ ((n - 2) - 1) + c * 5 ^ ((n - 2) - 1) =
        (a + b + c) * 5 ^ ((n - 2) - 1) by ring, habc]; omega
  obtain ⟨ψ, hψ_surj, hψ_sum⟩ :=
    cor_1135_int hℓ hX₀_ne hY₀_ne hZ₀_ne (disjoint_posPull_add ι hA u_P u_Q) hcard26
  have himg_ge : ∀ (S : Set (Fin (n - 2) → ZMod 5)) (k : ℕ),
      S.ncard = k * 5 ^ ((n - 2) - 1) → k ≤ (ψ '' S).ncard := fun S k hS ↦ by
    have hle := Set.ncard_le_ncard (Set.subset_preimage_image ψ S) (Set.toFinite _)
    rw [ncard_preimage_set_functional ψ hψ_surj (ψ '' S), hS] at hle
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  have ha_le := himg_ge _ a hX₀_card
  have hb_le := himg_ge _ b hY₀_card
  have hc_le := himg_ge _ c hZ₀_card
  obtain ⟨hstabP, SP, hSP_card, hP_union⟩ :=
    fiber_stabilizer_and_cosets hι_inj hι_range ψ hψ_surj hu_P ha1 ha4 hX₀_card (by omega)
  obtain ⟨hstabQ, SQ, hSQ_card, hQ_union⟩ :=
    fiber_stabilizer_and_cosets hι_inj hι_range ψ hψ_surj hu_Q hb1 hb4 hY₀_card (by omega)
  obtain ⟨hstabR, SR, hSR_card, hR_union⟩ :=
    fiber_stabilizer_and_cosets hι_inj hι_range ψ hψ_surj hu_R hc1 hc4 hZ₀_card (by omega)
  have hK_eq_map : stabSubmodule A φ P = Submodule.map ι (LinearMap.ker ψ) := by
    ext v; change v ∈ AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ↔ _; rw [hstabP]; rfl
  have hK_le : stabSubmodule A φ P ≤ LinearMap.ker φ := by
    rw [hK_eq_map]; rintro _ ⟨w, -, rfl⟩; exact hι_range ▸ LinearMap.mem_range_self ι w
  have hK_dim : Module.finrank (ZMod 5) (stabSubmodule A φ P) = n - 3 := by
    rw [hK_eq_map, (Submodule.equivMapOfInjective ι hι_inj _).finrank_eq.symm]
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk; omega
  refine ⟨hn, hK_le, hK_dim, hstabQ.trans hstabP.symm, hstabR.trans hstabP.symm, fun X hX ↦ ?_⟩
  rw [hK_eq_map]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · exact ⟨SP, by rw [hSP_card, ← ha_eq], hP_union⟩
  · exact ⟨SQ, by rw [hSQ_card, ← hb_eq], hQ_union⟩
  · exact ⟨SR, by rw [hSR_card, ← hc_eq], hR_union⟩

/-- Stabilizer rigidity on tight triples: if $A \subseteq \mathbb{F}_5^n$ is sum-free,
$\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$ is a surjective linear map, and points
$P, Q, R \in \mathbb{F}_5^2$ with $R = P + \varepsilon Q$ ($\varepsilon \in \{-1, 1\}$) satisfy
$f^A_\phi(P), f^A_\phi(Q), f^A_\phi(R) \in \{1, 2, 3, 4\}$ and
$f^A_\phi(P) + f^A_\phi(Q) + f^A_\phi(R) = 6$, then $3 \le n$, the stabilizer submodule
$K = \mathrm{Sym}(A^\phi_P)$ is an $(n - 3)$-dimensional subspace of $\ker(\phi)$ coinciding with
$\mathrm{Sym}(A^\phi_Q)$ and $\mathrm{Sym}(A^\phi_R)$, and for each $X \in \{P, Q, R\}$ the fiber
$A^\phi_X$ is the union of $f^A_\phi(X)$ translates of $K$. -/
theorem cor_1500 {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {P Q R : Fin 2 → ZMod 5} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hR : R = P + ε • Q)
    (hP : projWeight A φ P ∈ ({1, 2, 3, 4} : Set ℝ))
    (hQ : projWeight A φ Q ∈ ({1, 2, 3, 4} : Set ℝ))
    (hR_mem : projWeight A φ R ∈ ({1, 2, 3, 4} : Set ℝ))
    (hsum : projWeight A φ P + projWeight A φ Q + projWeight A φ R = 6) :
    let K : Submodule (ZMod 5) (Fin n → ZMod 5) :=
      AddSubgroup.toZModSubmodule 5 (AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P))
    3 ≤ n ∧ K ≤ LinearMap.ker φ ∧ Module.finrank (ZMod 5) K = n - 3 ∧
    AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ Q) =
      AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ∧
    AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ R) =
      AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ∧
    ∀ X ∈ ({P, Q, R} : Set (Fin 2 → ZMod 5)),
      ∃ S : Finset (Fin n → ZMod 5), (S.card : ℝ) = projWeight A φ X ∧
        fiberSet A φ X = ⋃ v ∈ S, v +ᵥ (K : Set (Fin n → ZMod 5)) := by
  change TripleRigid A φ P Q R
  rcases hε with rfl | rfl
  · rw [one_smul] at hR
    exact cor_1500_add hA hφ hR hP hQ hR_mem hsum
  · have hP_eq : P = R + Q := by rw [hR, neg_one_smul]; abel
    obtain ⟨hn, hKR_le, hKR_dim, hQ_eq_R, hP_eq_R, hcov⟩ :=
      cor_1500_add hA hφ hP_eq hR_mem hQ hP (by linarith)
    have hKP : stabSubmodule A φ P = stabSubmodule A φ R :=
      congrArg (AddSubgroup.toZModSubmodule 5) hP_eq_R
    refine ⟨hn, hKP.trans_le hKR_le, hKP.symm ▸ hKR_dim,
      hQ_eq_R.trans hP_eq_R.symm, hP_eq_R.symm, fun X hX ↦ ?_⟩
    rw [hKP]
    exact hcov X (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢; tauto)

/-! ### 4. Lifting Prototype Fishy Projections to `VL`-Sets -/

private lemma exists_split_equiv {n : ℕ} (hn : 3 ≤ n)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hK_le : K ≤ LinearMap.ker φ)
    (hK_dim : Module.finrank (ZMod 5) K = n - 3)
    {A : Set (Fin n → ZMod 5)} (hA_inv : ∀ k ∈ K, ∀ x ∈ A, k + x ∈ A) :
    ∃ eSplit : ((Fin 3 → ZMod 5) × (Fin (n - 3) → ZMod 5)) ≃ₗ[ZMod 5] (Fin n → ZMod 5),
      (∀ p, φ (eSplit p) = vec2 (p.1 0) (p.1 1)) ∧
      (∀ (x : Fin 3 → ZMod 5) (w : Fin (n - 3) → ZMod 5),
        eSplit (x, w) ∈ A ↔ eSplit (x, 0) ∈ A) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨u₀, hu₀⟩ := hφ (vec2 1 0)
  obtain ⟨u₁, hu₁⟩ := hφ (vec2 0 1)
  have hnot_le : ¬ (LinearMap.ker φ ≤ K) := fun hle ↦ by
    have h1 := Submodule.finrank_mono hle
    rw [(finrank_ker_codim2_and_le hφ).2, hK_dim] at h1; omega
  obtain ⟨u₂, hu₂_ker, hu₂_notK⟩ : ∃ u₂ ∈ LinearMap.ker φ, u₂ ∉ K := by
    by_contra! h; exact hnot_le fun x hx ↦ h x hx
  let σ : (Fin 3 → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5) :=
    { toFun := fun x ↦ x 0 • u₀ + x 1 • u₁ + x 2 • u₂
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hφσ : ∀ x : Fin 3 → ZMod 5, φ (σ x) = vec2 (x 0) (x 1) := fun x ↦ by
    simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hu₀, hu₁,
      LinearMap.mem_ker.mp hu₂_ker, smul_zero, add_zero]
    ext i; fin_cases i <;> simp
  obtain ⟨eK⟩ : Nonempty (K ≃ₗ[ZMod 5] (Fin (n - 3) → ZMod 5)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (hK_dim.trans (Module.finrank_fin_fun (ZMod 5)).symm)⟩
  let fSplit := σ.coprod (K.subtype.comp eK.symm.toLinearMap)
  have hφ_split : ∀ p, φ (fSplit p) = vec2 (p.1 0) (p.1 1) := fun p ↦ by
    rw [LinearMap.coprod_apply, map_add, hφσ]
    have hk0 : φ (eK.symm p.2 : Fin n → ZMod 5) = 0 := LinearMap.mem_ker.mp (hK_le (eK.symm p.2).2)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, hk0, add_zero]
  have hfSplit_inj : Function.Injective fSplit := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr
    fun ⟨x, w⟩ hker ↦ by
      rw [LinearMap.mem_ker] at hker
      have hφ0 : vec2 (x 0) (x 1) = 0 := by rw [← hφ_split (x, w), hker, map_zero]
      have hx0 : x 0 = 0 := by simpa using congr_fun hφ0 0
      have hx1 : x 1 = 0 := by simpa using congr_fun hφ0 1
      have hsum0 : x 2 • u₂ + (eK.symm w : Fin n → ZMod 5) = 0 := by
        simpa [fSplit, σ, hx0, hx1] using hker
      have hx2_mem : x 2 • u₂ ∈ K :=
        (eq_neg_of_add_eq_zero_left hsum0).symm ▸ K.neg_mem (eK.symm w).2
      have hx2 : x 2 = 0 := by
        by_contra hne
        exact hu₂_notK (by simpa [inv_smul_smul₀ hne] using K.smul_mem (x 2)⁻¹ hx2_mem)
      have hx_eq : x = 0 := by ext i; fin_cases i <;> simp [hx0, hx1, hx2]
      have hw0 : w = 0 := eK.symm.injective (Subtype.ext (by simpa [hx2] using hsum0))
      exact Prod.ext hx_eq hw0
  have hfSplit_bij : Function.Bijective fSplit :=
    (Nat.bijective_iff_injective_and_card fSplit).mpr ⟨hfSplit_inj, by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_add]
      congr 1; omega⟩
  refine ⟨LinearEquiv.ofBijective fSplit hfSplit_bij, hφ_split, fun x w ↦ ?_⟩
  have heq : fSplit (x, w) = (eK.symm w : Fin n → ZMod 5) + fSplit (x, 0) := by
    simp only [fSplit, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe, map_zero, add_zero]; abel
  change fSplit (x, w) ∈ A ↔ fSplit (x, 0) ∈ A
  exact ⟨fun h ↦ by
      have h' := hA_inv _ (K.neg_mem (eK.symm w).2) _ h
      rwa [heq, neg_add_cancel_left] at h',
    fun h ↦ heq ▸ hA_inv _ (eK.symm w).2 _ h⟩

private lemma isVLSet_of_common_stabilizer {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {τ : FishyType} (hf : projWeight A φ = fTau τ)
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hK_le : K ≤ LinearMap.ker φ)
    (hK_dim : Module.finrank (ZMod 5) K = n - 3)
    (hK_stab : ∀ P : Fin 2 → ZMod 5,
      1 ≤ fTauNat τ P → fTauNat τ P ≤ 4 →
      K.toAddSubgroup ≤ AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P)) :
    IsVLSet A := by
  have hf_nat : ∀ P : Fin 2 → ZMod 5,
      (fiberSet A φ P).ncard = fTauNat τ P * 5 ^ (n - 3) := fun P ↦
    ncard_fiberSet_of_projWeight_eq_nat hn ((congr_fun hf P).trans (coe_fTauNat τ P).symm)
  have hA_inv : ∀ k ∈ K, ∀ x ∈ A, k + x ∈ A := by
    intro k hk x hx
    let P := φ x
    have hxP : x ∈ fiberSet A φ P := ⟨hx, rfl⟩
    have hP_pos : 0 < fTauNat τ P := by
      have hne : 0 < (fiberSet A φ P).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxP⟩
      rw [hf_nat P] at hne; exact Nat.pos_of_mul_pos_right hne
    have hsub : fiberSet A φ P ⊆ φ ⁻¹' {P} := Set.inter_subset_right
    have hle5 : fTauNat τ P ≤ 5 := by
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
        (ncard_preimage_singleton_fin2 hφ P)
      rw [hf_nat P, show n - 2 = (n - 3) + 1 by omega, pow_succ'] at hle
      exact Nat.le_of_mul_le_mul_right hle (by positivity)
    by_cases h5 : fTauNat τ P = 5
    · have hfib_eq : fiberSet A φ P = φ ⁻¹' {P} := by
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
        rw [hf_nat P, h5, ncard_preimage_singleton_fin2 hφ P,
          show n - 2 = (n - 3) + 1 by omega, pow_succ']
      have hkx : k + x ∈ φ ⁻¹' {P} := by
        change φ (k + x) = P; rw [map_add, LinearMap.mem_ker.mp (hK_le hk), zero_add]
      rw [← hfib_eq] at hkx; exact hkx.1
    · have hkx : k + x ∈ fiberSet A φ P := by
        rw [← AddAction.mem_stabilizer_iff.mp (hK_stab P (by omega) (by omega) hk)]
        exact ⟨x, hxP, rfl⟩
      exact hkx.1
  obtain ⟨eSplit, hφ_split, hK_shift⟩ := exists_split_equiv hn hφ hK_le hK_dim hA_inv
  let B : Set (Fin 3 → ZMod 5) := {x | eSplit (x, 0) ∈ A}
  have hsplit_img : eSplit '' (B ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5))) = A := by
    ext v; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, B, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨x, w⟩, hxB, hvw⟩ ↦ hvw ▸ (hK_shift x w).mpr hxB, fun hvA ↦ ?_⟩
    let p := eSplit.symm v
    exact ⟨p, (hK_shift p.1 p.2).mp (by simpa [p] using hvA), eSplit.apply_symm_apply v⟩
  have hprod_sf : (B ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5))).IsSumFree :=
    eSplit.toAddEquiv.isSumFree_image_iff.mp (hsplit_img.symm ▸ hA)
  have hB_sf : B.IsSumFree := fun x₁ hx₁ x₂ hx₂ hx12 ↦
    hprod_sf (a := (x₁, (0 : Fin (n - 3) → ZMod 5))) (b := (x₂, 0))
      ⟨hx₁, trivial⟩ ⟨hx₂, trivial⟩ ⟨hx12, trivial⟩
  have hB_fiber : ∀ x y : ZMod 5,
      {z : ZMod 5 | vec3 x y z ∈ B}.ncard = fTauNat τ (vec2 x y) := by
    intro x y
    let Fz : Set (Fin 3 → ZMod 5) := (fun z : ZMod 5 ↦ vec3 x y z) '' {z | vec3 x y z ∈ B}
    have hFz_inj : Function.Injective fun z : ZMod 5 ↦ vec3 x y z := fun _ _ h ↦ congr_fun h 2
    have hfib_img :
        eSplit '' (Fz ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5))) = fiberSet A φ (vec2 x y) := by
      ext v; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Fz, mem_fiberSet_iff]
      constructor
      · rintro ⟨⟨_, w⟩, ⟨z, hzB, rfl⟩, rfl⟩
        exact ⟨(hK_shift (vec3 x y z) w).mpr hzB, by simpa using hφ_split (vec3 x y z, w)⟩
      · rintro ⟨hvA, hvφ⟩
        let p := eSplit.symm v
        have hpv : eSplit p = v := eSplit.apply_symm_apply v
        have hxy : vec2 (p.1 0) (p.1 1) = vec2 x y := by rw [← hφ_split p, hpv, hvφ]
        have hp_vec : vec3 x y (p.1 2) = p.1 := by
          have h0 : p.1 0 = x := congr_fun hxy 0
          have h1 : p.1 1 = y := congr_fun hxy 1
          ext i; fin_cases i <;> simp [h0, h1]
        have hpB : vec3 x y (p.1 2) ∈ B := by
          change eSplit (vec3 x y (p.1 2), 0) ∈ A
          rw [hp_vec]; exact (hK_shift p.1 p.2).mp (hpv.symm ▸ hvA)
        exact ⟨p, ⟨p.1 2, hpB, hp_vec⟩, hpv⟩
    have hcard_eq := congrArg Set.ncard hfib_img
    rw [Set.ncard_image_of_injective _ eSplit.injective, Set.ncard_prod,
      Set.ncard_image_of_injective _ hFz_inj, Set.ncard_univ,
      Nat.card_fun, Nat.card_zmod, Nat.card_fin, hf_nat (vec2 x y)] at hcard_eq
    exact Nat.mul_right_cancel (by positivity : 0 < 5 ^ (n - 3)) hcard_eq
  obtain ⟨eB, heB⟩ := lem_3dim_nat hB_sf τ hB_fiber
  let eTotal := eSplit.symm.trans (eB.prodCongr (LinearEquiv.refl (ZMod 5) (Fin (n - 3) → ZMod 5)))
  refine ⟨hn, ⟨eTotal, ?_⟩⟩
  ext ⟨x, y⟩
  simp only [eTotal, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨v, hvA, hveq⟩ ↦ ?_, fun hxL ↦ ?_⟩
  · rw [← hsplit_img] at hvA; obtain ⟨⟨u, w⟩, huB, rfl⟩ := hvA
    rw [← heB]; exact ⟨u, huB.1, by simpa using congrArg Prod.fst hveq⟩
  · rw [← heB] at hxL; obtain ⟨u, huB, rfl⟩ := hxL
    refine ⟨eSplit (u, y), ?_, by simp⟩
    rw [← hsplit_img]; exact ⟨(u, y), ⟨huB, trivial⟩, rfl⟩

private abbrev goodTriple (w : (Fin 2 → ZMod 5) → ℕ) (P Q R : Fin 2 → ZMod 5) : Prop :=
  R = P + Q ∧ (1 ≤ w P ∧ w P ≤ 4) ∧ (1 ≤ w Q ∧ w Q ≤ 4) ∧ (1 ≤ w R ∧ w R ≤ 4) ∧
    w P + w Q + w R = 6

private lemma step_goodTriple {n : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : A.IsSumFree) {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    (hφ : Function.Surjective φ) {τ : FishyType} (hf : projWeight A φ = fTau τ)
    {P Q R : Fin 2 → ZMod 5} (hg : goodTriple (fTauNat τ) P Q R) :
    3 ≤ n ∧ stabSubmodule A φ P ≤ LinearMap.ker φ ∧
      Module.finrank (ZMod 5) (stabSubmodule A φ P) = n - 3 ∧
      AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ Q) =
        AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) ∧
      AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ R) =
        AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) := by
  have hwt : ∀ X, projWeight A φ X = (fTauNat τ X : ℝ) := fun X ↦
    (congr_fun hf X).trans (coe_fTauNat τ X).symm
  obtain ⟨hR, hP, hQ, hR_bd, hsum⟩ := hg
  obtain ⟨hn, hK_le, hK_dim, hQ_eq, hR_eq, -⟩ :=
    cor_1500_add hA hφ hR
      (mem_one_two_three_four_iff.mpr ⟨_, hP.1, hP.2, hwt P⟩)
      (mem_one_two_three_four_iff.mpr ⟨_, hQ.1, hQ.2, hwt Q⟩)
      (mem_one_two_three_four_iff.mpr ⟨_, hR_bd.1, hR_bd.2, hwt R⟩)
      (by rw [hwt P, hwt Q, hwt R]; exact_mod_cast hsum)
  exact ⟨hn, hK_le, hK_dim, hQ_eq, hR_eq⟩

private lemma alpha_goods :
    goodTriple fAlphaNat (vec2 (-1) 2) (vec2 2 1) (vec2 1 (-2)) ∧
      goodTriple fAlphaNat (vec2 2 1) (vec2 1 (-2)) (vec2 (-2) (-1)) := by decide
private lemma fAlphaNat_cases :
    ∀ P : Fin 2 → ZMod 5, fAlphaNat P = 0 ∨ fAlphaNat P = 5 ∨
      P = vec2 (-1) 2 ∨ P = vec2 2 1 ∨ P = vec2 1 (-2) ∨ P = vec2 (-2) (-1) := by decide

private lemma beta_good_ne0 :
    ∀ P : Fin 2 → ZMod 5, P 1 ≠ 0 → goodTriple fBetaNat P (vec2 1 0) (P + vec2 1 0) := by decide
private lemma beta_good_m1 :
    goodTriple fBetaNat (vec2 0 1) (vec2 (-1) 0) (vec2 (-1) 1) ∧ vec2 0 1 1 ≠ 0 := by decide
private lemma fBetaNat_cases :
    ∀ P : Fin 2 → ZMod 5, fBetaNat P = 0 ∨ P = vec2 1 0 ∨ P = vec2 (-1) 0 ∨ P 1 ≠ 0 := by decide

private lemma gamma_goods_1 :
    goodTriple fGammaNat (vec2 1 0) (vec2 1 2) (vec2 2 2) ∧
    goodTriple fGammaNat (vec2 0 1) (vec2 2 1) (vec2 2 2) ∧
    goodTriple fGammaNat (vec2 1 0) (vec2 (-2) 2) (vec2 (-1) 2) := by decide
private lemma gamma_goods_2 :
    goodTriple fGammaNat (vec2 (-1) 0) (vec2 (-1) 2) (vec2 (-2) 2) ∧
    goodTriple fGammaNat (vec2 0 1) (vec2 (-2) 1) (vec2 (-2) 2) ∧
    goodTriple fGammaNat (vec2 1 0) (vec2 1 (-2)) (vec2 2 (-2)) := by decide
private lemma gamma_goods_3 :
    goodTriple fGammaNat (vec2 0 (-1)) (vec2 2 (-1)) (vec2 2 (-2)) ∧
    goodTriple fGammaNat (vec2 1 0) (vec2 (-2) (-2)) (vec2 (-1) (-2)) ∧
    goodTriple fGammaNat (vec2 0 (-1)) (vec2 (-2) (-1)) (vec2 (-2) (-2)) := by decide
private lemma fGammaNat_cases :
    ∀ P : Fin 2 → ZMod 5, fGammaNat P = 0 ∨
      P = vec2 1 0 ∨ P = vec2 (-1) 0 ∨ P = vec2 0 1 ∨ P = vec2 0 (-1) ∨
      P = vec2 1 2 ∨ P = vec2 2 2 ∨ P = vec2 2 1 ∨ P = vec2 (-2) 2 ∨
      P = vec2 (-1) 2 ∨ P = vec2 (-2) 1 ∨ P = vec2 1 (-2) ∨ P = vec2 2 (-2) ∨
      P = vec2 2 (-1) ∨ P = vec2 (-2) (-2) ∨ P = vec2 (-1) (-2) ∨ P = vec2 (-2) (-1) := by decide

/-- Lifting prototype fishy weights to `VL`-sets: if $A \subseteq \mathbb{F}_5^n$ is sum-free and
admits a surjective linear map $\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$ with
$f^A_\phi = f_\tau$ for some $\tau \in \{\alpha, \beta, \gamma\}$, then $A$ is a `VL`-set. -/
theorem lem_VL {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {τ : FishyType} (hf : projWeight A φ = fTau τ) :
    IsVLSet A := by
  cases τ with
  | alpha =>
    obtain ⟨hn, hK_le, hK_dim, h21_eq, h1m2_eq⟩ :=
      step_goodTriple hA hφ hf (τ := .alpha) alpha_goods.1
    obtain ⟨_, _, _, _, hm2m1_eq⟩ := step_goodTriple hA hφ hf (τ := .alpha) alpha_goods.2
    refine isVLSet_of_common_stabilizer hn hA hφ hf hK_le hK_dim fun P h1 h4 ↦ ?_
    rcases fAlphaNat_cases P with h0 | h5 | rfl | rfl | rfl | rfl
    · rw [fTauNat_alpha, h0] at h1; omega
    · rw [fTauNat_alpha, h5] at h4; omega
    · exact le_rfl
    · exact h21_eq.symm.le
    · exact h1m2_eq.symm.le
    · exact (hm2m1_eq.trans h21_eq).symm.le
  | beta =>
    obtain ⟨hn, hK01_le, hK01_dim, h10_eq_01, _⟩ :=
      step_goodTriple hA hφ hf (τ := .beta) (beta_good_ne0 (vec2 0 1) beta_good_m1.2)
    obtain ⟨_, _, _, hm10_eq_01, _⟩ := step_goodTriple hA hφ hf (τ := .beta) beta_good_m1.1
    refine isVLSet_of_common_stabilizer hn hA hφ hf hK01_le hK01_dim fun P h1 _ ↦ ?_
    rcases fBetaNat_cases P with h0 | rfl | rfl | hne0
    · rw [fTauNat_beta, h0] at h1; omega
    · exact h10_eq_01.symm.le
    · exact hm10_eq_01.symm.le
    · obtain ⟨_, _, _, h10_eq_P, _⟩ := step_goodTriple hA hφ hf (τ := .beta) (beta_good_ne0 P hne0)
      exact (h10_eq_P.symm.trans h10_eq_01).symm.le
  | gamma =>
    obtain ⟨hg1, hg2, hg3⟩ := gamma_goods_1
    obtain ⟨hg4, hg5, hg6⟩ := gamma_goods_2
    obtain ⟨hg7, hg8, hg9⟩ := gamma_goods_3
    obtain ⟨hn, hK_le, hK_dim, h12, h22⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg1
    obtain ⟨_, _, _, h21_01, h22_01⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg2
    obtain ⟨_, _, _, hm22, hm12⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg3
    obtain ⟨_, _, _, hm12_m10, _⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg4
    obtain ⟨_, _, _, hm21_01, _⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg5
    obtain ⟨_, _, _, h1m2, h2m2⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg6
    obtain ⟨_, _, _, h2m1_0m1, h2m2_0m1⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg7
    obtain ⟨_, _, _, hm2m2, hm1m2⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg8
    obtain ⟨_, _, _, hm2m1_0m1, _⟩ := step_goodTriple hA hφ hf (τ := .gamma) hg9
    have h01 := h22_01.symm.trans h22
    have h0m1 := h2m2_0m1.symm.trans h2m2
    refine isVLSet_of_common_stabilizer hn hA hφ hf hK_le hK_dim fun P h1 _ ↦ ?_
    suffices AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ P) =
        AddAction.stabilizer (Fin n → ZMod 5) (fiberSet A φ (vec2 1 0)) from this.symm.le
    rcases fGammaNat_cases P with h0 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fTauNat_gamma, h0] at h1; omega
    all_goals
      first
        | rfl | exact hm12_m10.symm.trans hm12 | exact h01 | exact h0m1
        | exact h12 | exact h22 | exact h21_01.trans h01 | exact hm22 | exact hm12
        | exact hm21_01.trans h01 | exact h1m2 | exact h2m2 | exact h2m1_0m1.trans h0m1
        | exact hm2m2 | exact hm1m2 | exact hm2m1_0m1.trans h0m1

/-- Isomorphism-invariant lifting of prototype fishy weights: if $A \subseteq \mathbb{F}_5^n$ is
sum-free, $\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$ is surjective, and
$f^A_\phi = f_\tau \circ \psi$ for a linear automorphism $\psi$ of $\mathbb{F}_5^2$, then $A$ is a
`VL`-set. -/
theorem lem_VL_comp_equiv {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {τ : FishyType} (ψ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (hf : projWeight A φ = fTau τ ∘ ψ) :
    IsVLSet A :=
  lem_VL (τ := τ) hA (ψ.surjective.comp hφ)
    (by rw [projWeight_comp_linearEquiv A φ ψ, hf]; ext P; simp)

end Papers.arxiv_2604_02894
