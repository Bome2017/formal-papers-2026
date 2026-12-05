module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2609_36904.Defs
public import Papers.arxiv_2609_36904.MatrixMethod
public import Papers.arxiv_2609_36904.RadicalRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Squarefree

/-!
# Classification of Irreducible $\mathbb{Z}_+$-Modules over $\mathbb{Z}[\sqrt[m]{d}]$

This module formalizes Section 3 (`Theorem 3.2` and `Corollary 3.3`) of Surender Kumar and
Sumandeep Kaur (`arXiv:2609.36904`), repaired for the exact arithmetic hypotheses (`IsNotPrimePower`
and `2 ≤ d` in the square-free corollary) identified in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2609_36904.irreducible_single_radical_card_eq`: any irreducible
  $\mathbb{Z}_+$-module `(M, bM)` over `ℤ[d^(1/m)]` (`0 < m`, `IsNotPrimePower m d`) has rank
  `Fintype.card κ = m` (`Theorem 3.2(i)`).
* `Papers.arxiv_2609_36904.irreducible_single_radical_iso`: explicit `AreZPlusIso` isomorphism
  between `(M, bM)` and `(singleRadicalSubmodule hm hd.1 hprod, singleRadicalBasis hm hd hprod)`
  for positive integers `b : Fin m → ℕ` satisfying `∏ i, b i = d` (`Theorem 3.2(ii)`).
* `Papers.arxiv_2609_36904.irreducible_single_radical_classification`: combined statement of
  repaired `Theorem 3.2`.
* `Papers.arxiv_2609_36904.irreducible_single_radical_squarefree`: repaired `Corollary 3.3` for
  square-free `d ≥ 2` and `m ≥ 2` (showing `Squarefree d → 2 ≤ d → IsNotPrimePower m d`).

## Source correspondence

* Section 3, Theorem 3.2:
  `irreducible_single_radical_card_eq`, `irreducible_single_radical_iso`,
  `irreducible_single_radical_classification`
* Section 3, Corollary 3.3: `irreducible_single_radical_squarefree`

## Formalization Notes

* `Theorem 3.2`: requires `IsNotPrimePower m d` rather than merely "`m`-th power free" (e.g.
  `m = 4, d = 4`), and the final exponent in the displayed module generator is `b_m^{m-1}` rather
  than `b_{m-1}^m`. In `Corollary 3.3`, the paper's standing `2 ≤ d` assumption (nonempty prime
  product `∏_{i=1}^n p_i`) is made explicit alongside `2 ≤ m`.
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section SingleRadicalClassification

private theorem alpha_eq_basis_or_d {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d) :
    let R := radicalSubring m (fun _ : Fin 1 ↦ d)
    let hcop : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime d d) := fun ⦃_ _ : Fin 1⦄ h ↦
      absurd (Subsingleton.elim _ _) h
    let bR := radicalBasis hm (fun _ ↦ hd) hcop
    let α : R := ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
    (m = 1 → α = (d : ℤ) • bR (fun _ ↦ ⟨0, hm⟩)) ∧
      (1 < m → ∃ e₁ : Fin 1 → Fin m, α = bR e₁) := by
  intro R hcop bR α
  constructor
  · intro hm1
    subst hm1
    apply Subtype.ext
    change radicalRoot 1 d = ((d : ℤ) • ((bR (fun _ ↦ ⟨0, Nat.one_pos⟩) : R) : ℝ))
    rw [radicalBasis_apply, radicalMonomial_zero Nat.one_pos]
    simp [zsmul_eq_mul]
  · intro hm1
    refine ⟨fun _ ↦ ⟨1, hm1⟩, ?_⟩
    apply Subtype.ext
    change radicalRoot m d = ((bR (fun _ ↦ ⟨1, hm1⟩) : R) : ℝ)
    rw [radicalBasis_apply, ← radicalMonomial_single hm1 (fun _ : Fin 1 ↦ d) 0]
    congr 1
    ext j
    simp [Subsingleton.elim j 0]

private theorem alpha_pow_eq_d_single {m d : ℕ} (hm : 0 < m) :
    (⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩ :
        radicalSubring m (fun _ : Fin 1 ↦ d)) ^ m =
      (d : radicalSubring m (fun _ : Fin 1 ↦ d)) := by
  apply Subtype.ext
  change (radicalRoot m d) ^ m = (d : ℝ)
  exact radicalRoot_pow_m hm

private theorem alpha_smul_nonneg_single {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM) :
    let α : radicalSubring m (fun _ : Fin 1 ↦ d) :=
      ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
    ∀ a c : κ, 0 ≤ bM.repr (α • bM a) c := by
  intro α a c
  obtain ⟨hm1, hgt1⟩ := alpha_eq_basis_or_d hm hd
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm_gt
  · dsimp only [α]
    rw [hm1 h1.symm]
    have hsm : ((d : ℤ) • radicalBasis hm (fun _ ↦ hd)
          (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h)
          (fun _ ↦ ⟨0, hm⟩)) • bM a =
        (d : ℤ) • (radicalBasis hm (fun _ ↦ hd)
          (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h)
          (fun _ ↦ ⟨0, hm⟩) • bM a) := by
      rw [smul_assoc]
    rw [hsm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg d) (hbM _ a c)
  · obtain ⟨e₁, he₁⟩ := hgt1 hm_gt
    dsimp only [α]
    rw [he₁]
    exact hbM e₁ a c

private theorem permMatrix_conj_nat_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) :
    (Equiv.Perm.permMatrix ℕ π⁻¹ * A * Equiv.Perm.permMatrix ℕ π) a b =
      A (π.symm a) (π.symm b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π.symm a)]
  · have hL : Equiv.Perm.permMatrix ℕ π⁻¹ a (π.symm a) = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
    rw [hL, one_mul, Matrix.mul_apply, Finset.sum_eq_single (π.symm b)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro x _ hx
      have hne : π x ≠ b := fun h ↦ hx (π.symm_apply_eq.mpr h.symm).symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hne : π.symm a ≠ x := fun h ↦ hx h.symm
    have hL0 : Equiv.Perm.permMatrix ℕ π⁻¹ a x = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.Perm.inv_def, hne]
    rw [hL0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem block_closed_under_single_radical {m d n t : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM)
    (eκ : Fin n ≃ κ) (hnt : n = t * m) (π : Equiv.Perm (Fin n)) (blocks : Fin t → Fin m → ℕ)
    (hconj : ((Equiv.Perm.permMatrix ℕ π⁻¹) *
        natActionMatrix (bM.reindex eκ.symm)
          (⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩ :
            radicalSubring m (fun _ : Fin 1 ↦ d)) *
        (Equiv.Perm.permMatrix ℕ π)).reindex
        (Fin.castOrderIso hnt).toEquiv (Fin.castOrderIso hnt).toEquiv =
          blockDiagCyclic blocks) (q₀ : Fin t) :
    let eBlock : Fin (t * m) ≃ κ :=
      ((Fin.castOrderIso hnt).toEquiv.symm.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
    IsZPlusSubmodule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM
      {k : κ | (finProdFinEquiv.symm (eBlock.symm k)).1 = q₀} := by
  classical
  let _ : Fintype κ := Fintype.ofEquiv (Fin n) eκ
  intro eBlock
  let R := radicalSubring m (fun _ : Fin 1 ↦ d)
  let hcop : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime d d) := fun ⦃_ _ : Fin 1⦄ h ↦
    absurd (Subsingleton.elim _ _) h
  let bR := radicalBasis hm (fun _ ↦ hd) hcop
  let α : R := ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  let S : Set κ := {k : κ | (finProdFinEquiv.symm (eBlock.symm k)).1 = q₀}
  have hα_nonneg : ∀ a c : κ, 0 ≤ bM.repr (α • bM a) c := alpha_smul_nonneg_single hm hd hbM
  have hα_repr : ∀ k ∈ S, ∀ l ∉ S, bM.repr (α • bM k) l = 0 := by
    intro k hk l hl
    let idx₁ : Fin (t * m) := eBlock.symm l
    let idx₂ : Fin (t * m) := eBlock.symm k
    obtain ⟨⟨q₁, r₁⟩, hidx₁⟩ := finProdFinEquiv.surjective idx₁
    obtain ⟨⟨q₂, r₂⟩, hidx₂⟩ := finProdFinEquiv.surjective idx₂
    have hq₂ : q₂ = q₀ := by
      have h1 : (finProdFinEquiv.symm idx₂).1 = q₀ := hk
      rw [← hidx₂, finProdFinEquiv.symm_apply_apply] at h1
      exact h1
    have hq₁ : q₁ ≠ q₀ := by
      intro h
      apply hl
      change (finProdFinEquiv.symm idx₁).1 = q₀
      rw [← hidx₁, finProdFinEquiv.symm_apply_apply]
      exact h
    have hq_ne : q₁ ≠ q₂ := by rw [hq₂]; exact hq₁
    let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
    let bM' := bM.reindex eκ.symm
    have hconj_entry := congrFun (congrFun hconj idx₁) idx₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx₁, ← hidx₂,
      blockDiagCyclic_apply, hidx₁, hidx₂] at hconj_entry
    simp only [hq_ne, ↓reduceIte] at hconj_entry
    change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' α *
        Equiv.Perm.permMatrix ℕ π) (cCast idx₁)) (cCast idx₂) = 0 at hconj_entry
    rw [permMatrix_conj_nat_apply] at hconj_entry
    have hπ₁ : π.symm (cCast idx₁) = eκ.symm l := by
      change π.symm (cCast (eBlock.symm l)) = eκ.symm l
      simp [eBlock, cCast]
    have hπ₂ : π.symm (cCast idx₂) = eκ.symm k := by
      change π.symm (cCast (eBlock.symm k)) = eκ.symm k
      simp [eBlock, cCast]
    rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_entry
    have hrepr_eq : bM'.repr (α • bM' (eκ.symm k)) (eκ.symm l) = bM.repr (α • bM k) l := by
      simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
    rw [hrepr_eq] at hconj_entry
    have hnonneg := hα_nonneg k l
    omega
  have hα_closed : ∀ x ∈ Submodule.span ℤ (bM '' S),
      α • x ∈ Submodule.span ℤ (bM '' S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hk, rfl⟩
      have hrepr : α • bM k = ∑ l : κ, bM.repr (α • bM k) l • bM l := (bM.sum_repr _).symm
      rw [hrepr]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      by_cases hl : l ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
      · rw [hα_repr k hk l hl, zero_smul]
        exact Submodule.zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
    | smul n a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ n ha
  have hpow_closed : ∀ s : ℕ, ∀ x ∈ Submodule.span ℤ (bM '' S),
      (α ^ s) • x ∈ Submodule.span ℤ (bM '' S) := by
    intro s
    induction s with
    | zero => intro x hx; simpa using hx
    | succ s ih =>
      intro x hx
      rw [pow_succ', mul_smul]
      exact hα_closed _ (ih x hx)
  rw [isZPlusSubmodule_iff_repr_eq_zero bR bM S]
  intro e k hk l hl
  have he_pow : bR e = α ^ (e 0 : ℕ) := by
    apply Subtype.ext
    change ((bR e : R) : ℝ) = (radicalRoot m d) ^ (e 0 : ℕ)
    rw [radicalBasis_apply, radicalMonomial_eq_prod_pow, Fintype.prod_unique]
    rfl
  have hmem : bR e • bM k ∈ Submodule.span ℤ (bM '' S) := by
    rw [he_pow]
    exact hpow_closed (e 0 : ℕ) (bM k) (Submodule.subset_span ⟨k, hk, rfl⟩)
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  rcases hmem with ⟨c, hc_supp, hc_eq⟩
  have hrepr : c = bM.repr (bR e • bM k) := by
    have hcoe : bM.repr.symm c = Finsupp.linearCombination ℤ bM c :=
      DFunLike.congr_fun bM.coe_repr_symm c
    apply bM.repr.symm.injective
    rw [bM.repr.symm_apply_apply, hcoe, hc_eq]
  rw [← hrepr]
  exact Finsupp.notMem_support_iff.mp fun hsupp ↦ hl (hc_supp hsupp)

private theorem singleRadical_block_card_eq_one {m d t n : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM)
    (eκ : Fin n ≃ κ) (hnt : n = t * m) (π : Equiv.Perm (Fin n)) (blocks : Fin t → Fin m → ℕ)
    (hconj : ((Equiv.Perm.permMatrix ℕ π⁻¹) *
        natActionMatrix (bM.reindex eκ.symm)
          (⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩ :
            radicalSubring m (fun _ : Fin 1 ↦ d)) *
        (Equiv.Perm.permMatrix ℕ π)).reindex
        (Fin.castOrderIso hnt).toEquiv (Fin.castOrderIso hnt).toEquiv =
          blockDiagCyclic blocks) :
    t = 1 := by
  classical
  have hnonempty : Nonempty κ := nonempty_of_isIrreducible hirr
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    exact Fin.elim0 (eκ.symm (Classical.arbitrary κ))
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq : t = 0 := Nat.eq_zero_of_not_pos ht0
    rw [ht_eq, zero_mul] at hnt
    omega
  by_contra ht_ne
  have ht_gt : 1 < t := lt_of_le_of_ne ht_pos (Ne.symm ht_ne)
  let q₀ : Fin t := ⟨0, ht_pos⟩
  let q₁ : Fin t := ⟨1, ht_gt⟩
  let eBlock : Fin (t * m) ≃ κ :=
    ((Fin.castOrderIso hnt).toEquiv.symm.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
  let S : Set κ := {k : κ | (finProdFinEquiv.symm (eBlock.symm k)).1 = q₀}
  have hS_sub := block_closed_under_single_radical hm hd hbM eκ hnt π blocks hconj q₀
  rcases hirr.2 S hS_sub with h_empty | h_univ
  · let k₀ : κ := eBlock (finProdFinEquiv (q₀, ⟨0, hm⟩))
    have hk₀ : k₀ ∈ S := by
      change (finProdFinEquiv.symm (eBlock.symm k₀)).1 = q₀
      simp [k₀]
    rw [h_empty] at hk₀
    exact hk₀
  · let k₁ : κ := eBlock (finProdFinEquiv (q₁, ⟨0, hm⟩))
    have hk₁ : k₁ ∈ S := h_univ.symm ▸ Set.mem_univ k₁
    have hq_eq : q₁ = q₀ := by
      have h1 : (finProdFinEquiv.symm (eBlock.symm k₁)).1 = q₀ := hk₁
      simpa [k₁] using h1
    have hval : q₁.1 = q₀.1 := congrArg Fin.val hq_eq
    change 1 = 0 at hval
    exact one_ne_zero hval

/-- Repaired `Theorem 3.2(i)`: every irreducible $\mathbb{Z}_+$-module `(M, bM)` over
`ℤ[d^(1/m)]` (`0 < m`, `IsNotPrimePower m d`) has rank `m`. -/
theorem irreducible_single_radical_card_eq {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M] [Fintype κ]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM) :
    Fintype.card κ = m := by
  classical
  let R := radicalSubring m (fun _ : Fin 1 ↦ d)
  let α : R := ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  let n : ℕ := Fintype.card κ
  let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let bM' := bM.reindex eκ.symm
  have hα_nonneg : ∀ l j : Fin n, 0 ≤ bM'.repr (α • bM' j) l := fun l j ↦ by
    simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
      alpha_smul_nonneg_single hm hd hbM (eκ j) (eκ l)
  have hmat_pow := natActionMatrix_pow_eq_smul_one hα_nonneg (alpha_pow_eq_d_single hm)
  obtain ⟨t, hnt, π, blocks, _, hconj⟩ := pow_eq_smul_one_decomp hm hd hmat_pow
  have ht1 := singleRadical_block_card_eq_one hm hd hbM hirr eκ hnt π blocks hconj
  simpa [n, ht1] using hnt

/-- Repaired `Theorem 3.2(ii)` (and full `Theorem 3.2`): every irreducible $\mathbb{Z}_+$-module
`(M, bM)` over `ℤ[d^(1/m)]` (`0 < m`, `IsNotPrimePower m d`) has rank `m`, and there exist
`b : Fin m → ℕ` with `∏ i, b i = d` (and `∀ i, 0 < b i`) such that `(M, bM)` is isomorphic as a
$\mathbb{Z}_+$-module to `(singleRadicalSubmodule hm hd.1 hprod, singleRadicalBasis)`. -/
theorem irreducible_single_radical_classification {m d : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M] [Fintype κ]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM) :
    Fintype.card κ = m ∧
      ∃ (b : Fin m → ℕ) (hprod : ∏ i : Fin m, b i = d),
        (∀ i : Fin m, 0 < b i) ∧
        AreZPlusIso (radicalSubring m (fun _ : Fin 1 ↦ d))
          bM (singleRadicalBasis hm hd hprod) := by
  classical
  let R := radicalSubring m (fun _ : Fin 1 ↦ d)
  let hcop : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime d d) := fun ⦃_ _ : Fin 1⦄ h ↦
    absurd (Subsingleton.elim _ _) h
  let bR := radicalBasis hm (fun _ ↦ hd) hcop
  let α : R := ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  let n : ℕ := Fintype.card κ
  let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let bM' := bM.reindex eκ.symm
  have hα_nonneg' : ∀ l j : Fin n, 0 ≤ bM'.repr (α • bM' j) l := fun l j ↦ by
    simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
      alpha_smul_nonneg_single hm hd hbM (eκ j) (eκ l)
  have hmat_pow := natActionMatrix_pow_eq_smul_one hα_nonneg' (alpha_pow_eq_d_single hm)
  obtain ⟨t, hnt, π, blocks, hblocks_prod, hconj⟩ := pow_eq_smul_one_decomp hm hd hmat_pow
  have ht1 := singleRadical_block_card_eq_one hm hd hbM hirr eκ hnt π blocks hconj
  have hcard : Fintype.card κ = m := by simpa [n, ht1] using hnt
  refine ⟨hcard, ?_⟩
  let q₀ : Fin t := ⟨0, ht1 ▸ Nat.one_pos⟩
  let b : Fin m → ℕ := blocks q₀
  have hprod : ∏ i : Fin m, b i = d := hblocks_prod q₀
  have hb_pos : ∀ i : Fin m, 0 < b i := fun i ↦
    Nat.pos_of_dvd_of_pos (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ i)) hd.1
  refine ⟨b, hprod, hb_pos, ?_⟩
  let eBlock : Fin (t * m) ≃ κ :=
    ((Fin.castOrderIso hnt).toEquiv.symm.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
  have htm : t * m = m := by rw [ht1, one_mul]
  let φκ : Fin m ≃ κ := ((Fin.castOrderIso htm).toEquiv.symm).trans eBlock
  let bM_m := bM.reindex φκ.symm
  have hmat_α : natActionMatrix bM_m α = cyclicMatrix b := by
    ext l j
    let idx₁ : Fin (t * m) := (Fin.castOrderIso htm).toEquiv.symm l
    let idx₂ : Fin (t * m) := (Fin.castOrderIso htm).toEquiv.symm j
    have hidx₁ : idx₁ = finProdFinEquiv (q₀, l) := by
      apply Fin.ext
      change l.1 = l.1 + m * q₀.1
      have hq0_val : q₀.1 = 0 := rfl
      rw [hq0_val, mul_zero, add_zero]
    have hidx₂ : idx₂ = finProdFinEquiv (q₀, j) := by
      apply Fin.ext
      change j.1 = j.1 + m * q₀.1
      have hq0_val : q₀.1 = 0 := rfl
      rw [hq0_val, mul_zero, add_zero]
    have hconj_e := congrFun (congrFun hconj idx₁) idx₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hidx₁, hidx₂, blockDiagCyclic_apply]
      at hconj_e
    simp only [↓reduceIte] at hconj_e
    rw [← hidx₁, ← hidx₂] at hconj_e
    let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
    change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' α *
        Equiv.Perm.permMatrix ℕ π) (cCast idx₁)) (cCast idx₂) = cyclicMatrix b l j at hconj_e
    rw [permMatrix_conj_nat_apply] at hconj_e
    have hπ₁ : π.symm (cCast idx₁) = eκ.symm (φκ l) := by
      simp [φκ, eBlock, cCast, idx₁]
    have hπ₂ : π.symm (cCast idx₂) = eκ.symm (φκ j) := by
      simp [φκ, eBlock, cCast, idx₂]
    rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
    have hrepr_eq : bM'.repr (α • bM' (eκ.symm (φκ j))) (eκ.symm (φκ l)) =
        bM_m.repr (α • bM_m j) l := by
      simp [bM', bM_m, Module.Basis.reindex_apply, Module.Basis.repr_reindex]
    rw [natActionMatrix_apply, ← hrepr_eq]
    exact hconj_e
  have hact_α_eq : actionMatrix bM_m α = actionMatrix (singleRadicalBasis hm hd hprod) α := by
    have h1 : (natActionMatrix bM_m α).map Int.ofNat = actionMatrix bM_m α :=
      natActionMatrix_map_cast fun l j ↦ by
        simpa [bM_m, Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
          alpha_smul_nonneg_single hm hd hbM (φκ j) (φκ l)
    have h2 : (natActionMatrix (singleRadicalBasis hm hd hprod) α).map Int.ofNat =
        actionMatrix (singleRadicalBasis hm hd hprod) α :=
      natActionMatrix_map_cast fun l j ↦ by
        let _ : NeZero m := ⟨hm.ne'⟩
        have hsm : α • singleRadicalBasis hm hd hprod j =
            (b (j - 1) : ℤ) • singleRadicalBasis hm hd hprod (j - 1) := by
          apply Subtype.ext
          change radicalRoot m d * (singleRadicalBasis hm hd hprod j : ℝ) =
            ((b (j - 1) : ℤ) • (singleRadicalBasis hm hd hprod (j - 1) : ℝ))
          rw [singleRadicalBasis_apply, singleRadicalBasis_apply,
            radicalRoot_mul_cyclicProdVector hm hprod hd.1 j]
          simp [zsmul_eq_mul]
        rw [hsm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          (singleRadicalBasis hm hd hprod).repr_self_apply]
        split_ifs
        · exact mul_nonneg (Int.natCast_nonneg _) zero_le_one
        · rw [mul_zero]
    rw [← h1, ← h2, hmat_α, natActionMatrix_singleRadicalBasis hm hd hprod]
  have hiso_m : AreZPlusIso R bM_m (singleRadicalBasis hm hd hprod) := by
    rw [areZPlusIso_iff_conj bR bM_m (singleRadicalBasis hm hd hprod)]
    refine ⟨Equiv.refl (Fin m), fun e ↦ ?_⟩
    have hperm1 :
        Equiv.Perm.permMatrix ℤ (Equiv.refl (Fin m)) = (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext a b
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
    have hinv : (Equiv.refl (Fin m))⁻¹ = Equiv.refl (Fin m) := rfl
    rw [hinv, hperm1, one_mul, mul_one]
    have he_pow : bR e = α ^ (e 0 : ℕ) := by
      apply Subtype.ext
      change ((radicalBasis hm (fun _ ↦ hd) hcop e :
        radicalSubring m (fun _ : Fin 1 ↦ d)) : ℝ) = (radicalRoot m d) ^ (e 0 : ℕ)
      rw [radicalBasis_apply, radicalMonomial_eq_prod_pow, Fintype.prod_unique]
      rfl
    rw [he_pow, ← actionMatrixHom_apply (singleRadicalBasis hm hd hprod), map_pow,
      actionMatrixHom_apply, ← actionMatrixHom_apply bM_m, map_pow,
      actionMatrixHom_apply, hact_α_eq]
  rcases hiso_m with ⟨ψ, π₀, hψ⟩
  refine ⟨ψ, φκ.symm.trans π₀, fun k ↦ ?_⟩
  have hre : bM k = bM_m (φκ.symm k) := by
    simp [bM_m, Module.Basis.reindex_apply]
  rw [hre, hψ (φκ.symm k), Equiv.trans_apply]

/-- Repaired `Theorem 3.2(ii)` stated directly as an isomorphism conclusion. -/
theorem irreducible_single_radical_iso {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M] [Finite κ]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun _ ↦ hd) (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h))
      bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM) :
    ∃ (b : Fin m → ℕ) (hprod : ∏ i : Fin m, b i = d),
      (∀ i : Fin m, 0 < b i) ∧
      AreZPlusIso (radicalSubring m (fun _ : Fin 1 ↦ d))
        bM (singleRadicalBasis hm hd hprod) :=
  let _ : Fintype κ := Fintype.ofFinite κ
  (irreducible_single_radical_classification hm hd hbM hirr).2

/-- Any square-free integer `d ≥ 2` satisfies `IsNotPrimePower m d` for every `m`. -/
theorem isNotPrimePower_of_squarefree {m d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) :
    IsNotPrimePower m d := by
  refine ⟨by omega, fun p hp _ a ha ↦ ?_⟩
  have hadvd : a * a ∣ d := by
    rw [← ha, ← sq]
    exact pow_dvd_pow a hp.two_le
  have hu : IsUnit a := hsq a hadvd
  rw [Nat.isUnit_iff] at hu
  rw [hu, one_pow] at ha
  omega

/-- Repaired `Corollary 3.3`: when `m ≥ 2` and `d ≥ 2` is square-free, `IsNotPrimePower m d`
holds and every irreducible $\mathbb{Z}_+$-module over `ℤ[d^(1/m)]` has rank `m` and is
isomorphic to the explicit cyclic module for some factorization `∏ i, b i = d`. -/
theorem irreducible_single_radical_squarefree {m d : ℕ} (hm : 2 ≤ m) (hd2 : 2 ≤ d)
    (hsq : Squarefree d) {M κ : Type*} [AddCommGroup M]
    [Module (radicalSubring m (fun _ : Fin 1 ↦ d)) M] [Fintype κ]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis (by omega : 0 < m) (fun _ ↦ isNotPrimePower_of_squarefree hd2 hsq)
        (fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h)) bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d)) bM) :
    Fintype.card κ = m ∧
      ∃ (b : Fin m → ℕ) (hprod : ∏ i : Fin m, b i = d),
        (∀ i : Fin m, 0 < b i) ∧
        AreZPlusIso (radicalSubring m (fun _ : Fin 1 ↦ d)) bM
          (singleRadicalBasis (by omega : 0 < m) (isNotPrimePower_of_squarefree hd2 hsq) hprod) :=
  irreducible_single_radical_classification (by omega)
    (isNotPrimePower_of_squarefree hd2 hsq) hbM hirr

end SingleRadicalClassification

end Papers.arxiv_2609_36904
