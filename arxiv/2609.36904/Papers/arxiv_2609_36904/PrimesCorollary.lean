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
public import Papers.arxiv_2609_36904.Classification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Irreducible $\mathbb{Z}_+$-Modules over Prime-Radical Rings and Witness Construction

This module formalizes the final corollary of Section 3 of Surender Kumar and Sumandeep Kaur
(`arXiv:2609.36904`), proving that over `R = ℤ[p₁^(1/m), ..., pᵣ^(1/m)]` for distinct primes
`p_j`, every irreducible $\mathbb{Z}_+$-module `M` is isomorphic to `R` itself as a
$\mathbb{Z}_+$-module, and records a concrete non-degenerate intended-domain witness verifying joint
consistency of the main theorem's hypotheses on `R = ℤ[√2, √3]`.

## Main declarations

* `Papers.arxiv_2609_36904.irreducible_multi_radical_primes_iso_ring`: Section 3 final
  `Corollary` — for `0 < m`, distinct primes `p : Fin r → ℕ`, every irreducible
  $\mathbb{Z}_+$-module `(M, bM)` over `ℤ[p₁^(1/m), ..., pᵣ^(1/m)]` satisfies
  `AreZPlusIso R bM bR`.
* `Papers.arxiv_2609_36904.isIrreducibleZPlusModule_radicalBasis`: every regular
  $\mathbb{Z}_+$-module `(radicalSubring m d, radicalBasis hm hd hcop)` is irreducible.
* `Papers.arxiv_2609_36904.nondegenerate_radicalRing_isIrreducible_witness`: explicit
  non-degenerate witness for `r = 2`, `m = 2`, `d = ![2, 3]` (`R = ℤ[√2, √3]` of rank `4`)
  confirming `IsZPlusRingBasis` and `IsIrreducibleZPlusModule` jointly with `0 < m`,
  `IsNotPrimePower`, and pairwise coprimality.

## Source correspondence

* Section 3, final `Corollary` (lines 732–735): `irreducible_multi_radical_primes_iso_ring`

## Formalization Notes

* For `m = 0` or non-injective primes (`p_i = p_j` with `i ≠ j`), the stated ring notation collapses
  or is undefined; the formal statement explicitly records `0 < m` and `Function.Injective p`.
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section PrimeRadicalCorollary

private theorem prime_factorization_cyclic_eq_single_or_one {m p : ℕ}
    (hp : p.Prime) {b : Fin m → ℕ} (hprod : ∏ i : Fin m, b i = p) :
    ∃ s : Fin m, ∀ i : Fin m, b i = if i = s then p else 1 := by
  classical
  have hnot_all_one : ∃ s : Fin m, b s ≠ 1 := by
    by_contra h_all
    push Not at h_all
    have h1 : ∏ i : Fin m, b i = 1 := Finset.prod_eq_one fun i _ ↦ h_all i
    rw [h1] at hprod
    exact hp.ne_one hprod.symm
  obtain ⟨s, hs⟩ := hnot_all_one
  have hs_dvd : b s ∣ p := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem b (Finset.mem_univ s)
  have hsp : b s = p := (hp.eq_one_or_self_of_dvd (b s) hs_dvd).resolve_left hs
  refine ⟨s, fun i ↦ ?_⟩
  by_cases hi : i = s
  · subst hi
    simp [hsp]
  · simp only [hi, ↓reduceIte]
    have hmul_dvd : b s * b i ∣ ∏ k : Fin m, b k := by
      have hsplit1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) b (Finset.mem_univ s)
      have hsplit2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin m)).erase s) b
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      rw [← hsplit1, ← hsplit2, ← mul_assoc]
      exact dvd_mul_right _ _
    rw [hprod, hsp] at hmul_dvd
    have hi_le : b i ≤ 1 := by
      rcases hmul_dvd with ⟨c, hc⟩
      have hpos : 0 < p := hp.pos
      have hc_eq : p * (b i * c) = p * 1 := by linarith
      have h1 : b i * c = 1 := Nat.mul_left_cancel hpos hc_eq
      exact (Nat.eq_one_of_mul_eq_one_right h1).le
    have hi_pos : 0 < b i := by
      have hi_dvd : b i ∣ p := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem b (Finset.mem_univ i)
      exact Nat.pos_of_dvd_of_pos hi_dvd hp.pos
    omega

private lemma zsmul_basis_eq_zsmul_basis_imp {M κ : Type*} [AddCommGroup M]
    (bM : Module.Basis κ ℤ M) {w₁ w₂ : ℕ} {k₁ k₂ : κ} (hw₁ : 0 < w₁)
    (heq : (w₁ : ℤ) • bM k₁ = (w₂ : ℤ) • bM k₂) : w₁ = w₂ ∧ k₁ = k₂ := by
  classical
  have hk : k₁ = k₂ := by
    by_contra hne
    have hc := congrArg (fun x ↦ bM.repr x k₁) heq
    rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, bM.repr_self_apply, bM.repr_self_apply] at hc
    have hne' : k₂ ≠ k₁ := fun h ↦ hne h.symm
    simp only [↓reduceIte, hne', mul_one, mul_zero] at hc
    exact hw₁.ne' (Int.natCast_inj.mp hc)
  subst hk
  have hc := congrArg (fun x ↦ bM.repr x k₁) heq
  rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, bM.repr_self_apply] at hc
  simp only [↓reduceIte, mul_one] at hc
  exact ⟨Int.natCast_inj.mp hc, rfl⟩

/-- Section 3 final `Corollary`: over `R = ℤ[p₁^(1/m), ..., pᵣ^(1/m)]` where `0 < m` and `p`
consists of distinct primes (`∀ j, (p j).Prime` and `Function.Injective p`), every irreducible
$\mathbb{Z}_+$-module `(M, bM)` of `R` is isomorphic as a $\mathbb{Z}_+$-module to `R` itself
(equipped with `radicalBasis`). -/
theorem irreducible_multi_radical_primes_iso_ring {r m : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp : ∀ j : Fin r, (p j).Prime) (hinj : Function.Injective p)
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m p) M] [Finite κ]
    {bM : Module.Basis κ ℤ M}
    (hbM : IsZPlusModuleBasis
      (radicalBasis hm (fun j ↦ isNotPrimePower_of_prime (hp j))
        (fun _ _ hne ↦ (Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hne)))
      bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m p) bM) :
    AreZPlusIso (radicalSubring m p) bM
      (radicalBasis hm (fun j ↦ isNotPrimePower_of_prime (hp j))
        (fun _ _ hne ↦ (Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hne))) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : NeZero m := ⟨hm.ne'⟩
  let hd : ∀ j : Fin r, IsNotPrimePower m (p j) := fun j ↦ isNotPrimePower_of_prime (hp j)
  let hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (p j₁) (p j₂) :=
    fun _ _ hne ↦ (Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hne)
  let R := radicalSubring m p
  let bR := radicalBasis hm hd hcop
  let α : Fin r → R := fun j ↦ ⟨radicalRoot m (p j), radicalRoot_mem_subring m p j⟩
  have hcard : Fintype.card κ = m ^ r := irreducible_multi_radical_card_eq hm hd hcop hbM hirr
  have hgen_perm : ∀ j : Fin r, ∃ (step : κ → κ) (wt : κ → ℕ),
      (∀ k : κ, 0 < wt k ∧ (wt k = 1 ∨ wt k = p j) ∧ α j • bM k = (wt k : ℤ) • bM (step k)) ∧
      (∀ k : κ, ∏ t ∈ Finset.range m, wt (step^[t] k) = p j ∧ step^[m] k = k) := by
    intro j
    have hα_nonneg : ∀ a c : κ, 0 ≤ bM.repr (α j • bM a) c :=
      alpha_smul_nonneg_multi hm hd hcop hbM j
    let n : ℕ := Fintype.card κ
    let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let bM' := bM.reindex eκ.symm
    have hα_nonneg' : ∀ a c : Fin n, 0 ≤ bM'.repr (α j • bM' c) a := fun a c ↦ by
      simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
        hα_nonneg (eκ c) (eκ a)
    have hpow_α : α j ^ m = (p j : R) := by
      apply Subtype.ext
      change (radicalRoot m (p j)) ^ m = (p j : ℝ)
      exact radicalRoot_pow_m hm
    have hmat := natActionMatrix_pow_eq_smul_one hα_nonneg' hpow_α
    obtain ⟨t, hnt, π, blocks, hblocks_prod, hconj⟩ := pow_eq_smul_one_decomp hm (hd j) hmat
    let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
    let eBlock : Fin (t * m) ≃ κ := (cCast.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
    let blockShift : Equiv.Perm (Fin (t * m)) :=
      { toFun := fun idx ↦
          let q := (finProdFinEquiv.symm idx).1
          let u := (finProdFinEquiv.symm idx).2
          finProdFinEquiv (q, u - 1)
        invFun := fun idx ↦
          let q := (finProdFinEquiv.symm idx).1
          let u := (finProdFinEquiv.symm idx).2
          finProdFinEquiv (q, u + 1)
        left_inv := fun idx ↦ by
          obtain ⟨⟨q, u⟩, rfl⟩ := finProdFinEquiv.surjective idx
          simp
        right_inv := fun idx ↦ by
          obtain ⟨⟨q, u⟩, rfl⟩ := finProdFinEquiv.surjective idx
          simp }
    let σ : Equiv.Perm κ := (eBlock.symm.trans blockShift).trans eBlock
    let wt : κ → ℕ := fun k ↦
      let q := (finProdFinEquiv.symm (eBlock.symm k)).1
      let u := (finProdFinEquiv.symm (eBlock.symm k)).2
      blocks q (u - 1)
    have hσ_eval : ∀ (q : Fin t) (u : Fin m),
        σ (eBlock (finProdFinEquiv (q, u))) = eBlock (finProdFinEquiv (q, u - 1)) := fun q u ↦ by
      change eBlock (blockShift (eBlock.symm (eBlock (finProdFinEquiv (q, u))))) = _
      rw [eBlock.symm_apply_apply]
      dsimp only [blockShift, Equiv.coe_fn_mk]
      rw [finProdFinEquiv.symm_apply_apply]
    have hwt_eval : ∀ (q : Fin t) (u : Fin m),
        wt (eBlock (finProdFinEquiv (q, u))) = blocks q (u - 1) := fun q u ↦ by
      dsimp only [wt]
      rw [eBlock.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
    have hact_k : ∀ k : κ, α j • bM k = (wt k : ℤ) • bM (σ k) := by
      intro k
      obtain ⟨⟨q, u⟩, hidx⟩ := finProdFinEquiv.surjective (eBlock.symm k)
      have hk_eq : k = eBlock (finProdFinEquiv (q, u)) :=
        (eBlock.apply_symm_apply k).symm.trans (congrArg eBlock hidx.symm)
      have hσ_k : σ k = eBlock (finProdFinEquiv (q, u - 1)) := by
        rw [hk_eq, hσ_eval]
      have hwt_k : wt k = blocks q (u - 1) := by
        rw [hk_eq, hwt_eval]
      rw [hwt_k]
      apply bM.repr.injective
      ext c
      by_cases hcl : c = σ k
      · subst hcl
        have hidx' : finProdFinEquiv (q, u - 1) = eBlock.symm (σ k) := by
          rw [hσ_k, Equiv.symm_apply_apply]
        have hconj_e := congrFun (congrFun hconj (eBlock.symm (σ k))) (eBlock.symm k)
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx', ← hidx, blockDiagCyclic_apply,
          hidx', hidx] at hconj_e
        simp only [↓reduceIte, cyclicMatrix_apply] at hconj_e
        have hu_eq : u = (u - 1) + 1 := (sub_add_cancel u 1).symm
        have h_ite : (if u = (u - 1) + 1 then blocks q (u - 1) else 0) = blocks q (u - 1) := by
          split_ifs
          rfl
        rw [h_ite] at hconj_e
        change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' (α j) *
            Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm (σ k)))) (cCast (eBlock.symm k)) =
          blocks q (u - 1) at hconj_e
        rw [permMatrix_conj_nat_apply_multi] at hconj_e
        have hπ₁ : π.symm (cCast (eBlock.symm (σ k))) = eκ.symm (σ k) := by
          rw [Equiv.symm_apply_eq]; rfl
        have hπ₂ : π.symm (cCast (eBlock.symm k)) = eκ.symm k := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
        have hrepr_eq :
            bM'.repr (α j • bM' (eκ.symm k)) (eκ.symm (σ k)) = bM.repr (α j • bM k) (σ k) := by
          simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
        rw [hrepr_eq] at hconj_e
        have hnon := hα_nonneg k (σ k)
        have hc_eq : bM.repr (α j • bM k) (σ k) = (blocks q (u - 1) : ℤ) := by omega
        rw [hc_eq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
        simp
      · obtain ⟨⟨qc, uc⟩, hqc⟩ := finProdFinEquiv.surjective (eBlock.symm c)
        have hne_pair : (qc, uc) ≠ (q, u - 1) := by
          intro heq
          apply hcl
          have h1 : eBlock.symm c = eBlock.symm (σ k) := by
            calc eBlock.symm c = finProdFinEquiv (qc, uc) := hqc.symm
              _ = finProdFinEquiv (q, u - 1) := congrArg finProdFinEquiv heq
              _ = eBlock.symm (σ k) := by rw [hσ_k, Equiv.symm_apply_apply]
          exact eBlock.symm.injective h1
        have hconj_e := congrFun (congrFun hconj (eBlock.symm c)) (eBlock.symm k)
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hqc, ← hidx, blockDiagCyclic_apply]
          at hconj_e
        have hcy0 : (if qc = q then cyclicMatrix (blocks qc) uc u else 0) = 0 := by
          by_cases hqq : qc = q
          · subst hqq
            simp only [↓reduceIte, cyclicMatrix_apply]
            have hu_ne : u ≠ uc + 1 := by
              intro h; apply hne_pair; ext
              · rfl
              · have hu' : u - 1 = uc := by rw [h]; abel
                exact congrArg Fin.val hu'.symm
            simp [hu_ne]
          · simp [hqq]
        rw [hcy0, hqc, hidx] at hconj_e
        change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' (α j) *
            Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm c))) (cCast (eBlock.symm k)) =
          0 at hconj_e
        rw [permMatrix_conj_nat_apply_multi] at hconj_e
        have hπ₁ : π.symm (cCast (eBlock.symm c)) = eκ.symm c := by
          rw [Equiv.symm_apply_eq]; rfl
        have hπ₂ : π.symm (cCast (eBlock.symm k)) = eκ.symm k := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
        have hrepr_eq : bM'.repr (α j • bM' (eκ.symm k)) (eκ.symm c) = bM.repr (α j • bM k) c := by
          simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
        rw [hrepr_eq] at hconj_e
        have hnon := hα_nonneg k c
        have hc0 : bM.repr (α j • bM k) c = 0 := by omega
        have hlc : σ k ≠ c := fun h ↦ hcl h.symm
        rw [hc0, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
        simp [hlc]
    refine ⟨σ, wt, fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨⟨q, u⟩, hidx⟩ := finProdFinEquiv.surjective (eBlock.symm k)
      have hk_eq : k = eBlock (finProdFinEquiv (q, u)) :=
        (eBlock.apply_symm_apply k).symm.trans (congrArg eBlock hidx.symm)
      have hwt_k : wt k = blocks q (u - 1) := by rw [hk_eq, hwt_eval]
      have hdvd : wt k ∣ p j := by
        rw [hwt_k, ← hblocks_prod q]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      have hpos : 0 < wt k := Nat.pos_of_dvd_of_pos hdvd (hp j).pos
      obtain ⟨s, hs⟩ := prime_factorization_cyclic_eq_single_or_one (hp j) (hblocks_prod q)
      refine ⟨hpos, ?_, hact_k k⟩
      rw [hwt_k, hs (u - 1)]
      split_ifs <;> simp
    · have hiter_eq : ∀ n₀ : ℕ, σ^[n₀] k =
          eBlock (finProdFinEquiv ((finProdFinEquiv.symm (eBlock.symm k)).1,
            (finProdFinEquiv.symm (eBlock.symm k)).2 - Fin.ofNat m n₀)) := by
        intro n₀
        induction n₀ with
        | zero =>
          have h0 : Fin.ofNat m 0 = 0 := Fin.ext (by simp)
          rw [Function.iterate_zero_apply, h0, sub_zero, Prod.mk.eta,
            finProdFinEquiv.apply_symm_apply, eBlock.apply_symm_apply]
        | succ n₀ ih =>
          rw [Function.iterate_succ_apply', ih, hσ_eval]
          congr 2
          ext
          · rfl
          · have h1 : Fin.ofNat m 1 = 1 := Fin.ext (by simp)
            have hadd : Fin.ofNat m (n₀ + 1) = Fin.ofNat m n₀ + Fin.ofNat m 1 :=
              Fin.ext (by simp [Fin.val_add])
            have hsub :
                (finProdFinEquiv.symm (eBlock.symm k)).2 - Fin.ofNat m (n₀ + 1) =
                  ((finProdFinEquiv.symm (eBlock.symm k)).2 - Fin.ofNat m n₀) - 1 := by
              rw [hadd, h1]; abel
            rw [hsub]
      have hpow_iter : (α j ^ m) • bM k =
          ((∏ t ∈ Finset.range m, wt (σ^[t] k) : ℕ) : ℤ) • bM (σ^[m] k) := by
        have hstep_pow : ∀ n₀ : ℕ, (α j ^ n₀) • bM k =
            ((∏ t ∈ Finset.range n₀, wt (σ^[t] k) : ℕ) : ℤ) • bM (σ^[n₀] k) := by
          intro n₀
          induction n₀ with
          | zero => simp
          | succ n₀ ih =>
            rw [pow_succ', mul_smul, ih, smul_comm, hact_k (σ^[n₀] k), smul_smul,
              Finset.prod_range_succ, Function.iterate_succ_apply']
            push_cast
            ring_nf
        exact hstep_pow m
      have hm0 : Fin.ofNat m m = 0 := Fin.ext (by simp)
      have hm_eq : σ^[m] k = k := by
        rw [hiter_eq m, hm0, sub_zero, Prod.mk.eta, finProdFinEquiv.apply_symm_apply,
          eBlock.apply_symm_apply]
      rw [hpow_α, hm_eq] at hpow_iter
      have h1 : ((p j : R) • bM k) = (p j : ℤ) • bM k := by
        rw [Nat.cast_smul_eq_nsmul R (p j) (bM k), natCast_zsmul]
      rw [h1] at hpow_iter
      exact ⟨(zsmul_basis_eq_zsmul_basis_imp bM (hp j).pos hpow_iter).1.symm, hm_eq⟩
  choose step wt hwt_prop hstep_cycle using hgen_perm
  have hwt_pos : ∀ j k, 0 < wt j k := fun j k ↦ (hwt_prop j k).1
  have hwt_cases : ∀ j k, wt j k = 1 ∨ wt j k = p j := fun j k ↦ (hwt_prop j k).2.1
  have hact : ∀ j k, α j • bM k = (wt j k : ℤ) • bM (step j k) := fun j k ↦ (hwt_prop j k).2.2
  have hcomm_pair : ∀ (i j : Fin r) (k : κ),
      step i (step j k) = step j (step i k) ∧
        wt i k * wt j (step i k) = wt j k * wt i (step j k) := by
    intro i j k
    have hcomm : α j • (α i • bM k) = α i • (α j • bM k) := by
      rw [← mul_smul, mul_comm (α j) (α i), mul_smul]
    have hL : α j • (α i • bM k) =
        ((wt i k * wt j (step i k) : ℕ) : ℤ) • bM (step j (step i k)) := by
      rw [hact i k, smul_comm, hact j (step i k), smul_smul]
      push_cast
      rfl
    have hR : α i • (α j • bM k) =
        ((wt j k * wt i (step j k) : ℕ) : ℤ) • bM (step i (step j k)) := by
      rw [hact j k, smul_comm, hact i (step j k), smul_smul]
      push_cast
      rfl
    rw [hL, hR] at hcomm
    have hw_pos : 0 < wt i k * wt j (step i k) := Nat.mul_pos (hwt_pos i k) (hwt_pos j (step i k))
    obtain ⟨hw_eq, hk_eq⟩ := zsmul_basis_eq_zsmul_basis_imp bM hw_pos hcomm
    exact ⟨hk_eq.symm, hw_eq⟩
  have hstep_comm : ∀ (i j : Fin r) (k : κ), step i (step j k) = step j (step i k) :=
    fun i j k ↦ (hcomm_pair i j k).1
  have hwt_step_ne : ∀ {i j : Fin r}, i ≠ j → ∀ k : κ, wt i (step j k) = wt i k := by
    intro i j hij k
    have heq := (hcomm_pair i j k).2
    have hpi_not_j : ∀ x : κ, ¬ (p i ∣ wt j x) := fun x hdvd ↦ by
      rcases hwt_cases j x with h1 | hpj
      · rw [h1] at hdvd; exact (hp i).not_dvd_one hdvd
      · rw [hpj] at hdvd
        exact hij (hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hdvd))
    rcases hwt_cases i k with hik | hik
    · rcases hwt_cases i (step j k) with his | his
      · rw [hik, his]
      · exfalso
        have hdvd_R : p i ∣ wt j k * wt i (step j k) := by
          rw [his]; exact dvd_mul_left (p i) (wt j k)
        rw [← heq, hik, one_mul] at hdvd_R
        exact hpi_not_j (step i k) hdvd_R
    · rcases hwt_cases i (step j k) with his | his
      · exfalso
        have hdvd_L : p i ∣ wt i k * wt j (step i k) := by
          rw [hik]; exact dvd_mul_right (p i) (wt j (step i k))
        rw [heq, his, mul_one] at hdvd_L
        exact hpi_not_j k hdvd_L
      · rw [hik, his]
  have hstep_iter_comm : ∀ (i j : Fin r) (n : ℕ) (k : κ),
      step i ((step j)^[n] k) = (step j)^[n] (step i k) := by
    intro i j n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply', hstep_comm i j, ih k, Function.iterate_succ_apply']
  have hstep_iter_comm2 : ∀ (i j : Fin r) (n₁ n₂ : ℕ) (k : κ),
      (step i)^[n₁] ((step j)^[n₂] k) = (step j)^[n₂] ((step i)^[n₁] k) := by
    intro i j n₁
    induction n₁ with
    | zero => intro n₂ k; rfl
    | succ n₁ ih =>
      intro n₂ k
      rw [Function.iterate_succ_apply', ih n₂ k, hstep_iter_comm, Function.iterate_succ_apply']
  have hwt_iter_ne : ∀ {i j : Fin r}, i ≠ j → ∀ (n : ℕ) (k : κ),
      wt i ((step j)^[n] k) = wt i k := by
    intro i j hij n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply', hwt_step_ne hij, ih k]
  have hbase_finset : ∀ s : Finset (Fin r),
      ∃ k₀ : κ, ∀ j ∈ s, wt j ((step j)^[m - 1] k₀) = p j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hnonκ : Nonempty κ := nonempty_of_isIrreducible hirr
      exact ⟨Classical.arbitrary κ, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert j s hjs ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      have hprod_p : ∏ t ∈ Finset.range m, wt j ((step j)^[t] k₀) = p j := (hstep_cycle j k₀).1
      have hnot_all_one : ∃ t ∈ Finset.range m, wt j ((step j)^[t] k₀) ≠ 1 := by
        by_contra h_all
        push Not at h_all
        have h1 : ∏ t ∈ Finset.range m, wt j ((step j)^[t] k₀) = 1 :=
          Finset.prod_eq_one fun t ht ↦ h_all t ht
        rw [h1] at hprod_p
        exact (hp j).ne_one hprod_p.symm
      obtain ⟨t₀, _, ht₀_ne⟩ := hnot_all_one
      have ht₀_p : wt j ((step j)^[t₀] k₀) = p j :=
        (hwt_cases j ((step j)^[t₀] k₀)).resolve_left ht₀_ne
      refine ⟨(step j)^[t₀ + 1] k₀, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi_s
      · have hm_eq : (m - 1) + (t₀ + 1) = t₀ + m := by omega
        have hstep_eq : (step i)^[m - 1] ((step i)^[t₀ + 1] k₀) = (step i)^[t₀] k₀ := by
          rw [← Function.iterate_add_apply, hm_eq, Function.iterate_add_apply,
            (hstep_cycle i k₀).2]
        rw [hstep_eq, ht₀_p]
      · have hij : i ≠ j := fun h ↦ hjs (h ▸ hi_s)
        rw [hstep_iter_comm2, hwt_iter_ne hij]
        exact hk₀ i hi_s
  obtain ⟨k₀, hk₀⟩ := hbase_finset Finset.univ
  have hwt_lt_one : ∀ (j : Fin r) (k : κ), wt j ((step j)^[m - 1] k) = p j →
      ∀ t : ℕ, t < m - 1 → wt j ((step j)^[t] k) = 1 := by
    intro j k hk t htm
    rcases hwt_cases j ((step j)^[t] k) with h1 | htp
    · exact h1
    · exfalso
      have hprod_p : ∏ u ∈ Finset.range m, wt j ((step j)^[u] k) = p j := (hstep_cycle j k).1
      have hm1_mem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have ht_mem : t ∈ (Finset.range m).erase (m - 1) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hsplit1 :=
        Finset.mul_prod_erase (Finset.range m) (fun u ↦ wt j ((step j)^[u] k)) hm1_mem
      have hsplit2 := Finset.mul_prod_erase ((Finset.range m).erase (m - 1))
        (fun u ↦ wt j ((step j)^[u] k)) ht_mem
      have hdvd_pp : p j * p j ∣ p j := by
        refine ⟨∏ x ∈ ((Finset.range m).erase (m - 1)).erase t, wt j ((step j)^[x] k), ?_⟩
        calc p j = ∏ u ∈ Finset.range m, wt j ((step j)^[u] k) := hprod_p.symm
          _ = wt j ((step j)^[m - 1] k) *
                (wt j ((step j)^[t] k) *
                  ∏ x ∈ ((Finset.range m).erase (m - 1)).erase t, wt j ((step j)^[x] k)) := by
              rw [← hsplit1, ← hsplit2]
          _ = p j * p j *
                ∏ x ∈ ((Finset.range m).erase (m - 1)).erase t, wt j ((step j)^[x] k) := by
              rw [hk, htp, mul_assoc]
      have hle : p j * p j ≤ p j := Nat.le_of_dvd (hp j).pos hdvd_pp
      have hgt : p j < p j * p j := by nlinarith [(hp j).one_lt]
      omega
  have hpow_step : ∀ (j : Fin r) (k : κ), wt j ((step j)^[m - 1] k) = p j →
      ∀ n : ℕ, n < m → (α j ^ n) • bM k = bM ((step j)^[n] k) := by
    intro j k hk n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn_lt : n < m - 1 := by omega
      have hstep_n := ih (Nat.lt_of_succ_lt hn)
      rw [pow_succ', mul_smul, hstep_n, hact j ((step j)^[n] k), hwt_lt_one j k hk n hn_lt,
        Int.natCast_one, one_smul]
      exact congrArg bM (Function.iterate_succ_apply' (step j) n k).symm
  have hfinset_hit : ∀ s : Finset (Fin r), ∀ (e : Fin r → Fin m) (k : κ),
      (∀ i ∈ s, wt i ((step i)^[m - 1] k) = p i) →
      ∃ l : κ, (∏ j ∈ s, α j ^ (e j : ℕ)) • bM k = bM l := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ k _
      exact ⟨k, by simp⟩
    | @insert j s hjs ih =>
      intro e k hk
      let k' : κ := (step j)^[(e j : ℕ)] k
      have hk' : ∀ i ∈ s, wt i ((step i)^[m - 1] k') = p i := by
        intro i hi
        have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
        change wt i ((step i)^[m - 1] ((step j)^[(e j : ℕ)] k)) = p i
        rw [hstep_iter_comm2, hwt_iter_ne hij]
        exact hk i (Finset.mem_insert_of_mem hi)
      obtain ⟨l, hl⟩ := ih e k' hk'
      refine ⟨l, ?_⟩
      rw [Finset.prod_insert hjs, mul_comm, mul_smul,
        hpow_step j k (hk j (Finset.mem_insert_self j s)) (e j : ℕ) (e j).2]
      exact hl
  have hhit : ∀ e : Fin r → Fin m, ∃ l : κ, bR e • bM k₀ = bM l := by
    intro e
    have hb_prod : bR e = ∏ j : Fin r, α j ^ (e j : ℕ) := by
      apply Subtype.ext
      change ((bR e : R) : ℝ) = ((∏ j : Fin r, α j ^ (e j : ℕ) : R) : ℝ)
      rw [radicalBasis_apply, radicalMonomial_eq_prod_pow]
      push_cast
      rfl
    rw [hb_prod]
    exact hfinset_hit Finset.univ e k₀ (fun i _ ↦ hk₀ i (Finset.mem_univ i))
  choose φ hφ using hhit
  have hφ_surj : Function.Surjective φ := by
    let S : Set κ := Set.range φ
    have hS_sub : IsZPlusSubmodule R bM S := by
      rw [isZPlusSubmodule_iff_repr_eq_zero bR bM S]
      intro e₁ k hk l hl
      rcases hk with ⟨e₂, rfl⟩
      let c : ℕ := ∏ q : Fin r, p q ^ (((e₁ q : ℕ) + (e₂ q : ℕ)) / m)
      let e₃ : Fin r → Fin m := fun q ↦ ⟨((e₁ q : ℕ) + (e₂ q : ℕ)) % m, Nat.mod_lt _ hm⟩
      have hmul_b : bR e₁ * bR e₂ = (c : ℤ) • bR e₃ := by
        apply Subtype.ext
        change ((bR e₁ : R) : ℝ) * ((bR e₂ : R) : ℝ) = ((c : ℤ) • ((bR e₃ : R) : ℝ))
        rw [radicalBasis_apply, radicalBasis_apply, radicalBasis_apply,
          radicalMonomial_mul hm (fun q ↦ (hp q).pos) e₁ e₂]
        simp [c, e₃, zsmul_eq_mul]
      have heq : bR e₁ • bM (φ e₂) = (c : ℤ) • bM (φ e₃) := by
        calc bR e₁ • bM (φ e₂) = bR e₁ • (bR e₂ • bM k₀) := by rw [← hφ e₂]
          _ = (bR e₁ * bR e₂) • bM k₀ := by rw [mul_smul]
          _ = ((c : ℤ) • bR e₃) • bM k₀ := by rw [hmul_b]
          _ = (c : ℤ) • (bR e₃ • bM k₀) := by rw [smul_assoc]
          _ = (c : ℤ) • bM (φ e₃) := by rw [hφ e₃]
      have hne : φ e₃ ≠ l := fun h ↦ hl (h ▸ ⟨e₃, rfl⟩)
      rw [heq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
      simp [hne]
    rcases hirr.2 S hS_sub with h_empty | h_univ
    · have hmem : φ (fun _ ↦ ⟨0, hm⟩) ∈ S := ⟨fun _ ↦ ⟨0, hm⟩, rfl⟩
      rw [h_empty] at hmem
      exact absurd hmem (Set.notMem_empty _)
    · intro l
      have hl : l ∈ S := h_univ.symm ▸ Set.mem_univ l
      exact hl
  have hcard_eq : Fintype.card (Fin r → Fin m) = Fintype.card κ := by
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩
  let eφ : (Fin r → Fin m) ≃ κ := Equiv.ofBijective φ hφ_bij
  let ψ : R →ₗ[R] M :=
    { toFun := fun x ↦ x • bM k₀
      map_add' := fun x y ↦ add_smul x y (bM k₀)
      map_smul' := fun r x ↦ mul_smul r x (bM k₀) }
  have hiso_rev : AreZPlusIso R bR bM := ⟨ψ, eφ, fun e ↦ hφ e⟩
  exact hiso_rev.symm

end PrimeRadicalCorollary

section IntendedDomainWitness

/-- Every regular $\mathbb{Z}_+$-module `(radicalSubring m d, radicalBasis hm hd hcop)` is an
irreducible $\mathbb{Z}_+$-module over `radicalSubring m d`. -/
theorem isIrreducibleZPlusModule_radicalBasis {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) :
    IsIrreducibleZPlusModule (radicalSubring m d) (radicalBasis hm hd hcop) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let R := radicalSubring m d
  let bR := radicalBasis hm hd hcop
  refine ⟨⟨⟨1, 0, one_ne_zero⟩⟩, fun S hS ↦ ?_⟩
  by_cases hne : S = ∅
  · left; exact hne
  · right
    obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [isZPlusSubmodule_iff_repr_eq_zero bR bR S] at hS
    ext e
    simp only [Set.mem_univ, iff_true]
    by_contra he_not
    let e₁ : Fin r → Fin m := fun j ↦ e j - e₀ j
    let c : ℕ := ∏ j : Fin r, d j ^ (((e₁ j : ℕ) + (e₀ j : ℕ)) / m)
    have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ pow_pos (hd j).1 _
    have hmod : ∀ j : Fin r, ⟨((e₁ j : ℕ) + (e₀ j : ℕ)) % m, Nat.mod_lt _ hm⟩ = e j := by
      intro j
      have he_eq : e₁ j + e₀ j = e j := sub_add_cancel (e j) (e₀ j)
      have hval : ((e₁ j : ℕ) + (e₀ j : ℕ)) % m = (e₁ j + e₀ j : Fin m).1 := by
        simp [Fin.val_add]
      exact Fin.ext (show ((e₁ j : ℕ) + (e₀ j : ℕ)) % m = (e j).1 by rw [hval, he_eq])
    have hmul : bR e₁ * bR e₀ = (c : ℤ) • bR e := by
      apply Subtype.ext
      change ((bR e₁ : R) : ℝ) * ((bR e₀ : R) : ℝ) = ((c : ℤ) • ((bR e : R) : ℝ))
      rw [radicalBasis_apply, radicalBasis_apply, radicalBasis_apply,
        radicalMonomial_mul hm (fun j ↦ (hd j).1) e₁ e₀]
      have hfun : (fun j : Fin r ↦ ⟨((e₁ j : ℕ) + (e₀ j : ℕ)) % m, Nat.mod_lt _ hm⟩) = e :=
        funext hmod
      rw [hfun]
      simp [c, zsmul_eq_mul]
    have hzero := hS e₁ e₀ he₀ e he_not
    change bR.repr (bR e₁ * bR e₀) e = 0 at hzero
    rw [hmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bR.repr_self_apply] at hzero
    simp only [↓reduceIte, mul_one] at hzero
    exact hc_pos.ne' (Int.natCast_inj.mp hzero)

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of all
hypotheses of `Theorem 3.4` (`irreducible_multi_radical_classification`) and the final prime
corollary (`irreducible_multi_radical_primes_iso_ring`) on `R = ℤ[√2, √3]` (`r = 2`, `m = 2`,
`d = ![2, 3]`, rank `4`). -/
theorem nondegenerate_radicalRing_isIrreducible_witness :
    let d : Fin 2 → ℕ := ![2, 3]
    let hm : 0 < (2 : ℕ) := by decide
    let hp : ∀ j : Fin 2, (d j).Prime := fun j ↦ by fin_cases j <;> decide
    let hinj : Function.Injective d := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    let hd : ∀ j : Fin 2, IsNotPrimePower 2 (d j) := fun j ↦ isNotPrimePower_of_prime (hp j)
    let hcop : Pairwise fun j₁ j₂ : Fin 2 ↦ Nat.Coprime (d j₁) (d j₂) :=
      fun _ _ hne ↦ (Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hne)
    let bR := radicalBasis hm hd hcop
    IsZPlusRingBasis bR ∧
      IsZPlusModuleBasis bR bR ∧
      IsIrreducibleZPlusModule (radicalSubring 2 d) bR ∧
      Fintype.card (Fin 2 → Fin 2) = 4 ∧
      Module.finrank ℤ (radicalSubring 2 d) = 4 := by
  dsimp only
  let d : Fin 2 → ℕ := ![2, 3]
  let hm : 0 < (2 : ℕ) := by decide
  let hp : ∀ j : Fin 2, (d j).Prime := fun j ↦ by fin_cases j <;> decide
  let hinj : Function.Injective d := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  let hd : ∀ j : Fin 2, IsNotPrimePower 2 (d j) := fun j ↦ isNotPrimePower_of_prime (hp j)
  let hcop : Pairwise fun j₁ j₂ : Fin 2 ↦ Nat.Coprime (d j₁) (d j₂) :=
    fun _ _ hne ↦ (Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hne)
  let bR := radicalBasis hm hd hcop
  have hring : IsZPlusRingBasis bR := isZPlusRingBasis_radicalBasis hm hd hcop
  refine ⟨hring, hring.2, isIrreducibleZPlusModule_radicalBasis hm hd hcop, by decide, ?_⟩
  rw [finrank_radicalSubring hm hd hcop]
  norm_num

end IntendedDomainWitness

end Papers.arxiv_2609_36904
