module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Papers.arxiv_2610_15869.RealModules

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Comparison with the Coordinate Definition on Free Modules (Theorem C)

Formalization of Section 5 (`\label{sec:comparison}`) of Jakob Cimprič, *Semiprime and real
submodules of arbitrary modules are intersections of prime and real prime submodules*
(`arXiv:2610.15869`).

We establish the tensor-square kernel identification
$\ker(\pi \otimes \pi) = \mathrm{im}(M \otimes N + N \otimes M \to M \otimes M)$ for an arbitrary
$R$-submodule $N \le M$ (`\label{lem:tensorM}`), the flatness embedding remark when $M$ is flat,
Theorem C (`\label{thmC}`) showing that realness of $N \le R^n$, the tensor-image condition, and
the coordinate condition `(C)` are equivalent, the combined Theorem B + Theorem C decomposition of
coordinate-real submodules of $R^n$ into real prime submodules, and the extension to arbitrary
modules via presentations $R^{(I)} \twoheadrightarrow M$.

## Main declarations

- `tensorImageSum`, `quotientTensorSquareEquiv`, `ker_tensorSquare_mkQ`,
  `isRealSubmodule_iff_mem_tensorImageSum`, `tensorMap_subtype_id_injective`,
  `tensorMap_id_subtype_injective`: tensor-square kernel and flatness embeddings
  (`\label{lem:tensorM}`).
- `IsCoordinateReal`, `isCoordinateReal_def`, `isCoordinateReal_iff`,
  `IsCoordinateReal.isColonSemiprime`, `IsCoordinateReal.isReal_colon_singleton`,
  `isRealSubmodule_fin_pi_tfae`, `isRealSubmodule_fin_pi_iff_isCoordinateReal`,
  `isCoordinateReal_iff_exists_sInf_isRealPrime`: coordinate condition `(C)` on $R^n$, Theorem C,
  and real prime decomposition.
- `isRealSubmodule_comap_iff_of_surjective`, `IsCoordinateRealFinsupp`,
  `isCoordinateRealFinsupp_def`, `isCoordinateRealFinsupp_iff`, `isRealSubmodule_finsupp_tfae`,
  `isRealSubmodule_finsupp_iff_isCoordinateRealFinsupp`,
  `isRealSubmodule_iff_isCoordinateRealFinsupp_comap`,
  `isRealSubmodule_iff_isCoordinateRealFinsupp_comap_linearCombination`: arbitrary presentation
  corollaries on $R^{(I)}$.

## Source correspondence

- Section 5 (`\label{sec:comparison}`, lines 323–357):
  - `\label{lem:tensorM}` (lines 329–335): `tensorImageSum`, `quotientTensorSquareEquiv`,
    `ker_tensorSquare_mkQ`, `isRealSubmodule_iff_mem_tensorImageSum`,
    `tensorMap_subtype_id_injective`, `tensorMap_id_subtype_injective`.
  - `\label{thmC}` (lines 337–354): `IsCoordinateReal`, `isRealSubmodule_fin_pi_tfae`,
    `isRealSubmodule_fin_pi_iff_isCoordinateReal`.
  - Combined `thmB + thmC` and presentation corollary (line 356):
    `isCoordinateReal_iff_exists_sInf_isRealPrime`, `isCoordinateRealFinsupp`,
    `isRealSubmodule_finsupp_iff_isCoordinateRealFinsupp`,
    `isRealSubmodule_iff_isCoordinateRealFinsupp_comap`.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule
open scoped TensorProduct

/-! ### 1. Tensor-square kernel and flatness embeddings (`lem:tensorM`) -/

section TensorSquareKernel

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The image of $N \otimes_R M + M \otimes_R N \to M \otimes_R M$ inside $M \otimes_R M$. -/
def tensorImageSum (N : Submodule R M) : Submodule R (M ⊗[R] M) :=
  LinearMap.range (TensorProduct.map N.subtype (LinearMap.id : M →ₗ[R] M)) ⊔
    LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) N.subtype)

/-- Definitional unfolding of `tensorImageSum`. -/
theorem tensorImageSum_def (N : Submodule R M) :
    tensorImageSum N =
      LinearMap.range (TensorProduct.map N.subtype (LinearMap.id : M →ₗ[R] M)) ⊔
        LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) N.subtype) := by
  rfl

/-- Every pure tensor $n \otimes m$ with $n \in N$ lies in `tensorImageSum N`. -/
theorem tmul_mem_tensorImageSum_left {N : Submodule R M} {n : M} (hn : n ∈ N) (m : M) :
    (n ⊗ₜ[R] m : M ⊗[R] M) ∈ tensorImageSum N :=
  tensorImageSum_def N ▸ mem_sup_left ⟨⟨n, hn⟩ ⊗ₜ[R] m, rfl⟩

/-- Every pure tensor $m \otimes n$ with $n \in N$ lies in `tensorImageSum N`. -/
theorem tmul_mem_tensorImageSum_right {N : Submodule R M} (m : M) {n : M} (hn : n ∈ N) :
    (m ⊗ₜ[R] n : M ⊗[R] M) ∈ tensorImageSum N :=
  tensorImageSum_def N ▸ mem_sup_right ⟨m ⊗ₜ[R] ⟨n, hn⟩, rfl⟩

/-- `tensorImageSum N` is generated as an $R$-submodule by pure tensors $n \otimes m$ and
$m \otimes n$ with $n \in N$ and $m \in M$. -/
theorem tensorImageSum_eq_span_tmul (N : Submodule R M) :
    tensorImageSum N =
      Submodule.span R
        ({t | ∃ (n : N) (m : M), (n : M) ⊗ₜ[R] m = t} ∪
          {t | ∃ (m : M) (n : N), m ⊗ₜ[R] (n : M) = t}) := by
  rw [tensorImageSum_def, TensorProduct.range_map_eq_span_tmul,
    TensorProduct.range_map_eq_span_tmul, Submodule.span_union]
  rfl

/-- Canonical $R$-linear isomorphism $(M / N) \otimes_R (M / N) \simeq_R (M \otimes_R M) / L$,
where $L = \mathrm{im}(N \otimes_R M + M \otimes_R N \to M \otimes_R M)$. -/
noncomputable def quotientTensorSquareEquiv (N : Submodule R M) :
    ((M ⧸ N) ⊗[R] (M ⧸ N)) ≃ₗ[R] ((M ⊗[R] M) ⧸ tensorImageSum N) :=
  TensorProduct.quotientTensorQuotientEquiv N N

/-- Evaluation of `quotientTensorSquareEquiv` on pure tensors. -/
@[simp]
theorem quotientTensorSquareEquiv_tmul (N : Submodule R M) (x y : M) :
    quotientTensorSquareEquiv N (Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (x ⊗ₜ[R] y) := by
  rfl

/-- Evaluation of `(quotientTensorSquareEquiv N).symm` on quotient classes of pure tensors. -/
@[simp]
theorem quotientTensorSquareEquiv_symm_mk_tmul (N : Submodule R M) (x y : M) :
    (quotientTensorSquareEquiv N).symm (Submodule.Quotient.mk (x ⊗ₜ[R] y)) =
      Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y := by
  rfl

/-- Compatibility between `quotientTensorSquareEquiv N` and `TensorProduct.map N.mkQ N.mkQ`. -/
theorem quotientTensorSquareEquiv_comp_map_mkQ (N : Submodule R M) :
    (quotientTensorSquareEquiv N).toLinearMap ∘ₗ TensorProduct.map N.mkQ N.mkQ =
      (tensorImageSum N).mkQ :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- The kernel of $\pi \otimes \pi : M \otimes_R M \to (M / N) \otimes_R (M / N)$ equals
`tensorImageSum N`. -/
theorem ker_tensorSquare_mkQ (N : Submodule R M) :
    LinearMap.ker (TensorProduct.map N.mkQ N.mkQ) = tensorImageSum N := by
  ext z
  rw [LinearMap.mem_ker, ← (quotientTensorSquareEquiv N).map_eq_zero_iff]
  change ((quotientTensorSquareEquiv N).toLinearMap ∘ₗ TensorProduct.map N.mkQ N.mkQ) z = 0 ↔ _
  rw [quotientTensorSquareEquiv_comp_map_mkQ, mkQ_apply, Quotient.mk_eq_zero]

/-- Membership in `tensorImageSum N` is equivalent to vanishing under $\pi \otimes \pi$. -/
theorem mem_tensorImageSum_iff_map_mkQ_eq_zero {N : Submodule R M} {z : M ⊗[R] M} :
    z ∈ tensorImageSum N ↔ TensorProduct.map N.mkQ N.mkQ z = 0 := by
  rw [← ker_tensorSquare_mkQ, LinearMap.mem_ker]

/-- **Tensor-image characterization of real submodules (`lem:tensorM`)**: a submodule $N \le M$
is real if and only if whenever $\sum_i m_i \otimes m_i \in \mathrm{im}(N \otimes_R M +
M \otimes_R N \to M \otimes_R M)$, we have $m_i \in N$ for all $i$. -/
theorem isRealSubmodule_iff_mem_tensorImageSum {N : Submodule R M} :
    IsRealSubmodule N ↔
      ∀ ⦃k : ℕ⦄ (m : Fin k → M),
        (∑ i : Fin k, (m i ⊗ₜ[R] m i : M ⊗[R] M)) ∈ tensorImageSum N → ∀ i, m i ∈ N := by
  rw [isRealSubmodule_iff, isRealModule_iff]
  refine ⟨fun h k m hm i ↦ ?_, fun h k q hq i ↦ ?_⟩
  · have hq : (∑ j : Fin k, (N.mkQ (m j) ⊗ₜ[R] N.mkQ (m j) : (M ⧸ N) ⊗[R] (M ⧸ N))) = 0 := by
      have h0 := mem_tensorImageSum_iff_map_mkQ_eq_zero.mp hm
      simpa only [map_sum, TensorProduct.map_tmul] using h0
    exact (Quotient.mk_eq_zero N).mp (h (fun j ↦ N.mkQ (m j)) hq i)
  · choose m hm using fun j : Fin k ↦ mkQ_surjective N (q j)
    have hmem : (∑ j : Fin k, (m j ⊗ₜ[R] m j : M ⊗[R] M)) ∈ tensorImageSum N := by
      rw [mem_tensorImageSum_iff_map_mkQ_eq_zero]
      simpa only [map_sum, TensorProduct.map_tmul, hm] using hq
    exact hm i ▸ (Quotient.mk_eq_zero N).mpr (h m hmem i)

/-- When $M$ is flat over $R$, the canonical map $N \otimes_R M \to M \otimes_R M$ is
injective. -/
theorem tensorMap_subtype_id_injective [Module.Flat R M] (N : Submodule R M) :
    Function.Injective (TensorProduct.map N.subtype (LinearMap.id : M →ₗ[R] M)) :=
  Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.subtype_injective

/-- When $M$ is flat over $R$, the canonical map $M \otimes_R N \to M \otimes_R M$ is
injective. -/
theorem tensorMap_id_subtype_injective [Module.Flat R M] (N : Submodule R M) :
    Function.Injective (TensorProduct.map (LinearMap.id : M →ₗ[R] M) N.subtype) :=
  Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.subtype_injective

end TensorSquareKernel

/-! ### 2. Coordinate condition (C) on `R^n` and Theorem C (`thmC`) -/

section CoordinateFinDef

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A submodule $N \le R^n$ satisfies the *coordinate condition* `(C)` if for all
$f_1, \dots, f_k \in R^n$, having $\sum_i f_{i,j} f_i \in N$ for every $j \in \mathrm{Fin}\,n$
implies $f_i \in N$ for all $i$. -/
def IsCoordinateReal (N : Submodule R (Fin n → R)) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R), (∀ j : Fin n, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N

/-- Definitional unfolding of `IsCoordinateReal`. -/
theorem isCoordinateReal_def (N : Submodule R (Fin n → R)) :
    IsCoordinateReal N =
      ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R),
        (∀ j : Fin n, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N := by
  rfl

end CoordinateFinDef

section CoordinateFinTheory

variable {R : Type*} [CommRing R]

private lemma exists_fin_sum_sq_add {a s : R} (hs : IsSumSq s) :
    ∃ (k : ℕ) (c : Fin (k + 1) → R), c 0 = a ∧ a ^ 2 + s = ∑ i, c i ^ 2 := by
  have hbase : ∀ {t : R}, IsSumSq t → ∃ (k : ℕ) (b : Fin k → R), t = ∑ i, b i ^ 2 := by
    intro t ht
    induction ht with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add x _ ih =>
      obtain ⟨k, b, rfl⟩ := ih
      refine ⟨k + 1, Fin.cons x b, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, sq]; simp only [Fin.cons_succ]
  obtain ⟨k, b, rfl⟩ := hbase hs
  refine ⟨k, Fin.cons a b, rfl, ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

/-- Characterization of `IsCoordinateReal`. -/
@[grind =]
theorem isCoordinateReal_iff {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsCoordinateReal N ↔
      ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R),
        (∀ j : Fin n, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N :=
  Iff.rfl

/-- Applying `IsCoordinateReal` to a finite tuple of vectors in $R^n$. -/
theorem IsCoordinateReal.mem_of_sum_smul_mem {n : ℕ} {N : Submodule R (Fin n → R)}
    (hN : IsCoordinateReal N) {k : ℕ} (f : Fin k → Fin n → R)
    (hf : ∀ j : Fin n, (∑ i : Fin k, f i j • f i) ∈ N) (i : Fin k) : f i ∈ N :=
  hN f hf i

/-- Any coordinate-real submodule $N \le R^n$ is colon-semiprime. -/
theorem IsCoordinateReal.isColonSemiprime {n : ℕ} {N : Submodule R (Fin n → R)}
    (hN : IsCoordinateReal N) : IsColonSemiprime N :=
  isColonSemiprime_pi_iff.mpr fun f hf ↦
    hN (fun _ : Fin 1 ↦ f) (fun j ↦ by simpa only [Fin.sum_univ_one] using hf j) 0

/-- For any coordinate-real submodule $N \le R^n$ and $f \in R^n$, the colon ideal $(N :_R \{f\})$
is real. -/
theorem IsCoordinateReal.isReal_colon_singleton {n : ℕ} {N : Submodule R (Fin n → R)}
    (hN : IsCoordinateReal N) (f : Fin n → R) : (N.colon {f}).IsReal := by
  intro a s hs has
  obtain ⟨k, c, hc0, hsum⟩ := exists_fin_sum_sq_add hs
  have hsum_mem : (∑ i : Fin (k + 1), c i ^ 2) • f ∈ N :=
    mem_colon_singleton.mp (hsum ▸ has)
  have hcoord : ∀ j : Fin n,
      (∑ i : Fin (k + 1), (c i • f) j • (c i • f)) ∈ N := fun j ↦ by
    have heq : (∑ i : Fin (k + 1), (c i • f) j • (c i • f)) =
        f j • ((∑ i : Fin (k + 1), c i ^ 2) • f) := by
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, smul_smul, smul_smul]
      congr 1; ring
    exact heq ▸ N.smul_mem (f j) hsum_mem
  have h0 : c 0 • f ∈ N := hN (fun i ↦ c i • f) hcoord 0
  exact mem_colon_singleton.mpr (hc0 ▸ h0)

/-- **Theorem C (`thmC`)**: for a submodule $N \le R^n$, the following are equivalent:
1. $N$ is real (`IsRealSubmodule N`);
2. $\sum_i f_i \otimes f_i \in
   \mathrm{im}(N \otimes_R R^n + R^n \otimes_R N \to R^n \otimes_R R^n)$ implies
   $f_i \in N$ for all $i$;
3. $N$ satisfies the coordinate condition `(C)` (`IsCoordinateReal N`). -/
theorem isRealSubmodule_fin_pi_tfae {n : ℕ} (N : Submodule R (Fin n → R)) :
    List.TFAE
      [IsRealSubmodule N,
       ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R),
         (∑ i : Fin k, (f i ⊗ₜ[R] f i : (Fin n → R) ⊗[R] (Fin n → R))) ∈ tensorImageSum N →
           ∀ i, f i ∈ N,
       IsCoordinateReal N] := by
  tfae_have 1 ↔ 2 := isRealSubmodule_iff_mem_tensorImageSum
  tfae_have 1 → 3 := fun hN k f hf i ↦ by
    let e : Fin n → Fin n → R := fun j ↦ Pi.single j (1 : R)
    have hbasis : ∀ x : Fin n → R, x = ∑ j : Fin n, x j • e j := fun x ↦ by
      ext l; simp [e, Pi.single_apply]
    have hmkQ : ∀ u : Fin k, N.mkQ (f u) = ∑ j : Fin n, f u j • N.mkQ (e j) := fun u ↦ by
      conv_lhs => rw [hbasis (f u)]
      simp only [map_sum, map_smul]
    have htensor0 : (∑ u : Fin k,
        (N.mkQ (f u) ⊗ₜ[R] N.mkQ (f u) : ((Fin n → R) ⧸ N) ⊗[R] ((Fin n → R) ⧸ N))) = 0 := by
      calc (∑ u : Fin k, (N.mkQ (f u) ⊗ₜ[R] N.mkQ (f u) :
            ((Fin n → R) ⧸ N) ⊗[R] ((Fin n → R) ⧸ N)))
        _ = ∑ u : Fin k, ((∑ j : Fin n, f u j • N.mkQ (e j)) ⊗ₜ[R] N.mkQ (f u)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← hmkQ u]
        _ = ∑ u : Fin k, ∑ j : Fin n, (N.mkQ (e j) ⊗ₜ[R] (f u j • N.mkQ (f u))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
        _ = ∑ j : Fin n, (N.mkQ (e j) ⊗ₜ[R] ∑ u : Fin k, f u j • N.mkQ (f u)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
        _ = ∑ j : Fin n, (N.mkQ (e j) ⊗ₜ[R] N.mkQ (∑ u : Fin k, f u j • f u)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, map_smul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [mkQ_apply, (Quotient.mk_eq_zero N).mpr (hf j), TensorProduct.tmul_zero]
    exact (Quotient.mk_eq_zero N).mp
      ((isRealModule_iff.mp (isRealSubmodule_iff.mp hN)) (fun u ↦ N.mkQ (f u)) htensor0 i)
  tfae_have 3 → 1 := fun hN ↦
    isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton
      hN.isColonSemiprime hN.isReal_colon_singleton
  tfae_finish

/-- A submodule $N \le R^n$ is real if and only if it satisfies the tensor-image condition. -/
theorem isRealSubmodule_fin_pi_iff_mem_tensorImageSum {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsRealSubmodule N ↔
      ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R),
        (∑ i : Fin k, (f i ⊗ₜ[R] f i : (Fin n → R) ⊗[R] (Fin n → R))) ∈ tensorImageSum N →
          ∀ i, f i ∈ N :=
  (isRealSubmodule_fin_pi_tfae N).out 1 2

/-- A submodule $N \le R^n$ is real if and only if it satisfies the coordinate condition `(C)`. -/
theorem isRealSubmodule_fin_pi_iff_isCoordinateReal {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsRealSubmodule N ↔ IsCoordinateReal N :=
  (isRealSubmodule_fin_pi_tfae N).out 1 3

/-- For $N \le R^n$, the coordinate condition `(C)` is equivalent to the tensor-image
condition. -/
theorem isCoordinateReal_iff_mem_tensorImageSum {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsCoordinateReal N ↔
      ∀ ⦃k : ℕ⦄ (f : Fin k → Fin n → R),
        (∑ i : Fin k, (f i ⊗ₜ[R] f i : (Fin n → R) ⊗[R] (Fin n → R))) ∈ tensorImageSum N →
          ∀ i, f i ∈ N :=
  (isRealSubmodule_fin_pi_tfae N).out 3 2

/-- Combined Theorems B and C: a submodule $N \le R^n$ satisfies the coordinate condition `(C)` if
and only if $N$ is an intersection of real prime submodules of $R^n$. -/
theorem isCoordinateReal_iff_exists_sInf_isRealPrime {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsCoordinateReal N ↔
      ∃ S : Set (Submodule R (Fin n → R)), (∀ P ∈ S, IsRealPrimeSubmodule P) ∧ sInf S = N :=
  isRealSubmodule_fin_pi_iff_isCoordinateReal.symm.trans
    isRealSubmodule_iff_exists_sInf_isRealPrime

/-- Combined Theorems B and C: a submodule $N \le R^n$ satisfies `(C)` if and only if it equals
the intersection of $K(N, \mathfrak{p})$ over all real prime ideals $\mathfrak{p}$ of $R$. -/
theorem isCoordinateReal_iff_eq_iInf_real_primeComponent {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsCoordinateReal N ↔
      N = ⨅ p : {p : PrimeSpectrum R // p.asIdeal.IsReal}, primeComponent N p.1.asIdeal :=
  isRealSubmodule_fin_pi_iff_isCoordinateReal.symm.trans
    isRealSubmodule_iff_eq_iInf_real_primeComponent

end CoordinateFinTheory

/-! ### 3. Arbitrary modules via free presentations `R^{(I)} \twoheadrightarrow M` -/

section CoordinateFinsuppDef

variable {R ι : Type*} [CommRing R]

/-- A submodule $N \le R^{(\iota)}$ satisfies the *coordinate condition* if for all
$f_1, \dots, f_k \in R^{(\iota)}$, having $\sum_i f_i(j) f_i \in N$ for every $j \in \iota$
implies $f_i \in N$ for all $i$. -/
def IsCoordinateRealFinsupp (N : Submodule R (ι →₀ R)) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : Fin k → ι →₀ R), (∀ j : ι, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N

/-- Definitional unfolding of `IsCoordinateRealFinsupp`. -/
theorem isCoordinateRealFinsupp_def (N : Submodule R (ι →₀ R)) :
    IsCoordinateRealFinsupp N =
      ∀ ⦃k : ℕ⦄ (f : Fin k → ι →₀ R),
        (∀ j : ι, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N := by
  rfl

end CoordinateFinsuppDef

section ArbitraryPresentations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def quotComapEquivOfSurjective {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : M' →ₗ[R] M} (hf : Function.Surjective f) (N : Submodule R M) :
    (M' ⧸ N.comap f) ≃ₗ[R] (M ⧸ N) :=
  LinearEquiv.ofBijective
    ((N.comap f).liftQ (N.mkQ.comp f) (by rw [LinearMap.ker_comp, ker_mkQ]))
    ⟨LinearMap.ker_eq_bot.mp
        (Submodule.ker_liftQ_eq_bot _ _ _ (by rw [LinearMap.ker_comp, ker_mkQ])),
      fun q ↦ by
        obtain ⟨m, rfl⟩ := mkQ_surjective N q
        obtain ⟨x, rfl⟩ := hf m
        exact ⟨(N.comap f).mkQ x, rfl⟩⟩

/-- Pulling back a submodule along a surjective $R$-linear map preserves realness. -/
theorem isRealSubmodule_comap_iff_of_surjective {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : M' →ₗ[R] M} (hf : Function.Surjective f) {N : Submodule R M} :
    IsRealSubmodule (N.comap f) ↔ IsRealSubmodule N :=
  isRealSubmodule_iff.trans
    ((isRealModule_congr (quotComapEquivOfSurjective hf N)).trans isRealSubmodule_iff.symm)

/-- Characterization of `IsCoordinateRealFinsupp`. -/
@[grind =]
theorem isCoordinateRealFinsupp_iff {ι : Type*} {N : Submodule R (ι →₀ R)} :
    IsCoordinateRealFinsupp N ↔
      ∀ ⦃k : ℕ⦄ (f : Fin k → ι →₀ R), (∀ j : ι, (∑ i : Fin k, f i j • f i) ∈ N) → ∀ i, f i ∈ N :=
  Iff.rfl

/-- Applying `IsCoordinateRealFinsupp` to a finite tuple of elements in $R^{(\iota)}$. -/
theorem IsCoordinateRealFinsupp.mem_of_sum_smul_mem {ι : Type*} {N : Submodule R (ι →₀ R)}
    (hN : IsCoordinateRealFinsupp N) {k : ℕ} (f : Fin k → ι →₀ R)
    (hf : ∀ j : ι, (∑ i : Fin k, f i j • f i) ∈ N) (i : Fin k) : f i ∈ N :=
  hN f hf i

/-- Any coordinate-real submodule $N \le R^{(\iota)}$ is colon-semiprime. -/
theorem IsCoordinateRealFinsupp.isColonSemiprime {ι : Type*} {N : Submodule R (ι →₀ R)}
    (hN : IsCoordinateRealFinsupp N) : IsColonSemiprime N :=
  isColonSemiprime_finsupp_iff.mpr fun f hf ↦
    hN (fun _ : Fin 1 ↦ f) (fun j ↦ by simpa only [Fin.sum_univ_one] using hf j) 0

/-- For any coordinate-real submodule $N \le R^{(\iota)}$ and $f \in R^{(\iota)}$, the colon ideal
$(N :_R \{f\})$ is real. -/
theorem IsCoordinateRealFinsupp.isReal_colon_singleton {ι : Type*} {N : Submodule R (ι →₀ R)}
    (hN : IsCoordinateRealFinsupp N) (f : ι →₀ R) : (N.colon {f}).IsReal := by
  intro a s hs has
  obtain ⟨k, c, hc0, hsum⟩ := exists_fin_sum_sq_add hs
  have hsum_mem : (∑ i : Fin (k + 1), c i ^ 2) • f ∈ N :=
    mem_colon_singleton.mp (hsum ▸ has)
  have hcoord : ∀ j : ι,
      (∑ i : Fin (k + 1), (c i • f) j • (c i • f)) ∈ N := fun j ↦ by
    have heq : (∑ i : Fin (k + 1), (c i • f) j • (c i • f)) =
        f j • ((∑ i : Fin (k + 1), c i ^ 2) • f) := by
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul, smul_smul, smul_smul]
      congr 1; ring
    exact heq ▸ N.smul_mem (f j) hsum_mem
  have h0 : c 0 • f ∈ N := hN (fun i ↦ c i • f) hcoord 0
  exact mem_colon_singleton.mpr (hc0 ▸ h0)

/-- Equivalence of realness, tensor-image condition, and coordinate condition on arbitrary free
modules `ι →₀ R`. -/
theorem isRealSubmodule_finsupp_tfae {ι : Type*} (N : Submodule R (ι →₀ R)) :
    List.TFAE
      [IsRealSubmodule N,
       ∀ ⦃k : ℕ⦄ (f : Fin k → ι →₀ R),
         (∑ i : Fin k, (f i ⊗ₜ[R] f i : (ι →₀ R) ⊗[R] (ι →₀ R))) ∈ tensorImageSum N →
           ∀ i, f i ∈ N,
       IsCoordinateRealFinsupp N] := by
  tfae_have 1 ↔ 2 := isRealSubmodule_iff_mem_tensorImageSum
  tfae_have 1 → 3 := fun hN k f hf i ↦ by
    classical
    let s : Finset ι := Finset.univ.biUnion fun u ↦ (f u).support
    let e : ι → ι →₀ R := fun j ↦ Finsupp.single j (1 : R)
    have hbasis : ∀ u : Fin k, f u = ∑ j ∈ s, f u j • e j := fun u ↦ by
      ext l
      simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, e,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact Finsupp.notMem_support_iff.mp fun hmem ↦
          hl (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hmem⟩)
    have hmkQ : ∀ u : Fin k, N.mkQ (f u) = ∑ j ∈ s, f u j • N.mkQ (e j) := fun u ↦ by
      conv_lhs => rw [hbasis u]
      simp only [map_sum, map_smul]
    have htensor0 : (∑ u : Fin k,
        (N.mkQ (f u) ⊗ₜ[R] N.mkQ (f u) : ((ι →₀ R) ⧸ N) ⊗[R] ((ι →₀ R) ⧸ N))) = 0 := by
      calc (∑ u : Fin k, (N.mkQ (f u) ⊗ₜ[R] N.mkQ (f u) :
            ((ι →₀ R) ⧸ N) ⊗[R] ((ι →₀ R) ⧸ N)))
        _ = ∑ u : Fin k, ((∑ j ∈ s, f u j • N.mkQ (e j)) ⊗ₜ[R] N.mkQ (f u)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← hmkQ u]
        _ = ∑ u : Fin k, ∑ j ∈ s, (N.mkQ (e j) ⊗ₜ[R] (f u j • N.mkQ (f u))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
        _ = ∑ j ∈ s, (N.mkQ (e j) ⊗ₜ[R] ∑ u : Fin k, f u j • N.mkQ (f u)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
        _ = ∑ j ∈ s, (N.mkQ (e j) ⊗ₜ[R] N.mkQ (∑ u : Fin k, f u j • f u)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, map_smul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [mkQ_apply, (Quotient.mk_eq_zero N).mpr (hf j), TensorProduct.tmul_zero]
    exact (Quotient.mk_eq_zero N).mp
      ((isRealModule_iff.mp (isRealSubmodule_iff.mp hN)) (fun u ↦ N.mkQ (f u)) htensor0 i)
  tfae_have 3 → 1 := fun hN ↦
    isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton
      hN.isColonSemiprime hN.isReal_colon_singleton
  tfae_finish

/-- A submodule $N \le R^{(\iota)}$ is real if and only if it satisfies the coordinate condition
`IsCoordinateRealFinsupp N`. -/
theorem isRealSubmodule_finsupp_iff_isCoordinateRealFinsupp {ι : Type*}
    {N : Submodule R (ι →₀ R)} :
    IsRealSubmodule N ↔ IsCoordinateRealFinsupp N :=
  (isRealSubmodule_finsupp_tfae N).out 1 3

/-- **Arbitrary presentation corollary (Section 5, L356)**: given any free presentation
$\pi : R^{(\iota)} \twoheadrightarrow M$ and any submodule $N \le M$, $N$ is real if and only if
its preimage $\pi^{-1}(N) \le R^{(\iota)}$ satisfies the coordinate condition. -/
theorem isRealSubmodule_iff_isCoordinateRealFinsupp_comap {ι : Type*}
    {π : (ι →₀ R) →ₗ[R] M} (hπ : Function.Surjective π) {N : Submodule R M} :
    IsRealSubmodule N ↔ IsCoordinateRealFinsupp (N.comap π) :=
  (isRealSubmodule_comap_iff_of_surjective hπ).symm.trans
    isRealSubmodule_finsupp_iff_isCoordinateRealFinsupp

/-- Specialization to the canonical presentation $R^{(M)} \twoheadrightarrow M$: a submodule
$N \le M$ is real iff its preimage under `Finsupp.linearCombination R id` is coordinate-real. -/
theorem isRealSubmodule_iff_isCoordinateRealFinsupp_comap_linearCombination
    {N : Submodule R M} :
    IsRealSubmodule N ↔
      IsCoordinateRealFinsupp (N.comap (Finsupp.linearCombination R (id : M → M))) :=
  isRealSubmodule_iff_isCoordinateRealFinsupp_comap
    (Finsupp.linearCombination_id_surjective R M)

/-- A submodule $N \le R^{(\iota)}$ satisfies `IsCoordinateRealFinsupp` if and only if $N$ is
an intersection of real prime submodules of $R^{(\iota)}$. -/
theorem isCoordinateRealFinsupp_iff_exists_sInf_isRealPrime {ι : Type*}
    {N : Submodule R (ι →₀ R)} :
    IsCoordinateRealFinsupp N ↔
      ∃ S : Set (Submodule R (ι →₀ R)), (∀ P ∈ S, IsRealPrimeSubmodule P) ∧ sInf S = N :=
  isRealSubmodule_finsupp_iff_isCoordinateRealFinsupp.symm.trans
    isRealSubmodule_iff_exists_sInf_isRealPrime

end ArbitraryPresentations

end Papers.arxiv_2610_15869
