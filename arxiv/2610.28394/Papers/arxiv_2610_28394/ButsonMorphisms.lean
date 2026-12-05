module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2610_28394.Defs

import PaperLib.RingTheory.RootsOfUnity.VanishingSum

/-!
# Structural Relations and Equivalence Between Complete Morphisms and Amiable Pairs

This module proves the structural relations for complete morphisms of Butson Hadamard matrices,
establishes the explicit bijection between complete morphisms
$\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ and $(k, t)$-amiable pairs of $m \times m$ matrices,
analyzes the missing $m^{-1}$ normalization factor in Remark 2.3 of the source preprint, and
instantiates Cohn's $(4, 2, 2)$ morphism witness, following Ronan Egan and Pádraig Ó Catháin,
*On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`).

## Main declarations

- Structural relations:
  `CompleteMorphism.isButsonHadamard_apply`, `CompleteMorphism.mul_conjTranspose_apply`,
  `CompleteMorphism.conjTranspose_mul_apply`, `CompleteMorphism.sum_zpow_prime_dvd_eq_zero`,
  `CompleteMorphism.sum_pow_prime_dvd_eq_zero`,
  `CompleteMorphism.sum_zetaRoot_zpow_prime_dvd_eq_zero`,
  `CompleteMorphism.sum_zetaRoot_pow_prime_dvd_eq_zero`,
  `CompleteMorphism.mul_conjTranspose_zpow_add_eq`,
  `CompleteMorphism.mul_conjTranspose_pow_add_eq`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_zpow_add_eq`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_pow_add_eq`
- Structure theorem and Cohn witness:
  `completeMorphismEquivAmiablePair`, `completeMorphismEquivAmiablePair_apply_U`,
  `completeMorphismEquivAmiablePair_apply_Z`,
  `completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow`,
  `cohnAmiablePair`, `cohnCompleteMorphism`
- Normalization erratum lemmas:
  `CompleteMorphism.mul_conjTranspose_zetaRoot_one_eq_smul_U`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`,
  `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_ne_U`,
  `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Section 1 (`Cohn1965`): `cohnAmiablePair`, `cohnCompleteMorphism`.
  - Lemma 2.1 (`\label{lem:relations}`): `CompleteMorphism.isButsonHadamard_apply`,
    `CompleteMorphism.sum_zpow_prime_dvd_eq_zero`, `CompleteMorphism.sum_pow_prime_dvd_eq_zero`,
    `CompleteMorphism.sum_zetaRoot_zpow_prime_dvd_eq_zero`,
    `CompleteMorphism.sum_zetaRoot_pow_prime_dvd_eq_zero`,
    `CompleteMorphism.mul_conjTranspose_zpow_add_eq`,
    `CompleteMorphism.mul_conjTranspose_pow_add_eq`,
    `CompleteMorphism.mul_conjTranspose_zetaRoot_zpow_add_eq`,
    `CompleteMorphism.mul_conjTranspose_zetaRoot_pow_add_eq`.
  - Theorem 2.2 (`\label{thm:structure}`): `completeMorphismEquivAmiablePair`,
    `completeMorphismEquivAmiablePair_apply_U`, `completeMorphismEquivAmiablePair_apply_Z`,
    `completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow`.
  - Remark 2.3 (line 107): `CompleteMorphism.mul_conjTranspose_zetaRoot_one_eq_smul_U`,
    `CompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U`,
    `CompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`,
    `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_ne_U`,
    `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`.

## Normalization note

- In `arXiv:2610.28394v1`, Remark 2.3 (line 107) writes $U = \phi(\zeta_k) Z^\ast$, omitting the
  scalar factor $m^{-1}$ from the proof of Theorem 2.2 ($\rho(\zeta^j) = \frac{1}{m} Z_j Z^\ast$,
  line 101). Since $Z Z^\ast = m I_m$, the inverse formula is
  $U = m^{-1} \phi(\zeta_k) \phi(1)^\ast$ (`completeMorphismEquivAmiablePair_apply_U`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_one_eq_smul_U`); for every $m > 1$, the unscaled
  product $\phi(\zeta_k) \phi(1)^\ast$ neither equals $U$ nor belongs to $\mathrm{U}_m(\mathbb{C})$
  (`CompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U`,
  `CompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`, instantiated at
  $(k, m, t) = (4, 2, 2)$ by `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_ne_U` and
  `cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`).
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Polynomial

private lemma smul_one_apply {α : Type*} [DecidableEq α] (c : ℂ) (i j : α) :
    (c • (1 : Matrix α α ℂ)) i j = if i = j then c else 0 := by
  by_cases h : i = j <;> simp [h]

section MorphismRelations

variable {k m t : ℕ} (φ : CompleteMorphism k m t)

/-- For $k > 0$, every block $\phi(u)$ ($u \in \mu_k$) belongs to $\mathrm{BH}(m, t)$. -/
theorem CompleteMorphism.isButsonHadamard_apply (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    IsButsonHadamard t (φ u) := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (((u : ℂˣ) : ℂ))
  have hH : IsButsonHadamard k H := by
    rw [isButsonHadamard_iff_mul_conjTranspose hk]
    refine ⟨fun _ _ ↦ (mem_rootsOfUnity' k (u : ℂˣ)).mp u.2, ?_⟩
    ext i j; fin_cases i; fin_cases j
    simpa [H, Matrix.mul_apply] using mul_star_coe_rootOfUnity hk u
  have hprod := φ.isButsonHadamard_butsonBlockProd H hH
  have hroot : hH.entryRoot 0 0 = u := rootsOfUnity.coe_injective (by simp [H])
  have heq : φ u = reindex (Equiv.uniqueProd (Fin m) (Fin 1))
      (Equiv.uniqueProd (Fin m) (Fin 1)) (butsonBlockProd φ H hH) := by
    ext r s; simp [hroot]
  rw [heq]
  exact hprod.reindex _ _

/-- Row orthogonality $\phi(u) \phi(u)^\ast = m I_m$ for $k > 0$. -/
theorem CompleteMorphism.mul_conjTranspose_apply (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    φ u * (φ u)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  simpa using (φ.isButsonHadamard_apply hk u).isHadamard.mul_conjTranspose

/-- Column orthogonality $\phi(u)^\ast \phi(u) = m I_m$ for $k > 0$. -/
theorem CompleteMorphism.conjTranspose_mul_apply (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    (φ u)ᴴ * φ u = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  simpa using (φ.isButsonHadamard_apply hk u).isHadamard.conjTranspose_mul

private lemma blockRow_orthogonality {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsButsonHadamard k H) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    ∑ l : Fin n, φ (hH.entryRoot i₁ l) * (φ (hH.entryRoot i₂ l))ᴴ = 0 := by
  have hM := (φ.isButsonHadamard_butsonBlockProd H hH).isHadamard.mul_conjTranspose
  ext r₁ r₂
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    butsonBlockProd_apply, Matrix.sum_apply, hne] using congr($hM (i₁, r₁) (i₂, r₂))

/-- Vanishing coset sum: for $k > 0$, prime $p \mid k$, primitive $k$-th root $\zeta \in \mu_k$,
and $j \in \mathbb{Z}$, $\sum_{a = 0}^{p - 1} \phi(\zeta^{j + (k / p) a}) = 0$. -/
theorem CompleteMorphism.sum_zpow_prime_dvd_eq_zero {p : ℕ} (hk : 0 < k)
    {ζ : rootsOfUnity k ℂ} (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (hp : p.Prime)
    (hdvd : p ∣ k) (j : ℤ) :
    ∑ a : Fin p, φ (ζ ^ (j + ((k / p : ℕ) * a.val : ℤ))) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext r; exact Fin.elim0 r
  set e := k / p
  have hη : IsPrimitiveRoot ((((ζ ^ e : rootsOfUnity k ℂ) : ℂˣ) : ℂ)) p := by
    simpa using hζ.pow hk (Nat.div_mul_cancel hdvd).symm
  let Fp := primitiveFourierMatrix p ((((ζ ^ e : rootsOfUnity k ℂ) : ℂˣ) : ℂ))
  let H : Matrix (Fin p) (Fin p) ℂ := ((((ζ ^ j : rootsOfUnity k ℂ) : ℂˣ) : ℂ)) • Fp
  have hH : IsButsonHadamard k H :=
    ((isButsonHadamard_primitiveFourierMatrix hp.pos hη).mono_dvd hdvd).smul_rootOfUnity hk (ζ ^ j)
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  have horth := blockRow_orthogonality φ hH (i₁ := i₁) (i₂ := i₀) (by simp [i₀, i₁, Fin.ext_iff])
  have hroot₀ : ∀ a : Fin p, hH.entryRoot i₀ a = ζ ^ j := fun a ↦
    rootsOfUnity.coe_injective (by simp [H, Fp, i₀])
  have hroot₁ : ∀ a : Fin p, hH.entryRoot i₁ a = ζ ^ (j + ((e : ℕ) * a.val : ℤ)) := fun a ↦ by
    have hgrp : ζ ^ (j + ((e : ℕ) * a.val : ℤ)) = ζ ^ j * (ζ ^ e) ^ a.val := by
      rw [zpow_add, ← Nat.cast_mul, zpow_natCast, pow_mul]
    rw [hgrp]
    exact rootsOfUnity.coe_injective (by simp [H, Fp, i₁])
  simp_rw [hroot₀, hroot₁, ← Finset.sum_mul] at horth
  have hcancel : (∑ a : Fin p, φ (ζ ^ (j + ((e : ℕ) * a.val : ℤ)))) *
      ((φ (ζ ^ j))ᴴ * φ (ζ ^ j)) = 0 := by
    rw [← mul_assoc, horth, zero_mul]
  rw [φ.conjTranspose_mul_apply hk (ζ ^ j), mul_smul_comm, mul_one] at hcancel
  exact (smul_eq_zero.mp hcancel).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Natural-number exponent form of `CompleteMorphism.sum_zpow_prime_dvd_eq_zero`. -/
theorem CompleteMorphism.sum_pow_prime_dvd_eq_zero {p : ℕ} (hk : 0 < k)
    {ζ : rootsOfUnity k ℂ} (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (hp : p.Prime)
    (hdvd : p ∣ k) (j : ℕ) :
    ∑ a : Fin p, φ (ζ ^ (j + (k / p) * a.val)) = 0 := by
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (φ.sum_zpow_prime_dvd_eq_zero hk hζ hp hdvd j)
  rw [← zpow_natCast, Nat.cast_add, Nat.cast_mul]

/-- Specialization of `CompleteMorphism.sum_zpow_prime_dvd_eq_zero` to `zetaRoot k hk`. -/
theorem CompleteMorphism.sum_zetaRoot_zpow_prime_dvd_eq_zero {p : ℕ} (hk : 0 < k)
    (hp : p.Prime) (hdvd : p ∣ k) (j : ℤ) :
    ∑ a : Fin p, φ (zetaRoot k hk ^ (j + ((k / p : ℕ) * a.val : ℤ))) = 0 :=
  φ.sum_zpow_prime_dvd_eq_zero hk (isPrimitiveRoot_zetaRoot k hk) hp hdvd j

/-- Specialization of `CompleteMorphism.sum_pow_prime_dvd_eq_zero` to `zetaRoot k hk`. -/
theorem CompleteMorphism.sum_zetaRoot_pow_prime_dvd_eq_zero {p : ℕ} (hk : 0 < k)
    (hp : p.Prime) (hdvd : p ∣ k) (j : ℕ) :
    ∑ a : Fin p, φ (zetaRoot k hk ^ (j + (k / p) * a.val)) = 0 :=
  φ.sum_pow_prime_dvd_eq_zero hk (isPrimitiveRoot_zetaRoot k hk) hp hdvd j

private lemma zpow_eq_of_dvd_sub (ζ : rootsOfUnity k ℂ) {x y : ℤ} (h : (k : ℤ) ∣ x - y) :
    ζ ^ x = ζ ^ y := by
  obtain ⟨q, hq⟩ := h
  have hζk : ζ ^ (k : ℤ) = 1 := by
    rw [zpow_natCast]; exact Subtype.ext ((mem_rootsOfUnity k (ζ : ℂˣ)).mp ζ.2)
  rw [eq_add_of_sub_eq hq, zpow_add, zpow_mul, hζk, one_zpow, one_mul]

/-- Identity $\phi(\zeta^{j + a}) \phi(\zeta^a)^\ast = \phi(\zeta^{j + b}) \phi(\zeta^b)^\ast$ for
$k > 0$, primitive $k$-th root $\zeta \in \mu_k$, and $j, a, b \in \mathbb{Z}$. -/
theorem CompleteMorphism.mul_conjTranspose_zpow_add_eq (hk : 0 < k) {ζ : rootsOfUnity k ℂ}
    (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (j a b : ℤ) :
    φ (ζ ^ (j + a)) * (φ (ζ ^ a))ᴴ = φ (ζ ^ (j + b)) * (φ (ζ ^ b))ᴴ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk_gt1
  · rw [Subsingleton.elim (ζ ^ (j + a)) (ζ ^ (j + b)), Subsingleton.elim (ζ ^ a) (ζ ^ b)]
  by_cases hdvd : (k : ℤ) ∣ j
  · rw [zpow_eq_of_dvd_sub ζ (x := j + a) (y := a) (by simpa using hdvd),
      zpow_eq_of_dvd_sub ζ (x := j + b) (y := b) (by simpa using hdvd),
      φ.mul_conjTranspose_apply hk (ζ ^ a), φ.mul_conjTranspose_apply hk (ζ ^ b)]
  · have hkZ_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    set rZ : ℤ := (-j) % (k : ℤ)
    have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg (-j) hkZ_pos.ne'
    have hrZ_lt : rZ < (k : ℤ) := Int.emod_lt_of_pos (-j) hkZ_pos
    have hrZ_ne : rZ ≠ 0 := fun h0 ↦ hdvd (dvd_neg.mp (Int.dvd_of_emod_eq_zero h0))
    set rNat : ℕ := rZ.toNat
    have hrNat_cast : (rNat : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nonneg
    have hrNat_pos : 0 < rNat := by omega
    let r₀ : Fin k := ⟨0, hk⟩
    let r : Fin k := ⟨rNat, by omega⟩
    let cLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hrr₀ : r ≠ r₀ := Fin.ne_of_val_ne hrNat_pos.ne'
    have hkey : ∀ x : ℤ, φ (ζ ^ (j + x)) * (φ (ζ ^ x))ᴴ =
        - ∑ v ∈ Finset.univ.erase cLast, φ (ζ ^ (rNat * v.val)) * (φ 1)ᴴ := fun x ↦ by
      let Fk := primitiveFourierMatrix k (((ζ : ℂˣ) : ℂ))
      let colScale : Fin k → rootsOfUnity k ℂ := fun v ↦ if v = cLast then ζ ^ x else 1
      let F' := Fk * diagonal (fun v ↦ (((colScale v : ℂˣ) : ℂ)))
      have hF' : IsButsonHadamard k F' :=
        (isButsonHadamard_primitiveFourierMatrix hk hζ).mul_diagonal_rootsOfUnity hk colScale
      have horth := blockRow_orthogonality φ hF' hrr₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cLast)] at horth
      have hlast_r₀ : hF'.entryRoot r₀ cLast = ζ ^ x :=
        rootsOfUnity.coe_injective (by simp [F', Fk, colScale, r₀])
      have hlast_r : hF'.entryRoot r cLast = ζ ^ (j + x) := by
        have hdvd_diff : (k : ℤ) ∣ (((rNat * (k - 1) : ℕ) : ℤ) + x) - (j + x) := by
          refine ⟨(rNat : ℤ) + ((-j) / (k : ℤ)), ?_⟩
          have hdiv := Int.emod_add_mul_ediv (-j) (k : ℤ)
          have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [Nat.cast_mul, hk1, hrNat_cast]
          linear_combination -hdiv
        have hpow_eq : ζ ^ (rNat * (k - 1)) * ζ ^ x = ζ ^ (j + x) := by
          rw [← zpow_natCast, ← zpow_add]; exact zpow_eq_of_dvd_sub ζ hdvd_diff
        rw [← hpow_eq]
        exact rootsOfUnity.coe_injective (by simp [F', Fk, colScale, r, cLast])
      have hother : ∀ v ∈ Finset.univ.erase cLast,
          φ (hF'.entryRoot r v) * (φ (hF'.entryRoot r₀ v))ᴴ =
            φ (ζ ^ (rNat * v.val)) * (φ 1)ᴴ := fun v hv ↦ by
        have hv_ne : v ≠ cLast := Finset.ne_of_mem_erase hv
        have hr_v : hF'.entryRoot r v = ζ ^ (rNat * v.val) :=
          rootsOfUnity.coe_injective (by simp [F', Fk, colScale, hv_ne, r])
        have hr₀_v : hF'.entryRoot r₀ v = 1 :=
          rootsOfUnity.coe_injective (by simp [F', Fk, colScale, hv_ne, r₀])
        rw [hr_v, hr₀_v]
      rw [hlast_r, hlast_r₀, Finset.sum_congr rfl hother] at horth
      exact eq_neg_of_add_eq_zero_left horth
    rw [hkey a, hkey b]

/-- Specialization of `CompleteMorphism.mul_conjTranspose_zpow_add_eq` at $b = 0$. -/
theorem CompleteMorphism.mul_conjTranspose_zpow_add_eq_one (hk : 0 < k) {ζ : rootsOfUnity k ℂ}
    (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (j a : ℤ) :
    φ (ζ ^ (j + a)) * (φ (ζ ^ a))ᴴ = φ (ζ ^ j) * (φ 1)ᴴ := by
  simpa using φ.mul_conjTranspose_zpow_add_eq hk hζ j a 0

/-- Natural-number exponent form of `CompleteMorphism.mul_conjTranspose_zpow_add_eq`. -/
theorem CompleteMorphism.mul_conjTranspose_pow_add_eq (hk : 0 < k) {ζ : rootsOfUnity k ℂ}
    (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (j a b : ℕ) :
    φ (ζ ^ (j + a)) * (φ (ζ ^ a))ᴴ = φ (ζ ^ (j + b)) * (φ (ζ ^ b))ᴴ := by
  simpa only [← Nat.cast_add, zpow_natCast] using
    φ.mul_conjTranspose_zpow_add_eq hk hζ (j : ℤ) (a : ℤ) (b : ℤ)

/-- Specialization of `CompleteMorphism.mul_conjTranspose_zpow_add_eq` to `zetaRoot k hk`. -/
theorem CompleteMorphism.mul_conjTranspose_zetaRoot_zpow_add_eq (hk : 0 < k) (j a b : ℤ) :
    φ (zetaRoot k hk ^ (j + a)) * (φ (zetaRoot k hk ^ a))ᴴ =
      φ (zetaRoot k hk ^ (j + b)) * (φ (zetaRoot k hk ^ b))ᴴ :=
  φ.mul_conjTranspose_zpow_add_eq hk (isPrimitiveRoot_zetaRoot k hk) j a b

/-- Specialization of `CompleteMorphism.mul_conjTranspose_pow_add_eq` to `zetaRoot k hk`. -/
theorem CompleteMorphism.mul_conjTranspose_zetaRoot_pow_add_eq (hk : 0 < k) (j a b : ℕ) :
    φ (zetaRoot k hk ^ (j + a)) * (φ (zetaRoot k hk ^ a))ᴴ =
      φ (zetaRoot k hk ^ (j + b)) * (φ (zetaRoot k hk ^ b))ᴴ :=
  φ.mul_conjTranspose_pow_add_eq hk (isPrimitiveRoot_zetaRoot k hk) j a b

end MorphismRelations

section StructureTheorem

private lemma aeval_cyclotomic_eq_zero_of_pow_eq_one {k m : ℕ} (hk : 0 < k)
    (U : Matrix (Fin m) (Fin m) ℂ) (hUk : U ^ k = 1)
    (hsum : ∀ p : ℕ, p.Prime → p ∣ k → ∑ a : Fin p, (U ^ (k / p)) ^ a.val = 0) :
    Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0 := by
  have hdvd_Xk : minpoly ℂ U ∣ (Polynomial.X ^ k - 1 : ℂ[X]) := minpoly.dvd ℂ U (by simp [hUk])
  have hsep : (Polynomial.X ^ k - 1 : ℂ[X]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hk.ne')
  have hcop_prime : ∀ {p : ℕ}, p.Prime → p ∣ k →
      IsCoprime (minpoly ℂ U) (Polynomial.X ^ (k / p) - 1 : ℂ[X]) := fun {p} hp hdvd ↦ by
    set gp : ℂ[X] := ∑ a ∈ Finset.range p, (Polynomial.X ^ (k / p) : ℂ[X]) ^ a
    have hfac : gp * (Polynomial.X ^ (k / p) - 1) = Polynomial.X ^ k - 1 := by
      rw [geom_sum_mul, ← pow_mul, Nat.div_mul_cancel hdvd]
    have hcop_gp : IsCoprime gp (Polynomial.X ^ (k / p) - 1) := (hfac ▸ hsep).isCoprime
    have haeval_gp : Polynomial.aeval U gp = 0 := by
      simp only [gp, map_sum, map_pow, Polynomial.aeval_X]
      rw [← Fin.sum_univ_eq_sum_range]
      exact hsum p hp hdvd
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℂ U haeval_gp
    rw [hQ] at hcop_gp
    exact hcop_gp.of_mul_left_left
  have hcop_div : ∀ d ∈ k.divisors.erase k,
      IsCoprime (minpoly ℂ U) (Polynomial.cyclotomic d ℂ) := fun d hd ↦ by
    have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    have hd_ne : d ≠ k := Finset.ne_of_mem_erase hd
    set q := k / d
    have hdq : d * q = k := Nat.mul_div_cancel' hd_dvd
    have hq_gt1 : 1 < q := by by_contra! hle; interval_cases q <;> simp_all
    set p := q.minFac
    have hp : p.Prime := Nat.minFac_prime hq_gt1.ne'
    obtain ⟨c, hc_eq⟩ := Nat.minFac_dvd q
    have hpk : p ∣ k := hdq ▸ hc_eq ▸ dvd_mul_of_dvd_right (dvd_mul_right p c) d
    have hkp : k / p = d * c := by
      rw [← hdq, hc_eq, ← mul_assoc, mul_comm d p, mul_assoc]
      exact Nat.mul_div_cancel_left (d * c) hp.pos
    have hdvd_cyc : Polynomial.cyclotomic d ℂ ∣ (Polynomial.X ^ (k / p) - 1 : ℂ[X]) :=
      (Polynomial.cyclotomic.dvd_X_pow_sub_one d ℂ).trans
        (by rw [hkp, pow_mul]; exact ⟨∑ i ∈ Finset.range c, (Polynomial.X ^ d : ℂ[X]) ^ i,
          by rw [mul_comm, geom_sum_mul]⟩)
    obtain ⟨R, hR⟩ := hdvd_cyc
    have hcop := hcop_prime hp hpk
    rw [hR] at hcop
    exact hcop.of_mul_right_left
  have hprod_eq : (∏ d ∈ k.divisors.erase k, Polynomial.cyclotomic d ℂ) *
      Polynomial.cyclotomic k ℂ = Polynomial.X ^ k - 1 := by
    rw [mul_comm, Finset.mul_prod_erase k.divisors (fun d ↦ Polynomial.cyclotomic d ℂ)
      (Nat.mem_divisors_self k hk.ne'), Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℂ]
  rw [← hprod_eq] at hdvd_Xk
  obtain ⟨S, hS⟩ := (IsCoprime.prod_right hcop_div).dvd_of_dvd_mul_left hdvd_Xk
  rw [hS, map_mul, minpoly.aeval, zero_mul]

private noncomputable def forwardU {k m t : ℕ} (hk : 0 < k) (φ : CompleteMorphism k m t) :
    Matrix (Fin m) (Fin m) ℂ := ((m : ℂ)⁻¹) • (φ (zetaRoot k hk) * (φ 1)ᴴ)

private lemma forwardU_pow_mul {k m t : ℕ} (hk : 0 < k) (hm : 0 < m)
    (φ : CompleteMorphism k m t) (j : ℕ) :
    forwardU hk φ ^ j * φ 1 = φ (zetaRoot k hk ^ j) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  induction j with
  | zero => simp
  | succ j ih =>
    have hrel := φ.mul_conjTranspose_zetaRoot_pow_add_eq hk 1 j 0
    simp only [add_zero, pow_one, pow_zero] at hrel
    have hmul := congrArg (· * φ (zetaRoot k hk ^ j)) hrel
    rw [mul_assoc, φ.conjTranspose_mul_apply hk (zetaRoot k hk ^ j), mul_smul_comm, mul_one,
      add_comm 1 j] at hmul
    have hstep : φ (zetaRoot k hk ^ (j + 1)) = forwardU hk φ * φ (zetaRoot k hk ^ j) := by
      rw [← one_smul ℂ (φ (zetaRoot k hk ^ (j + 1))), ← inv_mul_cancel₀ hm0, ← smul_smul, hmul,
        forwardU, smul_mul_assoc]
    rw [hstep, ← ih, pow_succ', mul_assoc]

private noncomputable def forwardAmiablePair {k m t : ℕ}
    (hk : 0 < k) (hm : 0 < m) (φ : CompleteMorphism k m t) : AmiablePair m k t := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hZZs := φ.mul_conjTranspose_apply hk 1
  have hZ_inv : φ 1 * (((m : ℂ)⁻¹) • (φ 1)ᴴ) = 1 := by
    rw [mul_smul_comm, hZZs, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  have hU_unit : forwardU hk φ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have h1 := φ.mul_conjTranspose_apply hk (zetaRoot k hk)
    have hU1 : forwardU hk φ * φ 1 = φ (zetaRoot k hk) := by
      simpa using forwardU_pow_mul hk hm φ 1
    rw [← hU1, conjTranspose_mul, ← mul_assoc, mul_assoc (forwardU hk φ), hZZs,
      mul_smul_comm, mul_one, smul_mul_assoc] at h1
    exact smul_right_injective (Matrix (Fin m) (Fin m) ℂ) hm0 h1
  have hUk : forwardU hk φ ^ k = 1 := by
    have hζk : zetaRoot k hk ^ k = 1 :=
      Subtype.ext ((mem_rootsOfUnity k (zetaRoot k hk : ℂˣ)).mp (zetaRoot k hk).2)
    have hk_eq : forwardU hk φ ^ k * φ 1 = φ 1 := by
      simpa [hζk] using forwardU_pow_mul hk hm φ k
    rw [← mul_one (forwardU hk φ ^ k), ← hZ_inv, ← mul_assoc, hk_eq, hZ_inv]
  have hU_sum : ∀ p : ℕ, p.Prime → p ∣ k → ∑ a : Fin p, (forwardU hk φ ^ (k / p)) ^ a.val = 0 :=
    fun p hp hdvd ↦ by
      have hrew : (∑ a : Fin p, (forwardU hk φ ^ (k / p)) ^ a.val) * φ 1 = 0 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
          (φ.sum_zetaRoot_pow_prime_dvd_eq_zero hk hp hdvd 0)
        rw [← pow_mul, forwardU_pow_mul hk hm φ, zero_add]
      rw [← mul_one (∑ a : Fin p, (forwardU hk φ ^ (k / p)) ^ a.val), ← hZ_inv, ← mul_assoc,
        hrew, zero_mul]
  exact ⟨forwardU hk φ, φ 1, hU_unit, aeval_cyclotomic_eq_zero_of_pow_eq_one hk _ hUk hU_sum,
    fun j _ r s ↦ by rw [forwardU_pow_mul hk hm φ j]; exact φ.entry_pow_eq_one _ r s, hZZs⟩

private noncomputable def zetaPowIndex {k : ℕ} (hk : 0 < k) (u : rootsOfUnity k ℂ) : ℕ := by
  classical exact Nat.find (exists_zetaRoot_pow_eq hk u)

private lemma zetaPowIndex_lt {k : ℕ} (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    zetaPowIndex hk u < k := by
  classical exact (Nat.find_spec (exists_zetaRoot_pow_eq hk u)).1

private lemma zetaRoot_pow_zetaPowIndex {k : ℕ} (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    zetaRoot k hk ^ zetaPowIndex hk u = u := by
  classical exact (Nat.find_spec (exists_zetaRoot_pow_eq hk u)).2

private lemma pow_inj_of_lt {k a b : ℕ} {z : ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k)
    (ha : a < k) (hb : b < k) (h : z ^ a = z ^ b) : a = b := by
  have hstep : ∀ {u v : ℕ}, u ≤ v → v < k → z ^ u = z ^ v → u = v := fun {u v} huv hvk huv_eq ↦ by
    have hsub : z ^ (v - u) = 1 := mul_right_cancel₀ (pow_ne_zero u (hz.ne_zero hk.ne'))
      (by rw [← pow_add, Nat.sub_add_cancel huv, one_mul, huv_eq.symm])
    have := Nat.eq_zero_of_dvd_of_lt (hz.dvd_of_pow_eq_one _ hsub) (by omega)
    omega
  rcases le_total a b with hab | hba
  · exact hstep hab hb h
  · exact (hstep hba ha h.symm).symm

private lemma zetaPowIndex_zetaRoot_pow {k : ℕ} (hk : 0 < k) (j : ℕ) :
    zetaPowIndex hk (zetaRoot k hk ^ j) = j % k := by
  have h1 : zetaRoot k hk ^ zetaPowIndex hk (zetaRoot k hk ^ j) = zetaRoot k hk ^ (j % k) := by
    rw [zetaRoot_pow_zetaPowIndex]
    conv_lhs => rw [← Nat.div_add_mod j k]
    have hζk : zetaRoot k hk ^ k = 1 :=
      Subtype.ext ((mem_rootsOfUnity k (zetaRoot k hk : ℂˣ)).mp (zetaRoot k hk).2)
    rw [pow_add, pow_mul, hζk, one_pow, one_mul]
  exact pow_inj_of_lt hk (isPrimitiveRoot_zetaRoot k hk) (zetaPowIndex_lt hk _) (Nat.mod_lt j hk)
    (by simpa using congrArg (fun x : rootsOfUnity k ℂ ↦ ((x : ℂˣ) : ℂ)) h1)

private noncomputable def inverseCompleteMorphism {k m t : ℕ}
    (hk : 0 < k) (ht : 0 < t) (P : AmiablePair m k t) : CompleteMorphism k m t where
  toFun u := P.U ^ zetaPowIndex hk u * P.Z
  entry_pow_eq_one u r s :=
    P.pow_mul_entry_pow_eq_one (zetaPowIndex hk u) (zetaPowIndex_lt hk u) r s
  map_isButsonHadamard n H hH := by
    rw [isButsonHadamard_butsonBlockImage_iff, isButsonHadamard_iff_mul_conjTranspose ht]
    refine ⟨fun p q ↦ by
      rw [butsonBlockProd_apply]
      exact P.pow_mul_entry_pow_eq_one _ (zetaPowIndex_lt hk _) p.2 q.2, ?_⟩
    have hUk : P.U ^ k = 1 := P.isAmiablePair.isFlatPair.pow_eq_one
    have hζ := isPrimitiveRoot_zetaRoot k hk
    set z : ℂ := (((zetaRoot k hk : ℂˣ) : ℂ))
    have hconj_pow_U : ∀ b : ℕ, b ≤ k → (P.U ^ b)ᴴ = P.U ^ (k - b) := fun b hb ↦ by
      have hUb_pow : P.U ^ b * P.U ^ (k - b) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hb, hUk]
      rw [← one_mul (P.U ^ (k - b)), ← (pow_mem P.mem_unitaryGroup b).1, star_eq_conjTranspose,
        mul_assoc, hUb_pow, mul_one]
    have hconj_pow_z : ∀ b : ℕ, b ≤ k → star (z ^ b) = z ^ (k - b) := fun b hb ↦ by
      have hz_unit : z * star z = 1 := mul_star_coe_rootOfUnity hk (zetaRoot k hk)
      apply mul_left_cancel₀ (pow_ne_zero b (hζ.ne_zero hk.ne'))
      have h1 : z ^ b * star (z ^ b) = 1 := by rw [star_pow, ← mul_pow, hz_unit, one_pow]
      rw [h1, ← pow_add, Nat.add_sub_of_le hb, hζ.pow_eq_one]
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    let a (l : Fin n) := zetaPowIndex hk (hH.entryRoot i₁ l)
    let b (l : Fin n) := zetaPowIndex hk (hH.entryRoot i₂ l)
    let e (l : Fin n) := a l + (k - b l)
    set M := butsonBlockProd (fun u : rootsOfUnity k ℂ ↦ P.U ^ zetaPowIndex hk u * P.Z) H hH
    have hmat (l : Fin n) : (P.U ^ a l * P.Z) * (P.U ^ b l * P.Z)ᴴ = (m : ℂ) • P.U ^ e l := by
      rw [conjTranspose_mul, ← mul_assoc, mul_assoc (P.U ^ a l) P.Z P.Zᴴ, P.mul_conjTranspose_Z,
        mul_smul_comm, mul_one, smul_mul_assoc, hconj_pow_U (b l) (zetaPowIndex_lt hk _).le,
        ← pow_add]
    have hLHS : (M * Mᴴ) (i₁, r₁) (i₂, r₂) = (m : ℂ) * (∑ l : Fin n, P.U ^ e l) r₁ r₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hstep (l : Fin n) : ∑ c : Fin m, M (i₁, r₁) (l, c) * Mᴴ (l, c) (i₂, r₂) =
          (m : ℂ) * (P.U ^ e l) r₁ r₂ := by
        have hent := congr($(hmat l) r₁ r₂)
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hent
        simpa only [M, butsonBlockProd_apply, conjTranspose_apply] using hent
      rw [Finset.sum_congr rfl fun l _ ↦ hstep l, ← Finset.mul_sum, Matrix.sum_apply]
    rw [hLHS, smul_one_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      have he_eq (l : Fin n) : P.U ^ e l = 1 := by
        change P.U ^ (a l + (k - a l)) = 1
        rw [Nat.add_sub_of_le (zetaPowIndex_lt hk _).le, hUk]
      rw [Finset.sum_congr rfl fun l _ ↦ he_eq l, Matrix.sum_apply]
      by_cases hr : r₁ = r₂ <;> simp [hr, Matrix.one_apply, Fintype.card_prod, mul_comm]
    · have hz_pow (i l : Fin n) : H i l = z ^ zetaPowIndex hk (hH.entryRoot i l) := by
        simpa [z] using (congrArg (fun x : rootsOfUnity k ℂ ↦ ((x : ℂˣ) : ℂ))
          (zetaRoot_pow_zetaPowIndex hk (hH.entryRoot i l))).symm
      have horth := congr($(hH.isHadamard.mul_conjTranspose) i₁ i₂)
      rw [Matrix.mul_apply, smul_one_apply] at horth
      simp only [hi, ↓reduceIte] at horth
      have hsum_z : ∑ l : Fin n, z ^ e l = 0 := by
        rw [← horth]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [conjTranspose_apply, hz_pow i₁ l, hz_pow i₂ l,
          hconj_pow_z (b l) (zetaPowIndex_lt hk _).le, ← pow_add]
      obtain ⟨Q, hQ⟩ := (hζ.sum_pow_eq_zero_iff_cyclotomic_int_dvd hk.ne' e).mp hsum_z
      have haeval_Z : Polynomial.aeval P.U (Polynomial.cyclotomic k ℤ) = 0 := by
        have hmap := Polynomial.aeval_map_algebraMap ℂ P.U (Polynomial.cyclotomic k ℤ)
        rw [Polynomial.map_cyclotomic k (algebraMap ℤ ℂ)] at hmap
        exact hmap.symm.trans P.aeval_cyclotomic
      have hsum_U : ∑ l : Fin n, P.U ^ e l = 0 := by
        simpa [map_sum, map_pow, Polynomial.aeval_X, map_mul, haeval_Z] using
          congrArg (Polynomial.aeval P.U) hQ
      rw [hsum_U]
      simp [hi]

private lemma inverseCompleteMorphism_zetaRoot_pow {k m t : ℕ}
    (hk : 0 < k) (ht : 0 < t) (P : AmiablePair m k t) (j : ℕ) :
    inverseCompleteMorphism hk ht P (zetaRoot k hk ^ j) = P.U ^ j * P.Z := by
  change P.U ^ zetaPowIndex hk (zetaRoot k hk ^ j) * P.Z = P.U ^ j * P.Z
  rw [zetaPowIndex_zetaRoot_pow hk j]
  conv_rhs => rw [← Nat.div_add_mod j k]
  rw [pow_add, pow_mul, P.isAmiablePair.isFlatPair.pow_eq_one, one_pow, one_mul]

/-- Explicit bijection between complete morphisms $\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ and
$(k, t)$-amiable pairs of $m \times m$ matrices for $k, m, t > 0$. -/
noncomputable def completeMorphismEquivAmiablePair {k m t : ℕ}
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) :
    CompleteMorphism k m t ≃ AmiablePair m k t where
  toFun := forwardAmiablePair hk hm
  invFun := inverseCompleteMorphism hk ht
  left_inv φ := by
    ext u r s
    change (forwardU hk φ ^ zetaPowIndex hk u * φ 1) r s = φ u r s
    rw [forwardU_pow_mul hk hm φ (zetaPowIndex hk u), zetaRoot_pow_zetaPowIndex hk u]
  right_inv P := by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hZ0 : inverseCompleteMorphism hk ht P 1 = P.Z := by
      simpa using inverseCompleteMorphism_zetaRoot_pow hk ht P 0
    have hZ1 : inverseCompleteMorphism hk ht P (zetaRoot k hk) = P.U * P.Z := by
      simpa using inverseCompleteMorphism_zetaRoot_pow hk ht P 1
    ext r s
    · change (((m : ℂ)⁻¹) • (inverseCompleteMorphism hk ht P (zetaRoot k hk) *
        (inverseCompleteMorphism hk ht P 1)ᴴ)) r s = P.U r s
      rw [hZ1, hZ0, mul_assoc, P.mul_conjTranspose_Z, mul_smul_comm, mul_one,
        smul_smul, inv_mul_cancel₀ hm0, one_smul]
    · exact congr($hZ0 r s)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_apply_U {k m t : ℕ} (hk : 0 < k)
    (hm : 0 < m) (ht : 0 < t) (φ : CompleteMorphism k m t) :
    (completeMorphismEquivAmiablePair hk hm ht φ).U =
      ((m : ℂ)⁻¹) • (φ (zetaRoot k hk) * (φ 1)ᴴ) := (rfl)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_apply_Z {k m t : ℕ} (hk : 0 < k)
    (hm : 0 < m) (ht : 0 < t) (φ : CompleteMorphism k m t) :
    (completeMorphismEquivAmiablePair hk hm ht φ).Z = φ 1 := (rfl)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow {k m t : ℕ}
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) (P : AmiablePair m k t) (j : ℕ) :
    (completeMorphismEquivAmiablePair hk hm ht).symm P (zetaRoot k hk ^ j) = P.U ^ j * P.Z :=
  inverseCompleteMorphism_zetaRoot_pow hk ht P j

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_symm_apply_one {k m t : ℕ} (hk : 0 < k)
    (hm : 0 < m) (ht : 0 < t) (P : AmiablePair m k t) :
    (completeMorphismEquivAmiablePair hk hm ht).symm P 1 = P.Z := by
  simpa using completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow hk hm ht P 0

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_symm_apply_zetaRoot {k m t : ℕ} (hk : 0 < k)
    (hm : 0 < m) (ht : 0 < t) (P : AmiablePair m k t) :
    (completeMorphismEquivAmiablePair hk hm ht).symm P (zetaRoot k hk) = P.U * P.Z := by
  simpa using completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow hk hm ht P 1

/-- For $k, m, t > 0$, the unscaled product $\phi(\zeta_k) \phi(1)^\ast$ equals $m U$, where
$(U, Z)$ is the $(k, t)$-amiable pair associated to $\phi$. -/
theorem CompleteMorphism.mul_conjTranspose_zetaRoot_one_eq_smul_U {k m t : ℕ}
    (φ : CompleteMorphism k m t) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) :
    φ (zetaRoot k hk) * (φ 1)ᴴ = (m : ℂ) • (completeMorphismEquivAmiablePair hk hm ht φ).U := by
  rw [completeMorphismEquivAmiablePair_apply_U, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- For $k > 0$ and $m > 1$, the unscaled product $\phi(\zeta_k) \phi(1)^\ast$ is not unitary. -/
theorem CompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup {k m t : ℕ}
    (φ : CompleteMorphism k m t) (hk : 0 < k) (hm : 1 < m) :
    φ (zetaRoot k hk) * (φ 1)ᴴ ∉ Matrix.unitaryGroup (Fin m) ℂ := by
  intro hmem
  have hunit := mem_unitaryGroup_iff.mp hmem
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc,
    mul_assoc (φ (zetaRoot k hk)) (φ 1)ᴴ (φ 1), φ.conjTranspose_mul_apply hk 1, mul_smul_comm,
    mul_one, smul_mul_assoc, φ.mul_conjTranspose_apply hk (zetaRoot k hk), smul_smul] at hunit
  let i₀ : Fin m := ⟨0, Nat.zero_lt_of_lt hm⟩
  have hnat : m * m = 1 := by
    exact_mod_cast (by simpa [i₀] using congr($hunit i₀ i₀) : (m : ℂ) * (m : ℂ) = 1)
  nlinarith

/-- For $k, t > 0$ and $m > 1$, the unscaled product $\phi(\zeta_k) \phi(1)^\ast$ differs from the
unitary matrix $U$ of the $(k, t)$-amiable pair associated to $\phi$. -/
theorem CompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U {k m t : ℕ}
    (φ : CompleteMorphism k m t) (hk : 0 < k) (hm : 1 < m) (ht : 0 < t) :
    φ (zetaRoot k hk) * (φ 1)ᴴ ≠
      (completeMorphismEquivAmiablePair hk (Nat.zero_lt_of_lt hm) ht φ).U := fun heq ↦
  φ.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup hk hm
    (heq ▸ (completeMorphismEquivAmiablePair hk (Nat.zero_lt_of_lt hm) ht φ).mem_unitaryGroup)

private def cohnRotation : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s ↦ if r = 0 then (if s = 0 then 0 else -1) else (if s = 0 then 1 else 0)

private def cohnSylvester : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s ↦ if r = 1 ∧ s = 1 then -1 else 1

/-- Concrete $(4, 2)$-amiable pair for Cohn's map $\mathrm{BH}(n, 4) \to \mathrm{BH}(2n, 2)$. -/
noncomputable def cohnAmiablePair : AmiablePair 2 4 2 where
  U := cohnRotation
  Z := cohnSylvester
  mem_unitaryGroup := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext r s; fin_cases r <;> fin_cases s <;> simp [cohnRotation, Matrix.mul_apply, Fin.sum_univ_two]
  aeval_cyclotomic := by
    refine aeval_cyclotomic_eq_zero_of_pow_eq_one (by decide : 0 < 4) cohnRotation ?_ ?_
    · ext r s; fin_cases r <;> fin_cases s <;>
        simp [pow_succ, cohnRotation, Matrix.mul_apply, Fin.sum_univ_two]
    · intro p hp hdvd
      have hp2 : p = 2 := by
        have := Nat.le_of_dvd (by decide : 0 < 4) hdvd
        have := hp.two_le
        interval_cases p <;>
          first | rfl | exact absurd hdvd (by decide) | exact absurd hp (by decide)
      subst hp2
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Fin.sum_univ_two, sq, cohnRotation, Matrix.mul_apply]
  pow_mul_entry_pow_eq_one j hj r s := by
    interval_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [pow_succ, cohnRotation, cohnSylvester, Matrix.mul_apply, Fin.sum_univ_two]
  mul_conjTranspose_Z := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [cohnSylvester, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Cohn's complete morphism $\mathrm{BH}(n, 4) \to \mathrm{BH}(2n, 2)$ associated to
`cohnAmiablePair` via `completeMorphismEquivAmiablePair`. -/
noncomputable def cohnCompleteMorphism : CompleteMorphism 4 2 2 :=
  (completeMorphismEquivAmiablePair (by decide) two_pos two_pos).symm cohnAmiablePair

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_cohnCompleteMorphism
    (hk : 0 < 4) (hm : 0 < 2) (ht : 0 < 2) :
    completeMorphismEquivAmiablePair hk hm ht cohnCompleteMorphism = cohnAmiablePair :=
  (completeMorphismEquivAmiablePair hk hm ht).apply_symm_apply cohnAmiablePair

/-- Concrete $(4, 2, 2)$ witness on `cohnCompleteMorphism` showing that the unscaled product
$\phi(\zeta_4) \phi(1)^\ast$ differs from `cohnAmiablePair.U`. -/
theorem cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_ne_U :
    cohnCompleteMorphism (zetaRoot 4 (by decide)) * (cohnCompleteMorphism 1)ᴴ ≠
      cohnAmiablePair.U := by
  simpa using cohnCompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U
    (by decide) (by decide) two_pos

/-- Concrete $(4, 2, 2)$ witness on `cohnCompleteMorphism` showing that the unscaled product
$\phi(\zeta_4) \phi(1)^\ast$ is not unitary. -/
theorem cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup :
    cohnCompleteMorphism (zetaRoot 4 (by decide)) * (cohnCompleteMorphism 1)ᴴ ∉
      Matrix.unitaryGroup (Fin 2) ℂ :=
  cohnCompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup (by decide) (by decide)

end StructureTheorem

end Papers.arxiv_2610_28394
