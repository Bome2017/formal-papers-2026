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

public import PaperLib.RingTheory.RootsOfUnity.VanishingSum
public import Papers.arxiv_2610_28394.ButsonMorphisms
public import Papers.arxiv_2610_28394.Defs

import PaperLib.RingTheory.RootsOfUnity.LamLeung
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Papers.arxiv_2610_28394.Integrality
import Papers.arxiv_2610_28394.MonomialPairs
import Papers.arxiv_2610_28394.SevenToSixMorphism

/-!
# Vanishing-Sum Obstructions, Prime-Power Classification, and Coprime Reductions

This module formalizes the Lam--Leung vanishing-sum obstruction for complete morphisms of Butson
Hadamard matrices, the prime-power and real Hadamard target classifications, partial-domain
maximality obstructions (`3 ∉ W(2)` for Compton--Craigen--de Launey and `p ∉ W(2^b)` for Gow
morphisms), block-size optimality at $(7, 6)$, the coprime Kronecker product of amiable pairs and
complete morphisms, and the reduction of morphism existence to prime divisors not dividing the
target order, following Ronan Egan and Pádraig Ó Catháin, *On complete morphisms of Butson Hadamard
matrices* (`arXiv:2610.28394v1`).

## Main declarations

- Vanishing-sum obstructions:
  `CompleteMorphism.mem_vanishingWeightSubmonoid_of_prime_dvd`,
  `CompleteMorphism.vanishingWeightSubmonoid_le`,
  `IsAmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd`,
  `IsAmiablePair.vanishingWeightSubmonoid_le`,
  `AmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd`,
  `AmiablePair.vanishingWeightSubmonoid_le`
- Prime-power, real Hadamard, and partial-domain obstructions:
  `exists_completeMorphism_prime_pow_iff`,
  `exists_completeMorphism_two_iff`,
  `nonempty_completeMorphism_two_pow`,
  `two_pow_pred_dvd_of_completeMorphism_two`,
  `isEmpty_completeMorphism_two_of_odd_prime_dvd`,
  `three_notMem_vanishingWeightSubmonoid_two`,
  `sum_three_pow_two_ne_zero`,
  `not_exists_partialMorphism_ccdel_extension`,
  `not_exists_partialMorphism_odd_prime_pow_two_extension`
- Block-size optimality at $(7, 6)$:
  `six_dvd_of_isAmiablePair_seven_six`,
  `six_dvd_of_completeMorphism_seven_six`,
  `le_of_completeMorphism_seven_six`
- Coprime Kronecker products and prime-divisor reduction:
  `IsFlatPair.kronecker_of_coprime`,
  `IsAmiablePair.kronecker_of_coprime`,
  `AmiablePair.kroneckerOfCoprime`,
  `CompleteMorphism.kroneckerOfCoprime`,
  `exists_completeMorphism_iff_forall_prime_dvd`,
  `exists_completeMorphism_six_of_prime_dvd_mem`,
  `IsAmiablePair.prime_pred_dvd`,
  `CompleteMorphism.prime_pred_dvd`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Corollary 2.6 (`\label{thm:obstruction}`):
    `CompleteMorphism.mem_vanishingWeightSubmonoid_of_prime_dvd`,
    `CompleteMorphism.vanishingWeightSubmonoid_le`,
    `IsAmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd`,
    `IsAmiablePair.vanishingWeightSubmonoid_le`,
    `AmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd`,
    `AmiablePair.vanishingWeightSubmonoid_le`.
  - Corollary 2.7 (`\label{cor:primepower}`):
    `exists_completeMorphism_prime_pow_iff`,
    `exists_completeMorphism_two_iff`,
    `nonempty_completeMorphism_two_pow`,
    `two_pow_pred_dvd_of_completeMorphism_two`,
    `isEmpty_completeMorphism_two_of_odd_prime_dvd`.
  - Section 2, partial-morphism domain maximality (line 161):
    `three_notMem_vanishingWeightSubmonoid_two`,
    `sum_three_pow_two_ne_zero`,
    `not_exists_partialMorphism_ccdel_extension`,
    `not_exists_partialMorphism_odd_prime_pow_two_extension`.
  - Section 3, block-size optimality at $(7, 6)$ (line 170):
    `six_dvd_of_isAmiablePair_seven_six`,
    `six_dvd_of_completeMorphism_seven_six`,
    `le_of_completeMorphism_seven_six`.
  - Remark 3.5 (`\label{rem:cost}`):
    `IsFlatPair.kronecker_of_coprime`,
    `IsAmiablePair.kronecker_of_coprime`,
    `AmiablePair.kroneckerOfCoprime`,
    `CompleteMorphism.kroneckerOfCoprime`,
    `exists_completeMorphism_iff_forall_prime_dvd`,
    `exists_completeMorphism_six_of_prime_dvd_mem`,
    `IsAmiablePair.prime_pred_dvd`,
    `CompleteMorphism.prime_pred_dvd`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Kronecker Polynomial

section VanishingObstruction

/-- If $\phi : \mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ is a complete morphism ($k, m, t > 0$),
then every prime divisor $p \mid k$ lies in `rootsOfUnity.vanishingWeightSubmonoid t`, i.e. is a
nonnegative integer combination of the prime divisors of $t$. -/
theorem CompleteMorphism.mem_vanishingWeightSubmonoid_of_prime_dvd {k m t p : ℕ}
    (φ : CompleteMorphism k m t) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t)
    (hp : p.Prime) (hdvd : p ∣ k) :
    p ∈ rootsOfUnity.vanishingWeightSubmonoid t := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hmat := φ.sum_zetaRoot_pow_prime_dvd_eq_zero hk hp hdvd 0
  have hsum : ∑ a : Fin p, φ (zetaRoot k hk ^ (0 + (k / p) * a.val)) i₀ i₀ = 0 := by
    simpa [Matrix.sum_apply] using congr($hmat i₀ i₀)
  exact rootsOfUnity.mem_vanishingWeightSubmonoid_of_sum_eq_zero ht.ne'
    (fun a ↦ φ.entry_pow_eq_one _ i₀ i₀) hsum

/-- If $\phi : \mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ is a complete morphism ($k, m, t > 0$),
then `rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t`. -/
theorem CompleteMorphism.vanishingWeightSubmonoid_le {k m t : ℕ}
    (φ : CompleteMorphism k m t) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) :
    rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t := by
  rw [rootsOfUnity.vanishingWeightSubmonoid_def k]
  exact AddSubmonoid.closure_le.mpr fun p ⟨hp, hdvd⟩ ↦
    φ.mem_vanishingWeightSubmonoid_of_prime_dvd hk hm ht hp hdvd

/-- Amiable-pair form of the vanishing-sum obstruction: if $(U, Z)$ is a $(k, t)$-amiable pair of
size $m$ ($k, m, t > 0$), then every prime divisor $p \mid k$ lies in
`rootsOfUnity.vanishingWeightSubmonoid t`. -/
theorem IsAmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd {k t m p : ℕ}
    {U Z : Matrix (Fin m) (Fin m) ℂ} (h : IsAmiablePair k t U Z)
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) (hp : p.Prime) (hdvd : p ∣ k) :
    p ∈ rootsOfUnity.vanishingWeightSubmonoid t := by
  let φ := (completeMorphismEquivAmiablePair hk hm ht).symm (AmiablePair.ofIsAmiablePair U Z h)
  exact φ.mem_vanishingWeightSubmonoid_of_prime_dvd hk hm ht hp hdvd

/-- If $(U, Z)$ is a $(k, t)$-amiable pair of size $m$ ($k, m, t > 0$), then
`rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t`. -/
theorem IsAmiablePair.vanishingWeightSubmonoid_le {k t m : ℕ}
    {U Z : Matrix (Fin m) (Fin m) ℂ} (h : IsAmiablePair k t U Z)
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) :
    rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t := by
  rw [rootsOfUnity.vanishingWeightSubmonoid_def k]
  exact AddSubmonoid.closure_le.mpr fun p ⟨hp, hdvd⟩ ↦
    h.mem_vanishingWeightSubmonoid_of_prime_dvd hk hm ht hp hdvd

/-- Bundled `AmiablePair` form of the vanishing-sum obstruction: every prime divisor $p \mid k$
belongs to `rootsOfUnity.vanishingWeightSubmonoid t` when $k, m, t > 0$. -/
theorem AmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd {m k t p : ℕ}
    (P : AmiablePair m k t) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t)
    (hp : p.Prime) (hdvd : p ∣ k) :
    p ∈ rootsOfUnity.vanishingWeightSubmonoid t :=
  P.isAmiablePair.mem_vanishingWeightSubmonoid_of_prime_dvd hk hm ht hp hdvd

/-- Bundled `AmiablePair` form of submonoid monotonicity: for $k, m, t > 0$,
`rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t`. -/
theorem AmiablePair.vanishingWeightSubmonoid_le {m k t : ℕ}
    (P : AmiablePair m k t) (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) :
    rootsOfUnity.vanishingWeightSubmonoid k ≤ rootsOfUnity.vanishingWeightSubmonoid t :=
  P.isAmiablePair.vanishingWeightSubmonoid_le hk hm ht

end VanishingObstruction

section PrimePowerClassification

/-- Prime-power target classification: for a prime $q$, $b > 0$, and $k > 0$, a complete morphism
$\mathrm{BH}(n, k) \to \mathrm{BH}(m n, q^b)$ with $m > 0$ exists if and only if $k = q^a$ for
some $a \in \mathbb{N}$. -/
theorem exists_completeMorphism_prime_pow_iff {q b k : ℕ}
    (hq : q.Prime) (hb : 0 < b) (hk : 0 < k) :
    (∃ m > 0, Nonempty (CompleteMorphism k m (q ^ b))) ↔ ∃ a : ℕ, k = q ^ a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, ⟨φ⟩⟩
    obtain ⟨a, r, hndvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' q hq.ne_one
    have hr_pos : 0 < r := Nat.pos_of_mul_pos_left hk
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with hr1 | hr_gt1
    · exact ⟨a, by rw [← hr1]; simp⟩
    · exfalso
      let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr_gt1.ne'
      have hpr : p ∣ r := Nat.minFac_dvd r
      have hpk : p ∣ q ^ a * r := dvd_mul_of_dvd_right hpr (q ^ a)
      have hmem := φ.mem_vanishingWeightSubmonoid_of_prime_dvd hk hm (pow_pos hq.pos b) hp hpk
      have hqp : q ∣ p := (rootsOfUnity.mem_vanishingWeightSubmonoid_prime_pow_iff hq hb).mp hmem
      rcases (Nat.dvd_prime hp).mp hqp with hq1 | rfl
      · exact hq.ne_one hq1
      · exact hndvd hpr
  · rintro ⟨a, rfl⟩
    rcases le_or_gt a b with hab | hba
    · exact ⟨1, Nat.one_pos, ⟨primePowCompleteMorphismOfLe hab⟩⟩
    · exact ⟨q ^ (a - b), pow_pos hq.pos (a - b), ⟨primePowCompleteMorphism hq hb hba.le⟩⟩

/-- Real Hadamard target classification: for $k > 0$, a complete morphism
$\mathrm{BH}(n, k) \to \mathrm{BH}(m n, 2)$ with $m > 0$ exists if and only if $k = 2^\alpha$ for
some $\alpha \in \mathbb{N}$. -/
theorem exists_completeMorphism_two_iff {k : ℕ} (hk : 0 < k) :
    (∃ m > 0, Nonempty (CompleteMorphism k m 2)) ↔ ∃ α : ℕ, k = 2 ^ α := by
  simpa using exists_completeMorphism_prime_pow_iff Nat.prime_two Nat.one_pos hk

/-- Explicit realization of the minimal block size for real Hadamard targets: for $\alpha \ge 1$,
there exists a complete morphism $\mathrm{BH}(n, 2^\alpha) \to \mathrm{BH}(2^{\alpha - 1} n, 2)$.
-/
theorem nonempty_completeMorphism_two_pow {α : ℕ} (hα : 1 ≤ α) :
    Nonempty (CompleteMorphism (2 ^ α) (2 ^ (α - 1)) 2) :=
  ⟨by simpa using primePowCompleteMorphism Nat.prime_two Nat.one_pos hα⟩

/-- Optimality of the block size $2^{\alpha - 1}$ for real Hadamard targets: for $\alpha \ge 1$,
every complete morphism $\mathrm{BH}(n, 2^\alpha) \to \mathrm{BH}(m n, 2)$ satisfies
$2^{\alpha - 1} \mid m$. -/
theorem two_pow_pred_dvd_of_completeMorphism_two {α m : ℕ} (hα : 1 ≤ α)
    (φ : CompleteMorphism (2 ^ α) m 2) : 2 ^ (α - 1) ∣ m := by
  simpa using φ.prime_pow_sub_dvd Nat.prime_two Nat.one_pos hα

/-- No complete morphism $\mathrm{BH}(n, k) \to \mathrm{BH}(m n, 2)$ ($m > 0$) exists whenever
$k$ is divisible by an odd prime $p$; hence every morphism from such an alphabet onto real Hadamard
matrices is necessarily partial. -/
theorem isEmpty_completeMorphism_two_of_odd_prime_dvd {p k m : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hdvd : p ∣ k) (hm : 0 < m) :
    IsEmpty (CompleteMorphism k m 2) := by
  refine isEmpty_iff.mpr fun φ ↦ ?_
  have hmem := ((CompleteMorphism.ofDvd hdvd).comp φ).mem_vanishingWeightSubmonoid_of_prime_dvd
    hp.pos (by simpa using hm) (by decide : 0 < 2) hp dvd_rfl
  have h2 : 2 ∣ p := (rootsOfUnity.mem_vanishingWeightSubmonoid_prime_iff Nat.prime_two).mp hmem
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

end PrimePowerClassification

section PartialDomainMaximality

/-- The weight `3` does not belong to `rootsOfUnity.vanishingWeightSubmonoid 2`. -/
theorem three_notMem_vanishingWeightSubmonoid_two :
    3 ∉ rootsOfUnity.vanishingWeightSubmonoid 2 :=
  (rootsOfUnity.mem_vanishingWeightSubmonoid_prime_iff Nat.prime_two).not.mpr (by decide)

/-- No `3`-term sum of square roots of unity (`±1`) in `ℂ` vanishes. -/
theorem sum_three_pow_two_ne_zero {u : Fin 3 → ℂ} (hu : ∀ i, u i ^ 2 = 1) :
    ∑ i : Fin 3, u i ≠ 0 :=
  rootsOfUnity.sum_ne_zero_of_notMem_vanishingWeightSubmonoid (by decide)
    three_notMem_vanishingWeightSubmonoid_two hu

private lemma butsonBlockProd_row_orth_zero_cancel {k m t p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ}
    {H : Matrix (Fin p) (Fin p) ℂ} (hH : IsButsonHadamard k H)
    (himg : IsButsonHadamard t (butsonBlockImage φ H hH))
    {s : rootsOfUnity k ℂ} (hs : ∀ j : Fin p, hH.entryRoot ⟨0, hp⟩ j = s)
    (i₁ : Fin p) (hne : ⟨0, hp⟩ ≠ i₁) :
    ∑ j : Fin p, (φ (hH.entryRoot i₁ j))ᴴ = 0 := by
  have hprod : IsButsonHadamard t (butsonBlockProd φ H hH) :=
    (isButsonHadamard_butsonBlockImage_iff φ H hH).mp himg
  have hMM := hprod.isHadamard.mul_conjTranspose
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hdiag : (p : ℂ) • (φ s * (φ s)ᴴ) = (p * m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext r₁ r₂
    have h00 := congr($hMM (⟨0, hp⟩, r₁) (⟨0, hp⟩, r₂))
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h00
    have hlhs : (∑ x : Fin p, ∑ c : Fin m,
        butsonBlockProd φ H hH (⟨0, hp⟩, r₁) (x, c) *
          (butsonBlockProd φ H hH)ᴴ (x, c) (⟨0, hp⟩, r₂)) =
        (p : ℂ) * (φ s * (φ s)ᴴ) r₁ r₂ := by
      calc
        _ = ∑ _x : Fin p, (φ s * (φ s)ᴴ) r₁ r₂ :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [butsonBlockProd_apply, Matrix.conjTranspose_apply, hs]
        _ = (p : ℂ) * (φ s * (φ s)ᴴ) r₁ r₂ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrhs : (((Fintype.card (Fin p × Fin m) : ℂ) •
        (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)) (⟨0, hp⟩, r₁) (⟨0, hp⟩, r₂)) =
        ((p * m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) r₁ r₂ := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul, Prod.mk.injEq, true_and]
    rw [hlhs, hrhs] at h00
    simpa [Matrix.smul_apply, smul_eq_mul] using h00
  have hss : φ s * (φ s)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    apply smul_right_injective (Matrix (Fin m) (Fin m) ℂ) hp0
    change (p : ℂ) • (φ s * (φ s)ᴴ) = (p : ℂ) • ((m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    rw [hdiag, smul_smul]
  have hss_left : φ s * ((m : ℂ)⁻¹ • (φ s)ᴴ) = 1 := by
    rw [mul_smul_comm, hss, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  have hss_right : ((m : ℂ)⁻¹ • (φ s)ᴴ) * φ s = 1 := mul_eq_one_comm.mp hss_left
  have horth : φ s * ∑ j : Fin p, (φ (hH.entryRoot i₁ j))ᴴ = 0 := by
    rw [Finset.mul_sum]
    ext r₁ r₂
    have h01 := congr($hMM (⟨0, hp⟩, r₁) (i₁, r₂))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      butsonBlockProd_apply, hs] at h01
    have hzero : ((Fintype.card (Fin p × Fin m) : ℂ) •
        (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)) (⟨0, hp⟩, r₁) (i₁, r₂) = 0 := by
      simp [hne]
    rw [hzero] at h01
    simpa [Matrix.sum_apply, Matrix.mul_apply] using h01
  have hcancel := congrArg (((m : ℂ)⁻¹ • (φ s)ᴴ) * ·) horth
  rwa [← mul_assoc, hss_right, one_mul, mul_zero] at hcancel

/-- Domain maximality for Compton--Craigen--de Launey partial morphisms: no map
`φ : rootsOfUnity 6 ℂ → Matrix (Fin m) (Fin m) ℂ` (`m > 0`) can send all `3 × 3` matrices
`H ∈ BH(3, 6)` with entries in `(μ₆ \ {±1}) ∪ {s}` (for either `s = 1` or `s = -1`) to
`BH(3m, 2)`, because this produces a vanishing sum of `3` elements of `μ₂`. -/
theorem not_exists_partialMorphism_ccdel_extension {m : ℕ} (hm : 0 < m)
    (s : rootsOfUnity 6 ℂ) (hs : s = 1 ∨ s = zetaRoot 6 (by decide) ^ 3)
    (φ : rootsOfUnity 6 ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hφ : ∀ (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : IsButsonHadamard 6 H),
      (∀ i j, hH.entryRoot i j = s ∨
        ((((hH.entryRoot i j : ℂˣ) : ℂ)) ≠ 1 ∧ (((hH.entryRoot i j : ℂˣ) : ℂ)) ≠ -1)) →
      IsButsonHadamard 2 (butsonBlockImage φ H hH)) :
    False := by
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    (((s : ℂˣ) : ℂ)) • fourierButson 3
  have hH : IsButsonHadamard 6 H :=
    (isButsonHadamard_fourierButson_of_dvd (by decide : 0 < 3) (by decide : 3 ∣ 6)).smul_rootOfUnity
      (by decide : 0 < 6) s
  let ζ₆ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
  have hz6_sq : ζ₆ ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) := by
    change (((zetaRoot 6 (by decide) : ℂˣ) : ℂ)) ^ 2 = _
    rw [coe_zetaRoot, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz6_prim : IsPrimitiveRoot ζ₆ 6 := isPrimitiveRoot_zetaRoot 6 (by decide)
  have hpow_mod : ∀ n : ℕ, ζ₆ ^ n = ζ₆ ^ (n % 6) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 6]
    rw [pow_add, pow_mul, hz6_prim.pow_eq_one, one_pow, one_mul]
  have hne_pm : ∀ e ∈ ({1, 2, 4, 5} : Finset ℕ), ζ₆ ^ e ≠ 1 ∧ ζ₆ ^ e ≠ -1 := by
    intro e he
    have hnot1 : ζ₆ ^ e ≠ 1 := fun h1 ↦ by
      have hd := hz6_prim.dvd_of_pow_eq_one e h1
      fin_cases he <;> omega
    have hnotneg : ζ₆ ^ e ≠ -1 := fun hneg ↦ by
      have hsq : ζ₆ ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
      have hd := hz6_prim.dvd_of_pow_eq_one (2 * e) hsq
      fin_cases he <;> omega
    exact ⟨hnot1, hnotneg⟩
  have hH_dom : ∀ i j : Fin 3, hH.entryRoot i j = s ∨
      ((((hH.entryRoot i j : ℂˣ) : ℂ)) ≠ 1 ∧ (((hH.entryRoot i j : ℂˣ) : ℂ)) ≠ -1) := by
    intro i j
    have hij : (((hH.entryRoot i j : ℂˣ) : ℂ)) =
        (((s : ℂˣ) : ℂ)) * ζ₆ ^ (2 * (i.val * j.val)) := by
      simp only [IsButsonHadamard.coe_entryRoot, H, Matrix.smul_apply, smul_eq_mul,
        fourierButson_apply]
      rw [← hz6_sq, ← pow_mul]
    rcases hs with rfl | rfl
    · have hij' : (((hH.entryRoot i j : ℂˣ) : ℂ)) = ζ₆ ^ ((2 * (i.val * j.val)) % 6) := by
        rw [hij, OneMemClass.coe_one, Units.val_one, one_mul, hpow_mod]
      fin_cases i <;> fin_cases j
      · left; exact rootsOfUnity.coe_injective (by simpa using hij')
      · left; exact rootsOfUnity.coe_injective (by simpa using hij')
      · left; exact rootsOfUnity.coe_injective (by simpa using hij')
      · left; exact rootsOfUnity.coe_injective (by simpa using hij')
      · right; rw [hij']; exact hne_pm 2 (by decide)
      · right; rw [hij']; exact hne_pm 4 (by decide)
      · left; exact rootsOfUnity.coe_injective (by simpa using hij')
      · right; rw [hij']; exact hne_pm 4 (by decide)
      · right; rw [hij']; exact hne_pm 2 (by decide)
    · have hij' : (((hH.entryRoot i j : ℂˣ) : ℂ)) = ζ₆ ^ ((3 + 2 * (i.val * j.val)) % 6) := by
        rw [hij, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
        change ζ₆ ^ 3 * ζ₆ ^ (2 * (i.val * j.val)) = _
        rw [← pow_add, hpow_mod]
      have hs3 : ((((zetaRoot 6 (by decide) ^ 3 : rootsOfUnity 6 ℂ) : ℂˣ) : ℂ)) = ζ₆ ^ 3 := by
        rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
      fin_cases i <;> fin_cases j
      · left; exact rootsOfUnity.coe_injective (by dsimp only; rw [hij', hs3]; rfl)
      · left; exact rootsOfUnity.coe_injective (by dsimp only; rw [hij', hs3]; rfl)
      · left; exact rootsOfUnity.coe_injective (by dsimp only; rw [hij', hs3]; rfl)
      · left; exact rootsOfUnity.coe_injective (by dsimp only; rw [hij', hs3]; rfl)
      · right; rw [hij']; exact hne_pm 5 (by decide)
      · right; rw [hij']; exact hne_pm 1 (by decide)
      · left; exact rootsOfUnity.coe_injective (by dsimp only; rw [hij', hs3]; rfl)
      · right; rw [hij']; exact hne_pm 1 (by decide)
      · right; rw [hij']; exact hne_pm 5 (by decide)
  have himg := hφ H hH hH_dom
  have hrow0 : ∀ j : Fin 3, hH.entryRoot ⟨0, by decide⟩ j = s := fun j ↦
    rootsOfUnity.coe_injective (by simp [H, fourierButson_apply])
  have hsum_mat := butsonBlockProd_row_orth_zero_cancel hm (by decide : 0 < 3) hH himg hrow0
    ⟨1, by decide⟩ (by decide)
  let r₀ : Fin m := ⟨0, hm⟩
  have hprod : IsButsonHadamard 2 (butsonBlockProd φ H hH) :=
    (isButsonHadamard_butsonBlockImage_iff φ H hH).mp himg
  have hpow : ∀ j : Fin 3, ((φ (hH.entryRoot ⟨1, by decide⟩ j))ᴴ r₀ r₀) ^ 2 = 1 := fun j ↦ by
    rw [Matrix.conjTranspose_apply, ← star_pow]
    have hent := hprod.entry_pow_eq_one (⟨1, by decide⟩, r₀) (j, r₀)
    simp only [butsonBlockProd_apply] at hent
    rw [hent, star_one]
  have hsum0 : ∑ j : Fin 3, (φ (hH.entryRoot ⟨1, by decide⟩ j))ᴴ r₀ r₀ = 0 := by
    simpa [Matrix.sum_apply] using congr($hsum_mat r₀ r₀)
  exact sum_three_pow_two_ne_zero hpow hsum0

/-- Domain maximality for Gow-type partial morphisms onto $\mathrm{BH}(m n, 2^b)$: for any odd
prime $p$, $b > 0$, and $m > 0$, no map $\phi : \mu_p \to \mathrm{M}_m(\mathbb{C})$ can send
$F_p \in \mathrm{BH}(p, p)$ to $\mathrm{BH}(p m, 2^b)$, since this yields a $p$-term vanishing
sum in $\mu_{2^b}$. -/
theorem not_exists_partialMorphism_odd_prime_pow_two_extension {p b m : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hb : 0 < b) (hm : 0 < m)
    (φ : rootsOfUnity p ℂ → Matrix (Fin m) (Fin m) ℂ)
    (himg : IsButsonHadamard (2 ^ b) (butsonBlockImage φ (fourierButson p)
      (isButsonHadamard_fourierButson hp.pos))) :
    False := by
  let H := fourierButson p
  have hH : IsButsonHadamard p H := isButsonHadamard_fourierButson hp.pos
  have hrow0 : ∀ j : Fin p, hH.entryRoot ⟨0, hp.pos⟩ j = 1 := fun j ↦
    rootsOfUnity.coe_injective (by simp [H, fourierButson_apply])
  have hsum_mat := butsonBlockProd_row_orth_zero_cancel hm hp.pos hH himg hrow0
    ⟨1, hp.one_lt⟩ (by simp [Fin.ext_iff])
  let r₀ : Fin m := ⟨0, hm⟩
  have hprod : IsButsonHadamard (2 ^ b) (butsonBlockProd φ H hH) :=
    (isButsonHadamard_butsonBlockImage_iff φ H hH).mp himg
  have hpow : ∀ j : Fin p, ((φ (hH.entryRoot ⟨1, hp.one_lt⟩ j))ᴴ r₀ r₀) ^ (2 ^ b) = 1 :=
    fun j ↦ by
      rw [Matrix.conjTranspose_apply, ← star_pow]
      have hent := hprod.entry_pow_eq_one (⟨1, hp.one_lt⟩, r₀) (j, r₀)
      simp only [butsonBlockProd_apply] at hent
      rw [hent, star_one]
  have hsum0 : ∑ j : Fin p, (φ (hH.entryRoot ⟨1, hp.one_lt⟩ j))ᴴ r₀ r₀ = 0 := by
    simpa [Matrix.sum_apply] using congr($hsum_mat r₀ r₀)
  have hmem := rootsOfUnity.mem_vanishingWeightSubmonoid_of_sum_eq_zero
    (pow_pos (by decide : 0 < 2) b).ne' hpow hsum0
  have h2 : 2 ∣ p := (rootsOfUnity.mem_vanishingWeightSubmonoid_prime_pow_iff Nat.prime_two hb).mp
    hmem
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

end PartialDomainMaximality

section SevenSixOptimality

private lemma totient_lcm_seven_six_div : (Nat.lcm 7 6).totient / (6).totient = 6 := by
  have hcop : Nat.Coprime 7 6 := by decide
  rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 7)]
  exact Nat.mul_div_cancel 6 (Nat.totient_pos.mpr (by decide))

/-- Every $(7, 6)$-amiable pair of size $m$ satisfies $6 \mid m$. -/
theorem six_dvd_of_isAmiablePair_seven_six {m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair 7 6 U Z) : 6 ∣ m := by
  rw [← totient_lcm_seven_six_div]
  exact h.totient_lcm_div_totient_dvd (by decide) (by decide)

/-- Every complete morphism $\mathrm{BH}(n, 7) \to \mathrm{BH}(m n, 6)$ satisfies $6 \mid m$. -/
theorem six_dvd_of_completeMorphism_seven_six {m : ℕ} (φ : CompleteMorphism 7 m 6) : 6 ∣ m := by
  rw [← totient_lcm_seven_six_div]
  exact φ.totient_lcm_div_totient_dvd (by decide) (by decide)

/-- Block-size optimality at $(7, 6)$: any positive block size $m > 0$ admitting a complete
morphism $\mathrm{BH}(n, 7) \to \mathrm{BH}(m n, 6)$ satisfies $6 \le m$. -/
theorem le_of_completeMorphism_seven_six {m : ℕ} (hm : 0 < m)
    (h : Nonempty (CompleteMorphism 7 m 6)) : 6 ≤ m := by
  obtain ⟨φ⟩ := h
  exact Nat.le_of_dvd hm (six_dvd_of_completeMorphism_seven_six φ)

end SevenSixOptimality

section CoprimeKronecker

private def leftKroneckerAlgHom (m₁ m₂ : ℕ) :
    Matrix (Fin m₁) (Fin m₁) ℂ →ₐ[ℂ] Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  commutes' c := by
    change (algebraMap ℂ (Matrix (Fin m₁) (Fin m₁) ℂ) c) ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ) =
      algebraMap ℂ (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]

private def rightKroneckerAlgHom (m₁ m₂ : ℕ) :
    Matrix (Fin m₂) (Fin m₂) ℂ →ₐ[ℂ] Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ where
  toFun N := (1 : Matrix (Fin m₁) (Fin m₁) ℂ) ⊗ₖ N
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  commutes' c := by
    change (1 : Matrix (Fin m₁) (Fin m₁) ℂ) ⊗ₖ (algebraMap ℂ (Matrix (Fin m₂) (Fin m₂) ℂ) c) =
      algebraMap ℂ (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]

private lemma commute_aeval_right {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {a b : A} (h : Commute a b) (P : R[X]) : Commute a (Polynomial.aeval b P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_right n).smul_right c

private lemma left_mul_aeval_of_step {A : Type*} [Ring A] [Algebra ℂ A]
    {E M : A} {μ : ℂ} (hstep : E * M = μ • E) (P : ℂ[X]) :
    E * Polynomial.aeval M P = P.eval μ • E := by
  have hpow : ∀ n : ℕ, E * M ^ n = μ ^ n • E := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, hstep, smul_smul, ← pow_succ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, hpow n, smul_smul, Polynomial.eval_monomial]

private lemma aeval_cyclotomic_kronecker_of_coprime {k₁ k₂ m₁ m₂ : ℕ}
    {U₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {U₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂)
    (hU₁ : Polynomial.aeval U₁ (Polynomial.cyclotomic k₁ ℂ) = 0)
    (hU₂ : Polynomial.aeval U₂ (Polynomial.cyclotomic k₂ ℂ) = 0) :
    Polynomial.aeval (U₁ ⊗ₖ U₂) (Polynomial.cyclotomic (k₁ * k₂) ℂ) = 0 := by
  classical
  let A : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ := U₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)
  let B : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ := (1 : Matrix (Fin m₁) (Fin m₁) ℂ) ⊗ₖ U₂
  have hAB : A * B = U₁ ⊗ₖ U₂ := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hBA : B * A = U₁ ⊗ₖ U₂ := by
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
  have hcommAB : Commute A B := hAB.trans hBA.symm
  have hA_cyc : Polynomial.aeval A (Polynomial.cyclotomic k₁ ℂ) = 0 := by
    change Polynomial.aeval (leftKroneckerAlgHom m₁ m₂ U₁) (Polynomial.cyclotomic k₁ ℂ) = 0
    rw [Polynomial.aeval_algHom_apply, hU₁, map_zero]
  have hB_cyc : Polynomial.aeval B (Polynomial.cyclotomic k₂ ℂ) = 0 := by
    change Polynomial.aeval (rightKroneckerAlgHom m₁ m₂ U₂) (Polynomial.cyclotomic k₂ ℂ) = 0
    rw [Polynomial.aeval_algHom_apply, hU₂, map_zero]
  let S₁ : Finset ℂ := primitiveRoots k₁ ℂ
  let S₂ : Finset ℂ := primitiveRoots k₂ ℂ
  have hS₁_ne : S₁.Nonempty := ⟨(((zetaRoot k₁ hk₁ : ℂˣ) : ℂ)),
    (mem_primitiveRoots hk₁).mpr (isPrimitiveRoot_zetaRoot k₁ hk₁)⟩
  have hS₂_ne : S₂.Nonempty := ⟨(((zetaRoot k₂ hk₂ : ℂˣ) : ℂ)),
    (mem_primitiveRoots hk₂).mpr (isPrimitiveRoot_zetaRoot k₂ hk₂)⟩
  let E : ℂ → Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ :=
    fun ξ ↦ Polynomial.aeval A (Lagrange.basis S₁ id ξ)
  let F : ℂ → Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ :=
    fun η ↦ Polynomial.aeval B (Lagrange.basis S₂ id η)
  have hsumE : ∑ ξ ∈ S₁, E ξ = 1 := by
    simp only [E, ← map_sum]
    rw [Lagrange.sum_basis Function.injective_id.injOn hS₁_ne, map_one]
  have hsumF : ∑ η ∈ S₂, F η = 1 := by
    simp only [F, ← map_sum]
    rw [Lagrange.sum_basis Function.injective_id.injOn hS₂_ne, map_one]
  have hmul_cyc₁ : ∀ ξ ∈ S₁,
      (Polynomial.X - Polynomial.C ξ) * Lagrange.basis S₁ id ξ =
        Polynomial.C (∏ ξ' ∈ S₁.erase ξ, (ξ - ξ')⁻¹) * Polynomial.cyclotomic k₁ ℂ := by
    intro ξ hξ
    rw [Lagrange.basis]
    simp_rw [Lagrange.basisDivisor, id_eq]
    rw [Finset.prod_mul_distrib, ← map_prod, mul_left_comm,
      Finset.mul_prod_erase S₁ (fun ξ' ↦ (Polynomial.X - Polynomial.C ξ' : ℂ[X])) hξ,
      ← Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (isPrimitiveRoot_zetaRoot k₁ hk₁)]
  have hmul_cyc₂ : ∀ η ∈ S₂,
      (Polynomial.X - Polynomial.C η) * Lagrange.basis S₂ id η =
        Polynomial.C (∏ η' ∈ S₂.erase η, (η - η')⁻¹) * Polynomial.cyclotomic k₂ ℂ := by
    intro η hη
    rw [Lagrange.basis]
    simp_rw [Lagrange.basisDivisor, id_eq]
    rw [Finset.prod_mul_distrib, ← map_prod, mul_left_comm,
      Finset.mul_prod_erase S₂ (fun η' ↦ (Polynomial.X - Polynomial.C η' : ℂ[X])) hη,
      ← Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (isPrimitiveRoot_zetaRoot k₂ hk₂)]
  have hE_eig : ∀ ξ ∈ S₁, E ξ * A = ξ • E ξ := by
    intro ξ hξ
    have h0 := congrArg (Polynomial.aeval A) ((mul_comm _ _).trans (hmul_cyc₁ ξ hξ))
    rw [map_mul, map_mul, hA_cyc, mul_zero] at h0
    have hsub : E ξ * A - ξ • E ξ = 0 := by
      simpa [E, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        mul_sub, mul_smul_comm, mul_one] using h0
    exact sub_eq_zero.mp hsub
  have hF_eig : ∀ η ∈ S₂, F η * B = η • F η := by
    intro η hη
    have h0 := congrArg (Polynomial.aeval B) ((mul_comm _ _).trans (hmul_cyc₂ η hη))
    rw [map_mul, map_mul, hB_cyc, mul_zero] at h0
    have hsub : F η * B - η • F η = 0 := by
      simpa [F, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        mul_sub, mul_smul_comm, mul_one] using h0
    exact sub_eq_zero.mp hsub
  have hstep : ∀ ξ ∈ S₁, ∀ η ∈ S₂, (E ξ * F η) * (A * B) = (ξ * η) • (E ξ * F η) := by
    intro ξ hξ η hη
    have hFA : F η * A = A * F η := (commute_aeval_right hcommAB (Lagrange.basis S₂ id η)).symm
    calc
      (E ξ * F η) * (A * B) = E ξ * (F η * A) * B := by simp only [mul_assoc]
      _ = (E ξ * A) * (F η * B) := by rw [hFA]; simp only [mul_assoc]
      _ = (ξ • E ξ) * (η • F η) := by rw [hE_eig ξ hξ, hF_eig η hη]
      _ = (ξ * η) • (E ξ * F η) := by rw [smul_mul_smul_comm]
  rw [← hAB]
  calc
    Polynomial.aeval (A * B) (Polynomial.cyclotomic (k₁ * k₂) ℂ)
        = ((∑ ξ ∈ S₁, E ξ) * (∑ η ∈ S₂, F η)) *
            Polynomial.aeval (A * B) (Polynomial.cyclotomic (k₁ * k₂) ℂ) := by
          rw [hsumE, hsumF, one_mul, one_mul]
    _ = ∑ ξ ∈ S₁, ∑ η ∈ S₂,
          (E ξ * F η) * Polynomial.aeval (A * B) (Polynomial.cyclotomic (k₁ * k₂) ℂ) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_mul]
    _ = 0 := by
          refine Finset.sum_eq_zero fun ξ hξ ↦ Finset.sum_eq_zero fun η hη ↦ ?_
          rw [left_mul_aeval_of_step (hstep ξ hξ η hη)]
          have hprim₁ : IsPrimitiveRoot ξ k₁ := (mem_primitiveRoots hk₁).mp hξ
          have hprim₂ : IsPrimitiveRoot η k₂ := (mem_primitiveRoots hk₂).mp hη
          have hord₁ : orderOf ξ = k₁ := hprim₁.eq_orderOf.symm
          have hord₂ : orderOf η = k₂ := hprim₂.eq_orderOf.symm
          have hprim : IsPrimitiveRoot (ξ * η) (k₁ * k₂) := by
            rw [IsPrimitiveRoot.iff_orderOf,
              (Commute.all ξ η).orderOf_mul_eq_mul_orderOf_of_coprime
                (by simpa [hord₁, hord₂] using hcop), hord₁, hord₂]
          have hroot : (Polynomial.cyclotomic (k₁ * k₂) ℂ).eval (ξ * η) = 0 := by
            simpa [Polynomial.IsRoot.def] using hprim.isRoot_cyclotomic (mul_pos hk₁ hk₂)
          rw [hroot, zero_smul]

private lemma kronecker_pow_mul {m₁ m₂ : ℕ}
    (U₁ Z₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (U₂ Z₂ : Matrix (Fin m₂) (Fin m₂) ℂ) (j : ℕ) :
    (U₁ ⊗ₖ U₂) ^ j * (Z₁ ⊗ₖ Z₂) = (U₁ ^ j * Z₁) ⊗ₖ (U₂ ^ j * Z₂) := by
  have hpow : (U₁ ⊗ₖ U₂) ^ j = (U₁ ^ j) ⊗ₖ (U₂ ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
  rw [hpow, ← Matrix.mul_kronecker_mul]

/-- Coprime Kronecker product of flat pairs: if $(U_1, Z_1)$ is $(k_1, t)$-flat on `Fin m₁`,
$(U_2, Z_2)$ is $(k_2, t)$-flat on `Fin m₂`, $k_1, k_2 > 0$, and $\gcd(k_1, k_2) = 1$, then
$(U_1 \otimes U_2, Z_1 \otimes Z_2)$ reindexed onto `Fin (m₁ * m₂)` is $(k_1 k_2, t)$-flat. -/
theorem IsFlatPair.kronecker_of_coprime {k₁ k₂ t m₁ m₂ : ℕ}
    {U₁ Z₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {U₂ Z₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    (h₁ : IsFlatPair k₁ t U₁ Z₁) (h₂ : IsFlatPair k₂ t U₂ Z₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    IsFlatPair (k₁ * k₂) t
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (U₁ ⊗ₖ U₂))
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Z₁ ⊗ₖ Z₂)) := by
  let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ e
  have hU₀_unit : U₁ ⊗ₖ U₂ ∈ Matrix.unitaryGroup (Fin m₁ × Fin m₂) ℂ := by
    have hU₁ : U₁ * U₁ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h₁.mem_unitaryGroup
    have hU₂ : U₂ * U₂ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h₂.mem_unitaryGroup
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hU₁, hU₂, Matrix.one_kronecker_one]
  refine isFlatPair_iff.mpr ⟨?_, ?_, ?_⟩
  · have hU₀_mul : (U₁ ⊗ₖ U₂) * (U₁ ⊗ₖ U₂)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀_unit
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      hU₀_mul, Matrix.submatrix_one_equiv]
  · change Polynomial.aeval (eAlg (U₁ ⊗ₖ U₂)) (Polynomial.cyclotomic (k₁ * k₂) ℂ) = 0
    rw [Polynomial.aeval_algHom_apply,
      aeval_cyclotomic_kronecker_of_coprime hk₁ hk₂ hcop h₁.aeval_cyclotomic h₂.aeval_cyclotomic,
      map_zero]
  · intro j _ r s
    have hpow : (Matrix.reindex e e (U₁ ⊗ₖ U₂)) ^ j * Matrix.reindex e e (Z₁ ⊗ₖ Z₂) =
        Matrix.reindex e e ((U₁ ⊗ₖ U₂) ^ j * (Z₁ ⊗ₖ Z₂)) := by
      change (eAlg (U₁ ⊗ₖ U₂)) ^ j * eAlg (Z₁ ⊗ₖ Z₂) = eAlg ((U₁ ⊗ₖ U₂) ^ j * (Z₁ ⊗ₖ Z₂))
      rw [← map_pow, ← map_mul]
    rw [hpow, Matrix.reindex_apply, Matrix.submatrix_apply, kronecker_pow_mul,
      Matrix.kroneckerMap_apply, mul_pow,
      h₁.pow_mul_entry_pow_eq_one_all hk₁ j _ _,
      h₂.pow_mul_entry_pow_eq_one_all hk₂ j _ _, mul_one]

/-- Coprime Kronecker product of amiable pairs: if $(U_1, Z_1)$ is $(k_1, t)$-amiable on `Fin m₁`,
$(U_2, Z_2)$ is $(k_2, t)$-amiable on `Fin m₂`, $k_1, k_2 > 0$, and $\gcd(k_1, k_2) = 1$, then
$(U_1 \otimes U_2, Z_1 \otimes Z_2)$ reindexed onto `Fin (m₁ * m₂)` is $(k_1 k_2, t)$-amiable.
-/
theorem IsAmiablePair.kronecker_of_coprime {k₁ k₂ t m₁ m₂ : ℕ}
    {U₁ Z₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {U₂ Z₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    (h₁ : IsAmiablePair k₁ t U₁ Z₁) (h₂ : IsAmiablePair k₂ t U₂ Z₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    IsAmiablePair (k₁ * k₂) t
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (U₁ ⊗ₖ U₂))
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Z₁ ⊗ₖ Z₂)) := by
  refine isAmiablePair_iff.mpr
    ⟨h₁.isFlatPair.kronecker_of_coprime h₂.isFlatPair hk₁ hk₂ hcop, ?_⟩
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂))
  have hZ₀ : (Z₁ ⊗ₖ Z₂) * (Z₁ ⊗ₖ Z₂)ᴴ = ((m₁ * m₂ : ℕ) : ℂ) • 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h₁.mul_conjTranspose_Z,
      h₂.mul_conjTranspose_Z, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, Nat.cast_mul]
  rw [Matrix.conjTranspose_reindex]
  change eAlg (Z₁ ⊗ₖ Z₂) * eAlg (Z₁ ⊗ₖ Z₂)ᴴ = ((m₁ * m₂ : ℕ) : ℂ) • 1
  rw [← map_mul, hZ₀, map_smul, map_one]

/-- Bundled coprime Kronecker product of a $(k_1, t)$-amiable pair of size $m_1$ and a
$(k_2, t)$-amiable pair of size $m_2$ when $k_1, k_2 > 0$ and $\gcd(k_1, k_2) = 1$. -/
noncomputable def AmiablePair.kroneckerOfCoprime {m₁ m₂ k₁ k₂ t : ℕ}
    (P₁ : AmiablePair m₁ k₁ t) (P₂ : AmiablePair m₂ k₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    AmiablePair (m₁ * m₂) (k₁ * k₂) t :=
  AmiablePair.ofIsAmiablePair _ _
    (P₁.isAmiablePair.kronecker_of_coprime P₂.isAmiablePair hk₁ hk₂ hcop)

lemma AmiablePair.kroneckerOfCoprime_def {m₁ m₂ k₁ k₂ t : ℕ}
    (P₁ : AmiablePair m₁ k₁ t) (P₂ : AmiablePair m₂ k₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    P₁.kroneckerOfCoprime P₂ hk₁ hk₂ hcop =
      AmiablePair.ofIsAmiablePair _ _
        (P₁.isAmiablePair.kronecker_of_coprime P₂.isAmiablePair hk₁ hk₂ hcop) := (rfl)

@[simp, grind =]
theorem AmiablePair.kroneckerOfCoprime_U {m₁ m₂ k₁ k₂ t : ℕ}
    (P₁ : AmiablePair m₁ k₁ t) (P₂ : AmiablePair m₂ k₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    (P₁.kroneckerOfCoprime P₂ hk₁ hk₂ hcop).U =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (P₁.U ⊗ₖ P₂.U) :=
  AmiablePair.ofIsAmiablePair_U _ _ _

@[simp, grind =]
theorem AmiablePair.kroneckerOfCoprime_Z {m₁ m₂ k₁ k₂ t : ℕ}
    (P₁ : AmiablePair m₁ k₁ t) (P₂ : AmiablePair m₂ k₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hcop : k₁.Coprime k₂) :
    (P₁.kroneckerOfCoprime P₂ hk₁ hk₂ hcop).Z =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (P₁.Z ⊗ₖ P₂.Z) :=
  AmiablePair.ofIsAmiablePair_Z _ _ _

/-- Coprime Kronecker product of complete morphisms: given complete morphisms
$\mathrm{BH}(n, k_1) \to \mathrm{BH}(m_1 n, t)$ and $\mathrm{BH}(n, k_2) \to \mathrm{BH}(m_2 n, t)$
with $k_1, k_2, m_1, m_2, t > 0$ and $\gcd(k_1, k_2) = 1$, constructs a complete morphism
$\mathrm{BH}(n, k_1 k_2) \to \mathrm{BH}(m_1 m_2 n, t)$. -/
noncomputable def CompleteMorphism.kroneckerOfCoprime {k₁ k₂ m₁ m₂ t : ℕ}
    (φ₁ : CompleteMorphism k₁ m₁ t) (φ₂ : CompleteMorphism k₂ m₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 < t)
    (hcop : k₁.Coprime k₂) :
    CompleteMorphism (k₁ * k₂) (m₁ * m₂) t :=
  (completeMorphismEquivAmiablePair (mul_pos hk₁ hk₂) (mul_pos hm₁ hm₂) ht).symm
    ((completeMorphismEquivAmiablePair hk₁ hm₁ ht φ₁).kroneckerOfCoprime
      (completeMorphismEquivAmiablePair hk₂ hm₂ ht φ₂) hk₁ hk₂ hcop)

lemma CompleteMorphism.kroneckerOfCoprime_def {k₁ k₂ m₁ m₂ t : ℕ}
    (φ₁ : CompleteMorphism k₁ m₁ t) (φ₂ : CompleteMorphism k₂ m₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 < t)
    (hcop : k₁.Coprime k₂) :
    φ₁.kroneckerOfCoprime φ₂ hk₁ hk₂ hm₁ hm₂ ht hcop =
      (completeMorphismEquivAmiablePair (mul_pos hk₁ hk₂) (mul_pos hm₁ hm₂) ht).symm
        ((completeMorphismEquivAmiablePair hk₁ hm₁ ht φ₁).kroneckerOfCoprime
          (completeMorphismEquivAmiablePair hk₂ hm₂ ht φ₂) hk₁ hk₂ hcop) := (rfl)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_kroneckerOfCoprime {k₁ k₂ m₁ m₂ t : ℕ}
    (φ₁ : CompleteMorphism k₁ m₁ t) (φ₂ : CompleteMorphism k₂ m₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 < t)
    (hcop : k₁.Coprime k₂) (hkm : 0 < k₁ * k₂) (hmm : 0 < m₁ * m₂) (ht' : 0 < t) :
    completeMorphismEquivAmiablePair hkm hmm ht'
        (φ₁.kroneckerOfCoprime φ₂ hk₁ hk₂ hm₁ hm₂ ht hcop) =
      (completeMorphismEquivAmiablePair hk₁ hm₁ ht φ₁).kroneckerOfCoprime
        (completeMorphismEquivAmiablePair hk₂ hm₂ ht φ₂) hk₁ hk₂ hcop := by
  rw [CompleteMorphism.kroneckerOfCoprime_def]
  exact (completeMorphismEquivAmiablePair hkm hmm ht').apply_symm_apply _

@[simp, grind =]
theorem CompleteMorphism.kroneckerOfCoprime_zetaRoot_pow {k₁ k₂ m₁ m₂ t : ℕ}
    (φ₁ : CompleteMorphism k₁ m₁ t) (φ₂ : CompleteMorphism k₂ m₂ t)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 < t)
    (hcop : k₁.Coprime k₂) (hkm : 0 < k₁ * k₂) (j : ℕ) :
    (φ₁.kroneckerOfCoprime φ₂ hk₁ hk₂ hm₁ hm₂ ht hcop) (zetaRoot (k₁ * k₂) hkm ^ j) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (φ₁ (zetaRoot k₁ hk₁ ^ j) ⊗ₖ φ₂ (zetaRoot k₂ hk₂ ^ j)) := by
  let P₁ := completeMorphismEquivAmiablePair hk₁ hm₁ ht φ₁
  let P₂ := completeMorphismEquivAmiablePair hk₂ hm₂ ht φ₂
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂))
  have h1 : P₁.U ^ j * P₁.Z = φ₁ (zetaRoot k₁ hk₁ ^ j) := by
    rw [← completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow hk₁ hm₁ ht P₁ j,
      (completeMorphismEquivAmiablePair hk₁ hm₁ ht).symm_apply_apply]
  have h2 : P₂.U ^ j * P₂.Z = φ₂ (zetaRoot k₂ hk₂ ^ j) := by
    rw [← completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow hk₂ hm₂ ht P₂ j,
      (completeMorphismEquivAmiablePair hk₂ hm₂ ht).symm_apply_apply]
  rw [CompleteMorphism.kroneckerOfCoprime_def,
    completeMorphismEquivAmiablePair_symm_apply_zetaRoot_pow (mul_pos hk₁ hk₂)
      (mul_pos hm₁ hm₂) ht _ j,
    AmiablePair.kroneckerOfCoprime_U, AmiablePair.kroneckerOfCoprime_Z]
  change (eAlg (P₁.U ⊗ₖ P₂.U)) ^ j * eAlg (P₁.Z ⊗ₖ P₂.Z) =
    eAlg (φ₁ (zetaRoot k₁ hk₁ ^ j) ⊗ₖ φ₂ (zetaRoot k₂ hk₂ ^ j))
  rw [← map_pow, ← map_mul, kronecker_pow_mul, h1, h2]

end CoprimeKronecker

section PrimeDivisorReduction

/-- Prime-divisor reduction for complete morphisms: for $k, t > 0$, a complete morphism
$\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ exists for some $m > 0$ if and only if, for every prime
$p \mid k$ with $p \nmid t$, a complete morphism
$\mathrm{BH}(n, p) \to \mathrm{BH}(m_p n, t)$ exists for some $m_p > 0$. -/
theorem exists_completeMorphism_iff_forall_prime_dvd {k t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    (∃ m > 0, Nonempty (CompleteMorphism k m t)) ↔
      ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ t →
        ∃ mp > 0, Nonempty (CompleteMorphism p mp t) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, ⟨φ⟩⟩ p _ hpk _
    exact ⟨m * 1, by simpa using hm, ⟨(CompleteMorphism.ofDvd hpk).comp φ⟩⟩
  · intro hprimes
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hrad : UniqueFactorizationMonoid.radical k ∣ t
      · obtain ⟨m, hm, U, Z, hpair, _⟩ :=
          exists_isAmiablePair_isGeneralizedPermutation_of_radical_dvd hk ht hrad
        exact ⟨m, hm,
          ⟨(completeMorphismEquivAmiablePair hk hm ht).symm
            (AmiablePair.ofIsAmiablePair U Z hpair)⟩⟩
      · have hnot_sub : ¬ k.primeFactors ⊆ t.primeFactors := by
          rwa [← Nat.radical_dvd_iff ht.ne']
        obtain ⟨p, hpk_mem, hpt_not⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.mp hpk_mem
        have hpt : ¬ p ∣ t := fun hd ↦
          hpt_not (Nat.mem_primeFactors.mpr ⟨hp, hd, ht.ne'⟩)
        obtain ⟨a, k', hpk', heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
        have hk'_pos : 0 < k' := by
          rcases Nat.eq_zero_or_pos k' with rfl | hpos
          · simp at heq; omega
          · exact hpos
        have ha_pos : 0 < a := by
          rcases Nat.eq_zero_or_pos a with rfl | hpos
          · simp only [pow_zero, one_mul] at heq
            exact absurd (heq ▸ hpk) hpk'
          · exact hpos
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
        have hk'_lt : k' < k := by
          calc
            k' = 1 * k' := (one_mul k').symm
            _ < p ^ a * k' := Nat.mul_lt_mul_of_pos_right hpa_gt1 hk'_pos
            _ = k := heq.symm
        obtain ⟨mp, hmp, ⟨φp⟩⟩ := hprimes p hp hpk hpt
        let φpa₀ : CompleteMorphism (p ^ a) (p ^ (a - 1)) p := by
          simpa only [pow_one] using primePowCompleteMorphism hp Nat.one_pos ha_pos
        let φpa : CompleteMorphism (p ^ a) (mp * p ^ (a - 1)) t := φpa₀.comp φp
        have hpa_m_pos : 0 < mp * p ^ (a - 1) := mul_pos hmp (pow_pos hp.pos _)
        have hprimes' : ∀ q : ℕ, q.Prime → q ∣ k' → ¬ q ∣ t →
            ∃ mq > 0, Nonempty (CompleteMorphism q mq t) := fun q hq hqk' hqt ↦
          hprimes q hq (hqk'.trans ⟨p ^ a, by rw [heq, mul_comm]⟩) hqt
        obtain ⟨mk', hmk', ⟨φk'⟩⟩ := ih k' hk'_lt hk'_pos hprimes'
        have hcop : (p ^ a).Coprime k' := (hp.coprime_iff_not_dvd.mpr hpk').pow_left a
        let φk : CompleteMorphism k ((mp * p ^ (a - 1)) * mk') t := by
          rw [heq]
          exact φpa.kroneckerOfCoprime φk' (pow_pos hp.pos a) hk'_pos
            hpa_m_pos hmk' ht hcop
        exact ⟨(mp * p ^ (a - 1)) * mk', mul_pos hpa_m_pos hmk', ⟨φk⟩⟩

/-- For any positive integer $k > 0$ whose prime divisors all belong to $\{2, 3, 7\}$, there exists
a complete morphism $\mathrm{BH}(n, k) \to \mathrm{BH}(m n, 6)$ for some $m > 0$. -/
theorem exists_completeMorphism_six_of_prime_dvd_mem {k : ℕ} (hk : 0 < k)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k → p ∈ ({2, 3, 7} : Set ℕ)) :
    ∃ m > 0, Nonempty (CompleteMorphism k m 6) := by
  refine (exists_completeMorphism_iff_forall_prime_dvd hk (by decide : 0 < 6)).mpr ?_
  intro p hp hpk hp6
  rcases hprimes p hp hpk with rfl | rfl | rfl
  · exact absurd (by decide : 2 ∣ 6) hp6
  · exact absurd (by decide : 3 ∣ 6) hp6
  · exact ⟨6, by decide, ⟨eganOCathainCompleteMorphism1⟩⟩

/-- **Remark 3.5 (`\label{rem:cost}`)**: for a prime `p` and `t > 0` with `p ∤ t`, every
`(p, t)`-amiable pair of size `m` satisfies `(p - 1) ∣ m`. -/
theorem IsAmiablePair.prime_pred_dvd {p t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair p t U Z) (hp : p.Prime) (ht : 0 < t) (hpt : ¬ p ∣ t) :
    p - 1 ∣ m := by
  have hcop : p.Coprime t := hp.coprime_iff_not_dvd.mpr hpt
  have hdiv : (Nat.lcm p t).totient / t.totient = p - 1 := by
    rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.totient_prime hp]
    exact Nat.mul_div_cancel (p - 1) (Nat.totient_pos.mpr ht)
  rw [← hdiv]
  exact h.totient_lcm_div_totient_dvd hp.pos ht

/-- **Remark 3.5 (`\label{rem:cost}`)**: for a prime `p` and `t > 0` with `p ∤ t`, every complete
morphism $\mathrm{BH}(n, p) \to \mathrm{BH}(m n, t)$ satisfies `(p - 1) ∣ m`. -/
theorem CompleteMorphism.prime_pred_dvd {p m t : ℕ} (φ : CompleteMorphism p m t)
    (hp : p.Prime) (ht : 0 < t) (hpt : ¬ p ∣ t) :
    p - 1 ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  · exact (completeMorphismEquivAmiablePair hp.pos hm ht φ).isAmiablePair.prime_pred_dvd hp ht hpt

end PrimeDivisorReduction

end Papers.arxiv_2610_28394
