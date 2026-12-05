module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Tan, Ying Zhang, "Fuglede's Conjecture
   for Cyclic Groups of Square-free Order", arXiv:2610.02218, https://arxiv.org/abs/2610.02218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02218.PrimeElimination

import Mathlib.Data.Nat.Squarefree

/-!
# Spectral Transversal Theorem and Parity Projection for Square-Free Cyclic Groups

This module proves under standard Lean axioms that every nonempty spectral subset
$A \subseteq \mathbb{Z}/N\mathbb{Z}$ of square-free order $N$ has cardinality $m = |A|$ dividing
$N$ and maps bijectively onto $\mathbb{Z}/m\mathbb{Z}$ under reduction modulo $m$. It also
establishes the parity projection lemma on $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
single-step odd prime quotient elimination on $\mathbb{Z}/N\mathbb{Z}$, and a non-degenerate
intended-domain witness for prime-coordinate elimination on
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2610_02218.injOn_fst_of_isProdSpectralPair_zmod_two`,
  `Papers.arxiv_2610_02218.bijOn_fst_of_isProdSpectralPair_zmod_two`: parity projection
  injectivity and bijectivity onto $\mathbb{Z}/m\mathbb{Z}$ for an odd-cardinality product
  spectral pair in $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.
* `Papers.arxiv_2610_02218.cyclic_odd_prime_elimination_mul`,
  `Papers.arxiv_2610_02218.cyclic_odd_prime_elimination`: single-step elimination of an odd
  prime factor $P \mid N$ with $P \nmid |A|$ from a spectral set
  $A \subseteq \mathbb{Z}/N\mathbb{Z}$ (with $N$ square-free), preserving cardinality and cyclic
  spectrality under the natural quotient $\mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}/(N/P)\mathbb{Z}$.
* `Papers.arxiv_2610_02218.spectral_imp_dvd_and_bijOn_castHom`,
  `Papers.arxiv_2610_02218.card_dvd_of_isCyclicSpectral`: if $N$ is square-free and
  $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is spectral of cardinality $m$, then $m \mid N$ and
  reduction modulo $m$ maps $A$ bijectively onto $\mathbb{Z}/m\mathbb{Z}$.
* `Papers.arxiv_2610_02218.witnessProductSet`,
  `Papers.arxiv_2610_02218.witnessProductSpectrum`,
  `Papers.arxiv_2610_02218.isProdSpectralPair_witnessProduct`,
  `Papers.arxiv_2610_02218.prime_coordinate_elimination_witnessProduct`,
  `Papers.arxiv_2610_02218.exists_nondegenerate_prime_coordinate_elimination`: explicit
  $2$-point product spectral pair $A_0 = \{(0, 0), (1, 1)\}$, $\Lambda_0 = \{(0, 0), (1, 0)\}$ in
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ verifying prime-coordinate elimination
  on a non-degenerate intended-domain example.

## Source correspondence

* `Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`,
  Section 3:
  * `\label{prop:spectral-transversal}` ->
    `Papers.arxiv_2610_02218.spectral_imp_dvd_and_bijOn_castHom`,
    `Papers.arxiv_2610_02218.injOn_fst_of_isProdSpectralPair_zmod_two`,
    `Papers.arxiv_2610_02218.cyclic_odd_prime_elimination`.
* Section 2: non-degenerate intended-domain witness
  `Papers.arxiv_2610_02218.witnessProductSet`,
  `Papers.arxiv_2610_02218.witnessProductSpectrum`,
  `Papers.arxiv_2610_02218.isProdSpectralPair_witnessProduct`,
  `Papers.arxiv_2610_02218.prime_coordinate_elimination_witnessProduct`,
  `Papers.arxiv_2610_02218.exists_nondegenerate_prime_coordinate_elimination`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2610_02218

/-! ### 1. Parity projection lemma on $\mathbb{Z}_m \times \mathbb{Z}_2$ -/

section ParityProjection

private lemma zmod_two_sub_eq_one_of_ne {x y : ZMod 2} (hne : x ≠ y) : x - y = 1 := by
  revert x y hne
  decide

private lemma zmod_two_ne_zero_iff_eq_one {j : ZMod 2} : j ≠ 0 ↔ j = 1 := by
  revert j
  decide

private lemma stdAddChar_zmod_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  rw [stdAddChar_zmod_two]
  norm_num [show (1 : ZMod 2).val = 1 from rfl]

/-- Parity projection injectivity: if $(A', \Lambda')$ is a product spectral pair in
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($m \ne 0$) and $|A'|$ is odd, then the
first-coordinate projection `Prod.fst` is injective on $A'$. -/
theorem injOn_fst_of_isProdSpectralPair_zmod_two {m : ℕ} [NeZero m]
    {A' Λ' : Finset (ZMod m × ZMod 2)} (hm_odd : ¬ 2 ∣ A'.card)
    (hpair : IsProdSpectralPair A' Λ') :
    Set.InjOn Prod.fst (A' : Set (ZMod m × ZMod 2)) := by
  intro a₁ ha₁ a₂ ha₂ hfst
  by_contra hne
  have h2ne : a₁.2 ≠ a₂.2 := fun h2 ↦ hne (Prod.ext hfst h2)
  have h2diff : a₁.2 - a₂.2 = 1 := zmod_two_sub_eq_one_of_ne h2ne
  have ha_ne : (⟨a₁, ha₁⟩ : A') ≠ ⟨a₂, ha₂⟩ := fun h ↦ hne (Subtype.ext_iff.mp h)
  have hrow : (prodCharMatrix A' Λ' * (prodCharMatrix A' Λ')ᴴ) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ = 0 := by
    rw [hpair.2.2.1, Matrix.smul_apply, Matrix.one_apply_ne ha_ne, smul_zero]
  rw [prodCharMatrix_mul_conjTranspose_apply] at hrow
  have h1diff : a₁.1 - a₂.1 = 0 := sub_eq_zero.mpr hfst
  have hsum_eq : (∑ l : Λ', ZMod.stdAddChar l.1.2) = 0 := by
    refine Eq.trans ?_ hrow
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h1diff, zero_mul, AddChar.map_zero_eq_one, one_mul, h2diff, one_mul]
  let Λ'₀ : Finset (ZMod m × ZMod 2) := Λ'.filter fun l ↦ l.2 = 0
  let Λ'₁ : Finset (ZMod m × ZMod 2) := Λ'.filter fun l ↦ l.2 = 1
  have hfilt_eq : (Λ'.filter fun l ↦ l.2 ≠ 0) = Λ'₁ := by
    ext l
    simp [Λ'₁, zmod_two_ne_zero_iff_eq_one]
  have hsplit_sum :
      (∑ l : Λ', ZMod.stdAddChar l.1.2) = (Λ'₀.card : ℂ) - (Λ'₁.card : ℂ) := by
    rw [Finset.sum_coe_sort Λ' (fun l ↦ ZMod.stdAddChar l.2)]
    rw [← Finset.sum_filter_add_sum_filter_not Λ' (fun l ↦ l.2 = 0)
      (fun l ↦ ZMod.stdAddChar l.2)]
    rw [hfilt_eq]
    have hsum0 : ∑ l ∈ Λ'₀, ZMod.stdAddChar l.2 = (Λ'₀.card : ℂ) := by
      have hconst : ∑ l ∈ Λ'₀, ZMod.stdAddChar l.2 = ∑ _l ∈ Λ'₀, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [(Finset.mem_filter.mp hl).2, AddChar.map_zero_eq_one]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum1 : ∑ l ∈ Λ'₁, ZMod.stdAddChar l.2 = -(Λ'₁.card : ℂ) := by
      have hconst : ∑ l ∈ Λ'₁, ZMod.stdAddChar l.2 = ∑ _l ∈ Λ'₁, (-1 : ℂ) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [(Finset.mem_filter.mp hl).2, stdAddChar_zmod_two_one]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hsum0, hsum1, sub_eq_add_neg]
  have hcard_eq_C : (Λ'₀.card : ℂ) = (Λ'₁.card : ℂ) := by
    rw [hsplit_sum] at hsum_eq
    exact sub_eq_zero.mp hsum_eq
  have hcard_eq : Λ'₀.card = Λ'₁.card := Nat.cast_inj.mp hcard_eq_C
  have hcard_split : Λ'.card = Λ'₀.card + Λ'₁.card := by
    rw [← hfilt_eq]
    exact (Finset.card_filter_add_card_filter_not (s := Λ')
      (fun l : ZMod m × ZMod 2 ↦ l.2 = 0)).symm
  have hdvd : 2 ∣ A'.card := by
    refine ⟨Λ'₀.card, ?_⟩
    rw [hpair.2.1, hcard_split, hcard_eq, two_mul]
  exact hm_odd hdvd

/-- When $(A', \Lambda')$ is an $m$-point product spectral pair in
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with $m$ odd ($m \ne 0$), `Prod.fst` maps
$A'$ bijectively onto $\mathbb{Z}/m\mathbb{Z}$. -/
theorem bijOn_fst_of_isProdSpectralPair_zmod_two {m : ℕ} [NeZero m]
    {A' Λ' : Finset (ZMod m × ZMod 2)} (hcard : A'.card = m) (hm_odd : ¬ 2 ∣ m)
    (hpair : IsProdSpectralPair A' Λ') :
    Set.BijOn Prod.fst (A' : Set (ZMod m × ZMod 2)) Set.univ := by
  have hm_odd' : ¬ 2 ∣ A'.card := by rwa [hcard]
  have hinj := injOn_fst_of_isProdSpectralPair_zmod_two hm_odd' hpair
  have himg : A'.image Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card]
  refine ⟨Set.mapsTo_univ _ _, hinj, fun x _ ↦ ?_⟩
  have hx : x ∈ A'.image Prod.fst := by
    rw [himg]
    exact Finset.mem_univ x
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩

end ParityProjection

/-! ### 2. Single-step odd prime quotient elimination on $\mathbb{Z}_N$ -/

section OddPrimeQuotientStep

private lemma stdAddChar_ringEquivCongr {N M : ℕ} [NeZero N] [NeZero M] (hNM : N = M)
    (x : ZMod N) :
    ZMod.stdAddChar (ZMod.ringEquivCongr hNM x) = ZMod.stdAddChar x := by
  rw [stdAddChar_eq_zeta_pow, stdAddChar_eq_zeta_pow, ZMod.ringEquivCongr_val]
  exact congrArg (fun d ↦ zeta d ^ x.val) hNM.symm

private lemma isCyclicSpectralPair_ringEquivCongr {N M : ℕ} [NeZero N] [NeZero M] (hNM : N = M)
    {A Λ : Finset (ZMod N)} (h : IsCyclicSpectralPair A Λ) :
    IsCyclicSpectralPair (A.image (ZMod.ringEquivCongr hNM))
      (Λ.image (ZMod.ringEquivCongr hNM)) := by
  let e := ZMod.ringEquivCongr hNM
  rw [isCyclicSpectralPair_iff_mul_conjTranspose] at h ⊢
  rcases h with ⟨hA, hcard, hFF⟩
  refine ⟨hA.image e, ?_, Matrix.ext fun a₁ a₂ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ e.injective,
      Finset.card_image_of_injective _ e.injective, hcard]
  · rcases Finset.mem_image.mp a₁.2 with ⟨x₁, hx₁, hx₁_eq⟩
    rcases Finset.mem_image.mp a₂.2 with ⟨x₂, hx₂, hx₂_eq⟩
    rw [cyclicCharMatrix_mul_conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.card_image_of_injective _ e.injective]
    have hsum : (∑ l : ↥(Λ.image e), ZMod.stdAddChar ((a₁.1 - a₂.1) * l.1)) =
        ∑ l : Λ, ZMod.stdAddChar ((x₁ - x₂) * l.1) := by
      let eqv : Λ ≃ ↥(Λ.image e) := Equiv.ofBijective
        (fun l ↦ ⟨e l.1, Finset.mem_image_of_mem e l.2⟩)
        ⟨fun l₁ l₂ hl ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp hl)),
          fun ⟨y, hy⟩ ↦ by
            rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
            exact ⟨⟨l, hl⟩, rfl⟩⟩
      symm
      refine Fintype.sum_equiv eqv _ _ fun l ↦ ?_
      change ZMod.stdAddChar ((x₁ - x₂) * l.1) = ZMod.stdAddChar ((a₁.1 - a₂.1) * e l.1)
      rw [← hx₁_eq, ← hx₂_eq, ← map_sub, ← map_mul, stdAddChar_ringEquivCongr]
    rw [hsum]
    have hrow := congrFun (congrFun hFF ⟨x₁, hx₁⟩) ⟨x₂, hx₂⟩
    rw [cyclicCharMatrix_mul_conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at hrow
    rw [hrow]
    have heq_iff : a₁ = a₂ ↔ (⟨x₁, hx₁⟩ : A) = ⟨x₂, hx₂⟩ := by
      rw [Subtype.ext_iff, Subtype.ext_iff, ← hx₁_eq, ← hx₂_eq, e.injective.eq_iff]
    by_cases h12 : a₁ = a₂
    · have hx12 : (⟨x₁, hx₁⟩ : A) = ⟨x₂, hx₂⟩ := heq_iff.mp h12
      simp [h12, hx12]
    · have hx12 : (⟨x₁, hx₁⟩ : A) ≠ ⟨x₂, hx₂⟩ := fun hx ↦ h12 (heq_iff.mpr hx)
      simp [h12, hx12]

private lemma castHom_comp_ringEquivCongr {N n P : ℕ} (hNn : N = n * P) (hnN : n ∣ N)
    (a : ZMod N) :
    ZMod.castHom (dvd_mul_right n P) (ZMod n) (ZMod.ringEquivCongr hNn a) =
      ZMod.castHom hnN (ZMod n) a := by
  have hhom : (ZMod.castHom (dvd_mul_right n P) (ZMod n)).comp
      (ZMod.ringEquivCongr hNn).toRingHom = ZMod.castHom hnN (ZMod n) :=
    RingHom.ext_zmod _ _
  exact RingHom.congr_fun hhom a

/-- Single-step odd prime quotient elimination on $\mathbb{Z}/(n P)\mathbb{Z}$: if $n \ge 1$ and
$P$ is an odd prime with $P \nmid n$, and $A \subseteq \mathbb{Z}/(n P)\mathbb{Z}$ is spectral with
$P \nmid |A|$, then reduction modulo $n$ is injective on $A$ and maps $A$ to a spectral subset of
$\mathbb{Z}/n\mathbb{Z}$ of the same cardinality $|A|$. -/
theorem cyclic_odd_prime_elimination_mul {n P : ℕ} [NeZero n] [NeZero P]
    (hP : Nat.Prime P) (hPodd : P ≠ 2) (hndvd : ¬ P ∣ n)
    {A : Finset (ZMod (n * P))} (hPA : ¬ P ∣ A.card) (hspec : IsCyclicSpectral A) :
    Set.InjOn (ZMod.castHom (dvd_mul_right n P) (ZMod n)) (A : Set (ZMod (n * P))) ∧
      (A.image (ZMod.castHom (dvd_mul_right n P) (ZMod n))).card = A.card ∧
      IsCyclicSpectral (A.image (ZMod.castHom (dvd_mul_right n P) (ZMod n))) := by
  have hcop : Nat.Coprime n P := (hP.coprime_iff_not_dvd.mpr hndvd).symm
  rcases hspec with ⟨Λ, hpair⟩
  have hprod : IsProdSpectralPair (A.image (crtSpatialEquiv hcop))
      (Λ.image (crtFreqEquiv hcop)) :=
    (isCyclicSpectralPair_iff_isProdSpectralPair_crt hcop A Λ).mp hpair
  have hcard_crt : (A.image (crtSpatialEquiv hcop)).card = A.card :=
    Finset.card_image_of_injective A (crtSpatialEquiv hcop).injective
  have hPA' : ¬ P ∣ (A.image (crtSpatialEquiv hcop)).card := by rwa [hcard_crt]
  obtain ⟨hinjA', _, hspec'⟩ := prime_coordinate_elimination hP hPodd hndvd hPA' hprod
  have himg : (A.image (crtSpatialEquiv hcop)).image Prod.fst =
      A.image (ZMod.castHom (dvd_mul_right n P) (ZMod n)) := by
    rw [Finset.image_image]
    congr 1
    funext a
    exact fst_crtSpatialEquiv hcop a
  have hinj : Set.InjOn (ZMod.castHom (dvd_mul_right n P) (ZMod n)) (A : Set (ZMod (n * P))) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hmem₁ : crtSpatialEquiv hcop a₁ ∈ A.image (crtSpatialEquiv hcop) :=
      Finset.mem_image_of_mem _ ha₁
    have hmem₂ : crtSpatialEquiv hcop a₂ ∈ A.image (crtSpatialEquiv hcop) :=
      Finset.mem_image_of_mem _ ha₂
    have hfst : (crtSpatialEquiv hcop a₁).1 = (crtSpatialEquiv hcop a₂).1 := by
      simpa [fst_crtSpatialEquiv] using heq
    exact (crtSpatialEquiv hcop).injective (hinjA' hmem₁ hmem₂ hfst)
  refine ⟨hinj, Finset.card_image_of_injOn hinj, ?_⟩
  rw [← himg]
  exact ⟨(Λ.image (crtFreqEquiv hcop)).image Prod.fst, hspec'⟩

/-- Single-step odd prime quotient elimination on $\mathbb{Z}/N\mathbb{Z}$: if $N$ is
square-free, $P \mid N$ is an odd prime with $P \nmid |A|$, and $A \subseteq \mathbb{Z}/N\mathbb{Z}$
is spectral, then reduction modulo $N/P$ is injective on $A$ and maps $A$ to a spectral subset of
$\mathbb{Z}/(N/P)\mathbb{Z}$ of the same cardinality $|A|$. -/
theorem cyclic_odd_prime_elimination {N P : ℕ} [NeZero N] (hsq : Squarefree N)
    (hP : Nat.Prime P) (hPodd : P ≠ 2) (hPN : P ∣ N) [NeZero (N / P)]
    {A : Finset (ZMod N)} (hPA : ¬ P ∣ A.card) (hspec : IsCyclicSpectral A) :
    Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hPN) (ZMod (N / P))) (A : Set (ZMod N)) ∧
      (A.image (ZMod.castHom (Nat.div_dvd_of_dvd hPN) (ZMod (N / P)))).card = A.card ∧
      IsCyclicSpectral (A.image (ZMod.castHom (Nat.div_dvd_of_dvd hPN) (ZMod (N / P)))) := by
  have hNn : N = (N / P) * P := (Nat.div_mul_cancel hPN).symm
  have : NeZero P := ⟨hP.ne_zero⟩
  have hsq_mul : Squarefree ((N / P) * P) := hNn ▸ hsq
  have hcop : Nat.Coprime (N / P) P := Nat.coprime_of_squarefree_mul hsq_mul
  have hndvd : ¬ P ∣ N / P := hP.coprime_iff_not_dvd.mp hcop.symm
  let e : ZMod N ≃+* ZMod ((N / P) * P) := ZMod.ringEquivCongr hNn
  rcases hspec with ⟨Λ, hpair⟩
  have hspec_mul : IsCyclicSpectral (A.image e) :=
    ⟨Λ.image e, isCyclicSpectralPair_ringEquivCongr hNn hpair⟩
  have hcard_mul : (A.image e).card = A.card := Finset.card_image_of_injective A e.injective
  have hPA_mul : ¬ P ∣ (A.image e).card := by rwa [hcard_mul]
  obtain ⟨hinj_mul, _, hspec_img⟩ :=
    cyclic_odd_prime_elimination_mul hP hPodd hndvd hPA_mul hspec_mul
  have himg : (A.image e).image (ZMod.castHom (dvd_mul_right (N / P) P) (ZMod (N / P))) =
      A.image (ZMod.castHom (Nat.div_dvd_of_dvd hPN) (ZMod (N / P))) := by
    rw [Finset.image_image]
    congr 1
    funext a
    exact castHom_comp_ringEquivCongr hNn (Nat.div_dvd_of_dvd hPN) a
  have hinj :
      Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hPN) (ZMod (N / P))) (A : Set (ZMod N)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hmem₁ : e a₁ ∈ A.image e := Finset.mem_image_of_mem e ha₁
    have hmem₂ : e a₂ ∈ A.image e := Finset.mem_image_of_mem e ha₂
    have heq' : ZMod.castHom (dvd_mul_right (N / P) P) (ZMod (N / P)) (e a₁) =
        ZMod.castHom (dvd_mul_right (N / P) P) (ZMod (N / P)) (e a₂) := by
      rw [castHom_comp_ringEquivCongr hNn (Nat.div_dvd_of_dvd hPN) a₁,
        castHom_comp_ringEquivCongr hNn (Nat.div_dvd_of_dvd hPN) a₂]
      exact heq
    exact e.injective (hinj_mul hmem₁ hmem₂ heq')
  refine ⟨hinj, Finset.card_image_of_injOn hinj, ?_⟩
  rwa [← himg]

end OddPrimeQuotientStep

/-! ### 3. Spectral sets are transversals -/

section SpectralTransversal

private lemma dvd_of_squarefree_of_prime_dvd {N m : ℕ} (hN0 : N ≠ 0) (hm0 : m ≠ 0)
    (hsq : Squarefree N) (hp : ∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ m) : N ∣ m := by
  rw [← Nat.factorization_le_iff_dvd hN0 hm0]
  intro p
  by_cases hfp : N.factorization p = 0
  · simp [hfp]
  · have hmem : p ∈ N.primeFactors := Finsupp.mem_support_iff.mpr hfp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hmem
    have hpm : p ∣ m := hp p hp_prime hpN
    have hle1 : N.factorization p ≤ 1 := hsq.natFactorization_le_one p
    have hge1 : 1 ≤ m.factorization p := hp_prime.factorization_pos_of_dvd hm0 hpm
    exact hle1.trans hge1

private lemma bijOn_castHom_of_card_eq {N m : ℕ} [NeZero N] (hmN : m ∣ N)
    {A : Finset (ZMod N)} (hcard : A.card = m)
    (hinj : Set.InjOn (ZMod.castHom hmN (ZMod m)) (A : Set (ZMod N))) :
    Set.BijOn (ZMod.castHom hmN (ZMod m)) (A : Set (ZMod N)) Set.univ := by
  have hm0 : m ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hmN
    exact NeZero.ne N hmN
  have : NeZero m := ⟨hm0⟩
  have himg : A.image (ZMod.castHom hmN (ZMod m)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card]
  refine ⟨Set.mapsTo_univ _ _, hinj, fun y _ ↦ ?_⟩
  have hy : y ∈ A.image (ZMod.castHom hmN (ZMod m)) := by
    rw [himg]
    exact Finset.mem_univ y
  rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
  exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩

private lemma castHom_injective_of_eq {N m : ℕ} (hNm : N = m) (hmN : m ∣ N) :
    Function.Injective (ZMod.castHom hmN (ZMod m)) := by
  subst hNm
  rw [ZMod.castHom_self]
  exact Function.injective_id

/-- If $N \ge 1$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is a spectral set of
cardinality $m$, then $m \mid N$ and reduction modulo $m$ maps $A$ bijectively onto
$\mathbb{Z}/m\mathbb{Z}$. -/
theorem spectral_imp_dvd_and_bijOn_castHom {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) (hspec : IsCyclicSpectral A) :
    ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ := by
  have main : ∀ N : ℕ, [NeZero N] → Squarefree N →
      ∀ (m : ℕ) (A : Finset (ZMod N)), A.card = m → IsCyclicSpectral A →
        ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNz hsq m A hm hspec
      rcases hspec with ⟨Λ, hpair⟩
      have hA_ne : A.Nonempty := hpair.1
      have hm_pos : 0 < m := hm ▸ hA_ne.card_pos
      have hm_ne0 : m ≠ 0 := hm_pos.ne'
      have hm_le_N : m ≤ N := by
        have hle := Finset.card_le_univ A
        rwa [ZMod.card, hm] at hle
      by_cases hcase1 : ∃ P : ℕ, Nat.Prime P ∧ P ≠ 2 ∧ P ∣ N ∧ ¬ P ∣ m
      · rcases hcase1 with ⟨P, hP, hPodd, hPN, hPm⟩
        let n := N / P
        have hn_mul : n * P = N := Nat.div_mul_cancel hPN
        have hnN : n ∣ N := Nat.div_dvd_of_dvd hPN
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_mul] at hn_mul
          exact NeZero.ne N hn_mul.symm
        have : NeZero n := ⟨hn_pos.ne'⟩
        have hn_lt : n < N := Nat.div_lt_self (NeZero.pos N) hP.one_lt
        have hn_sq : Squarefree n := hsq.squarefree_of_dvd hnN
        have hPA : ¬ P ∣ A.card := by rwa [hm]
        obtain ⟨hinj, hcard', hspec'⟩ :=
          cyclic_odd_prime_elimination hsq hP hPodd hPN hPA ⟨Λ, hpair⟩
        let A' : Finset (ZMod n) := A.image (ZMod.castHom hnN (ZMod n))
        have hm' : A'.card = m := hcard'.trans hm
        obtain ⟨hmn, hbij'⟩ := ih n hn_lt hn_sq m A' hm' hspec'
        have hmN : m ∣ N := hmn.trans hnN
        have hcomp : ∀ a : ZMod N,
            ZMod.castHom hmN (ZMod m) a =
              ZMod.castHom hmn (ZMod m) (ZMod.castHom hnN (ZMod n) a) :=
          fun a ↦ RingHom.congr_fun (ZMod.castHom_comp hmn hnN).symm a
        refine ⟨hmN, Set.mapsTo_univ _ _, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun y _ ↦ ?_⟩
        · rw [hcomp a₁, hcomp a₂] at heq
          have ha₁' : ZMod.castHom hnN (ZMod n) a₁ ∈ (A' : Set (ZMod n)) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha₁)
          have ha₂' : ZMod.castHom hnN (ZMod n) a₂ ∈ (A' : Set (ZMod n)) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha₂)
          exact hinj ha₁ ha₂ (hbij'.injOn ha₁' ha₂' heq)
        · obtain ⟨x, hx', hxy⟩ := hbij'.surjOn (Set.mem_univ y)
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx') with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_coe.mpr ha, (hcomp a).trans hxy⟩
      · push Not at hcase1
        by_cases htwo : 2 ∣ N ∧ ¬ 2 ∣ m
        · rcases htwo with ⟨h2N, h2m⟩
          let g := N / 2
          have hg_mul : g * 2 = N := Nat.div_mul_cancel h2N
          have hgN : g ∣ N := Nat.div_dvd_of_dvd h2N
          have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, zero_mul] at hg_mul
            exact NeZero.ne N hg_mul.symm
          have hg_sq : Squarefree g := hsq.squarefree_of_dvd hgN
          have hcop_g2 : Nat.Coprime g 2 :=
            Nat.coprime_of_squarefree_mul (hg_mul.symm ▸ hsq)
          have h2g : ¬ 2 ∣ g := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop_g2.symm
          have hgm : g ∣ m := by
            refine dvd_of_squarefree_of_prime_dvd hg_pos.ne' hm_ne0 hg_sq fun p hp hpg ↦ ?_
            have hp2 : p ≠ 2 := fun h ↦ h2g (h ▸ hpg)
            exact hcase1 p hp hp2 (hpg.trans hgN)
          rcases hgm with ⟨k, hk⟩
          have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hm_pos)
          have hk_le : k ≤ 2 := by
            have hle' : g * k ≤ g * 2 := by rw [← hk, hg_mul]; exact hm_le_N
            exact Nat.le_of_mul_le_mul_left hle' hg_pos
          have hk1 : k = 1 := by
            have hdisj : k = 1 ∨ k = 2 := by omega
            rcases hdisj with rfl | rfl
            · rfl
            · exact absurd (hk ▸ dvd_mul_left 2 g) h2m
          have hmg : m = g := by rw [hk, hk1, mul_one]
          have hm2_eq_N : N = m * 2 := by rw [← hg_mul, hmg]
          have hmN : m ∣ N := hm2_eq_N.symm ▸ dvd_mul_right m 2
          have hcop : Nat.Coprime m 2 := by rwa [hmg]
          have : NeZero m := ⟨hm_ne0⟩
          let e : ZMod N ≃+* ZMod (m * 2) := ZMod.ringEquivCongr hm2_eq_N
          let A' : Finset (ZMod m × ZMod 2) := (A.image e).image (crtSpatialEquiv hcop)
          let Λ' : Finset (ZMod m × ZMod 2) := (Λ.image e).image (crtFreqEquiv hcop)
          have hpair_mul : IsCyclicSpectralPair (A.image e) (Λ.image e) :=
            isCyclicSpectralPair_ringEquivCongr hm2_eq_N hpair
          have hpair_prod : IsProdSpectralPair A' Λ' :=
            (isCyclicSpectralPair_iff_isProdSpectralPair_crt hcop (A.image e) (Λ.image e)).mp
              hpair_mul
          have hcardA' : A'.card = m := by
            rw [Finset.card_image_of_injective _ (crtSpatialEquiv hcop).injective,
              Finset.card_image_of_injective _ e.injective, hm]
          have hm_odd' : ¬ 2 ∣ A'.card := by rwa [hcardA']
          have hinj_fst := injOn_fst_of_isProdSpectralPair_zmod_two hm_odd' hpair_prod
          have hinj_cast : Set.InjOn (ZMod.castHom hmN (ZMod m)) (A : Set (ZMod N)) := by
            intro a₁ ha₁ a₂ ha₂ heq
            have hmem₁ : crtSpatialEquiv hcop (e a₁) ∈ A' :=
              Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha₁)
            have hmem₂ : crtSpatialEquiv hcop (e a₂) ∈ A' :=
              Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha₂)
            have hfst : (crtSpatialEquiv hcop (e a₁)).1 = (crtSpatialEquiv hcop (e a₂)).1 := by
              rw [fst_crtSpatialEquiv, fst_crtSpatialEquiv,
                castHom_comp_ringEquivCongr hm2_eq_N hmN a₁,
                castHom_comp_ringEquivCongr hm2_eq_N hmN a₂]
              exact heq
            exact e.injective ((crtSpatialEquiv hcop).injective (hinj_fst hmem₁ hmem₂ hfst))
          exact ⟨hmN, bijOn_castHom_of_card_eq hmN hm hinj_cast⟩
        · have hNm_dvd : N ∣ m := by
            refine dvd_of_squarefree_of_prime_dvd (NeZero.ne N) hm_ne0 hsq fun p hp hpN ↦ ?_
            by_cases hp2 : p = 2
            · subst hp2
              by_contra h2m
              exact htwo ⟨hpN, h2m⟩
            · exact hcase1 p hp hp2 hpN
          have hNm : N = m := le_antisymm (Nat.le_of_dvd hm_pos hNm_dvd) hm_le_N
          have hmN : m ∣ N := hNm ▸ dvd_rfl
          have hinj : Set.InjOn (ZMod.castHom hmN (ZMod m)) (A : Set (ZMod N)) :=
            (castHom_injective_of_eq hNm hmN).injOn
          exact ⟨hmN, bijOn_castHom_of_card_eq hmN hm hinj⟩
  exact main N hsq m A hm hspec

/-- If $N \ge 1$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is spectral, then
$|A| \mid N$. -/
theorem card_dvd_of_isCyclicSpectral {N : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hspec : IsCyclicSpectral A) : A.card ∣ N :=
  (spectral_imp_dvd_and_bijOn_castHom hsq rfl hspec).1

end SpectralTransversal

/-! ### 4. Non-degenerate intended-domain witness for prime-coordinate elimination -/

section Witness

/-- The $2$-point product subset $A_0 = \{(0, 0), (1, 1)\} \subseteq \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z}$, non-constant in both coordinates. -/
def witnessProductSet : Finset (ZMod 2 × ZMod 3) :=
  {(0, 0), (1, 1)}

theorem witnessProductSet_def :
    witnessProductSet = ({(0, 0), (1, 1)} : Finset (ZMod 2 × ZMod 3)) :=
  rfl

/-- The $2$-point product spectrum $\Lambda_0 = \{(0, 0), (1, 0)\} \subseteq
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ paired with `witnessProductSet`. -/
def witnessProductSpectrum : Finset (ZMod 2 × ZMod 3) :=
  {(0, 0), (1, 0)}

theorem witnessProductSpectrum_def :
    witnessProductSpectrum = ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 3)) :=
  rfl

@[simp, grind =]
theorem card_witnessProductSet : witnessProductSet.card = 2 := by
  have hne : ((0, 0) : ZMod 2 × ZMod 3) ≠ (1, 1) := by decide
  rw [witnessProductSet_def, Finset.card_pair hne]

@[simp, grind =]
theorem card_witnessProductSpectrum : witnessProductSpectrum.card = 2 := by
  have hne : ((0, 0) : ZMod 2 × ZMod 3) ≠ (1, 0) := by decide
  rw [witnessProductSpectrum_def, Finset.card_pair hne]

@[simp]
theorem witnessProductSet_image_fst :
    witnessProductSet.image Prod.fst = (Finset.univ : Finset (ZMod 2)) := by
  rw [witnessProductSet_def]
  decide

@[simp]
theorem witnessProductSpectrum_image_fst :
    witnessProductSpectrum.image Prod.fst = (Finset.univ : Finset (ZMod 2)) := by
  rw [witnessProductSpectrum_def]
  decide

/-- The pair `(witnessProductSet, witnessProductSpectrum)` is a product spectral pair in
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
theorem isProdSpectralPair_witnessProduct :
    IsProdSpectralPair witnessProductSet witnessProductSpectrum := by
  rw [isProdSpectralPair_iff_mul_conjTranspose]
  have hA_ne : witnessProductSet.Nonempty := ⟨(0, 0), by simp [witnessProductSet_def]⟩
  refine ⟨hA_ne, by simp, Matrix.ext fun a₁ a₂ ↦ ?_⟩
  rw [prodCharMatrix_mul_conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, card_witnessProductSet]
  have hneΛ : ((0, 0) : ZMod 2 × ZMod 3) ≠ (1, 0) := by decide
  have hsumΛ :
      (∑ l : witnessProductSpectrum,
        ZMod.stdAddChar ((a₁.1.1 - a₂.1.1) * l.1.1) *
          ZMod.stdAddChar ((a₁.1.2 - a₂.1.2) * l.1.2)) =
        1 + ZMod.stdAddChar (a₁.1.1 - a₂.1.1) := by
    rw [Finset.sum_coe_sort witnessProductSpectrum
      (fun l ↦ ZMod.stdAddChar ((a₁.1.1 - a₂.1.1) * l.1) *
        ZMod.stdAddChar ((a₁.1.2 - a₂.1.2) * l.2))]
    rw [witnessProductSpectrum_def, Finset.sum_pair hneΛ]
    simp [AddChar.map_zero_eq_one]
  rw [hsumΛ]
  rcases a₁ with ⟨x₁, hx₁⟩
  rcases a₂ with ⟨x₂, hx₂⟩
  have hmem₁ : x₁ = (0, 0) ∨ x₁ = (1, 1) := by
    simpa [witnessProductSet_def] using hx₁
  have hmem₂ : x₂ = (0, 0) ∨ x₂ = (1, 1) := by
    simpa [witnessProductSet_def] using hx₂
  rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with rfl | rfl
  · simp [AddChar.map_zero_eq_one]
    norm_num
  · have hsub : ((0 : ZMod 2) - 1) = 1 := by decide
    have hneA : ((0, 0) : ZMod 2 × ZMod 3) ≠ (1, 1) := by decide
    have hne : (⟨(0, 0), hx₁⟩ : witnessProductSet) ≠ ⟨(1, 1), hx₂⟩ :=
      fun h ↦ hneA (congrArg Subtype.val h)
    simp [hne, hsub, stdAddChar_zmod_two_one]
  · have hsub : ((1 : ZMod 2) - 0) = 1 := by decide
    have hneA : ((1, 1) : ZMod 2 × ZMod 3) ≠ (0, 0) := by decide
    have hne : (⟨(1, 1), hx₁⟩ : witnessProductSet) ≠ ⟨(0, 0), hx₂⟩ :=
      fun h ↦ hneA (congrArg Subtype.val h)
    simp [hne, hsub, stdAddChar_zmod_two_one]
  · simp [AddChar.map_zero_eq_one]
    norm_num

/-- Prime-coordinate elimination applied to `(witnessProductSet, witnessProductSpectrum)` in
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ injects both sets onto
$\mathbb{Z}/2\mathbb{Z}$ and yields the cyclic spectral pair
$(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$. -/
theorem prime_coordinate_elimination_witnessProduct :
    Set.InjOn Prod.fst (witnessProductSet : Set (ZMod 2 × ZMod 3)) ∧
      Set.InjOn Prod.fst (witnessProductSpectrum : Set (ZMod 2 × ZMod 3)) ∧
      IsCyclicSpectralPair (witnessProductSet.image Prod.fst)
        (witnessProductSpectrum.image Prod.fst) := by
  have hP : Nat.Prime 3 := by decide
  have hPodd : (3 : ℕ) ≠ 2 := by decide
  have hndvd : ¬ 3 ∣ 2 := by decide
  have hm : ¬ 3 ∣ witnessProductSet.card := by simp
  exact prime_coordinate_elimination hP hPodd hndvd hm isProdSpectralPair_witnessProduct

/-- Non-degenerate intended-domain witness for prime-coordinate elimination in
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$: there exist $2$-point sets $A, \Lambda$
with $3 \nmid |A|$ and $A$ non-constant in both coordinates forming a product spectral pair whose
projections onto $\mathbb{Z}/2\mathbb{Z}$ are injective and form a cyclic spectral pair. -/
theorem exists_nondegenerate_prime_coordinate_elimination :
    ∃ (A Λ : Finset (ZMod 2 × ZMod 3)),
      A.card = 2 ∧ ¬ 3 ∣ A.card ∧
        (∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁.1 ≠ a₂.1 ∧ a₁.2 ≠ a₂.2) ∧
        IsProdSpectralPair A Λ ∧
        Set.InjOn Prod.fst (A : Set (ZMod 2 × ZMod 3)) ∧
        Set.InjOn Prod.fst (Λ : Set (ZMod 2 × ZMod 3)) ∧
        IsCyclicSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
  refine ⟨witnessProductSet, witnessProductSpectrum, card_witnessProductSet, by simp, ?_,
    isProdSpectralPair_witnessProduct, prime_coordinate_elimination_witnessProduct⟩
  refine ⟨(0, 0), by simp [witnessProductSet_def], (1, 1), by simp [witnessProductSet_def],
    by decide, by decide⟩

end Witness

end Papers.arxiv_2610_02218
