module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic
public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianInversion
public import Papers.arxiv_2603_06489.Duality
public import Papers.arxiv_2603_06489.InfoSets

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Expected Coverage Depth from Extension Code Weight Distributions

This module formalizes Section 6 of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`), expressing
the expected coverage depth $\mathbb{E}[\mathcal{C}]$ of a nonzero linear code
$\mathcal{C} \le \mathbb{F}_q^\iota$ in terms of the weight distributions
$W_\ell(\mathcal{C} \otimes_{\mathbb{F}_q} \mathbb{F}_{q^m})$ of its scalar extensions:

* `isomorphism_extension_codes` (**Lemma `isomorphism_extension_codes`**): support equivalence
  between `x ∈ C.extensionCode E` and its row-codeword expansion matrix
  `C.extensionCodeMatrixEquiv b x`.
* `q_pow_mul_inversion` (**Lemma `q^jm_inversion`**), `first_q_inversion`
  (**Lemma `first_inversion`**), and `second_q_inversion` (**Lemma `second_inversion`**):
  Landsberg's power identity and lower/upper Gaussian $q$-binomial inversion formulas.
* `gamma` and `betaHat`: the inversion kernel $\gamma(q, m, n)$ and supported-subcode dimension
  counts $\widehat{\beta}_j(\mathcal{C}, r')$.
* `sum_pow_mul_betaHat_eq` (**Equation `first_equality_weight_distr`**): double-counting identity
  relating $\sum_j q^{jm} \widehat{\beta}_j(\mathcal{C}, r')$ to the extension weight
  distributions $W_\ell(\mathcal{C} \otimes_{\mathbb{F}_q} \mathbb{F}_{q^m})$.
* `alpha_eq_sum_extensionWeightDistribution` and
  `expectedCoverageDepth_eq_sum_extensionWeightDistribution`
  (**Theorem `expectation_weight_distr`**): exact formula for $\alpha(\mathcal{C}, r)$ and
  $\mathbb{E}[\mathcal{C}]$ via extension weight distributions.
-/

public section

noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Preliminary lemmas (`isomorphism_extension_codes` and $q$-inversion identities) -/

section PreliminaryLemmas

/-- **Lemma (`isomorphism_extension_codes`)**: a codeword `x ∈ C.extensionCode E` has support
contained in `S` if and only if every row of its basis-expansion matrix
`C.extensionCodeMatrixEquiv b x` vanishes outside `S`. -/
theorem isomorphism_extension_codes {F E ι : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) (C : LinearCode F ι) (x : C.extensionCode E) (S : Set ι) :
    (∀ i ∉ S, (x : ι → E) i = 0) ↔
      ∀ r : Fin m, ∀ i ∉ S, (C.extensionCodeMatrixEquiv b x).1 r i = 0 :=
  TauCeti.LinearCode.forall_notMem_eq_zero_iff_extensionCodeMatrixEquiv b x S

/-- **Lemma (`q^jm_inversion`)**: Landsberg's rank-counting power identity over any commutative
ring `R`: $q^{j r} = \sum_{i=0}^r \binom{j}{i}_q \binom{r}{i}_q \prod_{s=0}^{i-1} (q^i - q^s)$. -/
theorem q_pow_mul_inversion {R : Type*} [CommRing R] (q : R) (j r : ℕ) :
    q ^ (j * r) =
      ∑ i ∈ Finset.range (r + 1),
        qBinom q j i * qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s) :=
  GaussianBinomial.pow_mul_eq_sum_qBinom_mul_qBinom_prod q j r

/-- **Lemma (`q^jm_inversion`, $\mathbb{N}$ form)**: for $1 \le q$,
$q^{j r} = \sum_{i=0}^r \binom{j}{i}_q \binom{r}{i}_q \prod_{s=0}^{i-1} (q^i - q^s)$ in
$\mathbb{N}$. -/
theorem nat_q_pow_mul_inversion {q : ℕ} (hq : 1 ≤ q) (j r : ℕ) :
    q ^ (j * r) =
      ∑ i ∈ Finset.range (r + 1),
        qBinom q j i * qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s) :=
  GaussianBinomial.nat_pow_mul_eq_sum_qBinom_mul_qBinom_prod hq j r

/-- **Lemma (`first_inversion`)**: lower Gaussian $q$-binomial inversion over any commutative ring
`R`: if $y_m = \sum_{i=0}^m \binom{m}{i}_q x_i$ for all $m \ge 0$, then
$x_i = \sum_{m=0}^i (-1)^{i-m} q^{\binom{i-m}{2}} \binom{i}{m}_q y_m$ for all $i \ge 0$. -/
theorem first_q_inversion {R : Type*} [CommRing R] (q : R) {x y : ℕ → R}
    (hy : ∀ m, y m = ∑ i ∈ Finset.range (m + 1), qBinom q m i * x i) (i : ℕ) :
    x i =
      ∑ m ∈ Finset.range (i + 1),
        (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * y m :=
  GaussianBinomial.eq_sum_neg_one_pow_qBinom_mul_of_eq_sum_qBinom_mul q fun m _ ↦ hy m

/-- **Lemma (`second_inversion`)**: upper Gaussian $q$-binomial inversion over a commutative ring
`R`: if $y_i = \sum_{k=i}^n \binom{k}{i}_q x_k$ for all $0 \le i \le n$, then
$x_j = \sum_{i=j}^n (-1)^{i-j} q^{\binom{i-j}{2}} \binom{i}{j}_q y_i$ for all $0 \le j \le n$. -/
theorem second_q_inversion {R : Type*} [CommRing R] (q : R) {x y : ℕ → R} {n j : ℕ}
    (hjn : j ≤ n) (hy : ∀ i ≤ n, y i = ∑ k ∈ Finset.Icc i n, qBinom q k i * x k) :
    x j =
      ∑ i ∈ Finset.Icc j n,
        (-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j * y i :=
  GaussianBinomial.eq_sum_Icc_neg_one_pow_qBinom_mul_of_eq_sum_Icc_qBinom_mul q hjn
    fun i hi ↦ hy i (Finset.mem_Icc.mp hi).2

end PreliminaryLemmas

/-! ### Kernel `gamma`, supported-subcode counts `betaHat`, and double counting -/

section DoubleCounting

/-- The inversion kernel $\gamma(q, m, n)$ appearing in Theorem `expectation_weight_distr`:
$$\gamma(q, m, n) = \sum_{j=m}^n \left(\prod_{\nu=0}^{j-1} \frac{1}{q^j - q^\nu}\right)
  q^{\binom{j}{2} + \binom{j-m}{2}} \binom{j}{m}_q.$$ -/
def gamma (q m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc m n,
    (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) *
      (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) * qBinom (q : ℝ) j m

/-- Unfolding formula for `gamma`. -/
theorem gamma_def (q m n : ℕ) :
    gamma q m n =
      ∑ j ∈ Finset.Icc m n,
        (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) *
          (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) * qBinom (q : ℝ) j m :=
  (rfl)

/-- When `n < m`, `gamma q m n = 0`. -/
theorem gamma_eq_zero_of_lt {q m n : ℕ} (hlt : n < m) : gamma q m n = 0 := by
  rw [gamma_def, Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

/-- Auxiliary count $\widehat{\beta}_j(\mathcal{C}, r)$ of cardinality-`r` coordinate subsets `S`
such that $\dim(\mathcal{C}(S)) = j$. -/
def betaHat {F ι : Type*} [Field F] (C : LinearCode F ι) (j r : ℕ) : ℕ :=
  Nat.card {S : Finset ι // S.card = r ∧ Module.finrank F (C.supportedSubcode (S : Set ι)) = j}

/-- Unfolding formula for `betaHat`. -/
theorem betaHat_def {F ι : Type*} [Field F] (C : LinearCode F ι) (j r : ℕ) :
    betaHat C j r =
      Nat.card
        {S : Finset ι // S.card = r ∧ Module.finrank F (C.supportedSubcode (S : Set ι)) = j} :=
  (rfl)

/-- `Finset.card` characterization of `betaHat C j r` for any decidable predicate instance. -/
theorem betaHat_eq_finset_card {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι)
    (j r : ℕ)
    [DecidablePred fun S : Finset ι ↦
      S.card = r ∧ Module.finrank F (C.supportedSubcode (S : Set ι)) = j] :
    betaHat C j r =
      #{S : Finset ι | S.card = r ∧ Module.finrank F (C.supportedSubcode (S : Set ι)) = j} := by
  rw [betaHat_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Complementing coordinate subsets relates `betaHat` to `beta`:
for `r ≤ Fintype.card ι`, `betaHat C j (Fintype.card ι - r) = beta C j r`. -/
theorem betaHat_eq_beta_compl {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (j : ℕ)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    betaHat C j (Fintype.card ι - r) = beta C j r := by
  classical
  rw [betaHat_def, beta_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun S ↦ ⟨S.1ᶜ, ?_, ?_⟩
      invFun := fun T ↦ ⟨T.1ᶜ, ?_, ?_⟩
      left_inv := fun S ↦ Subtype.ext (compl_compl S.1)
      right_inv := fun T ↦ Subtype.ext (compl_compl T.1) }
  · rw [Finset.card_compl, S.2.1, Nat.sub_sub_self hr]
  · have hcoe : ((S.1ᶜ : Finset ι) : Set ι)ᶜ = (S.1 : Set ι) := by
      rw [Finset.coe_compl, compl_compl]
    rw [hcoe]
    exact S.2.2
  · rw [Finset.card_compl, T.2.1]
  · rw [Finset.coe_compl]
    exact T.2.2

/-- At `j = 0`, `betaHat C 0 (Fintype.card ι - r) = alpha C r` for `r ≤ Fintype.card ι`. -/
theorem betaHat_zero_eq_alpha {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    betaHat C 0 (Fintype.card ι - r) = alpha C r := by
  rw [betaHat_eq_beta_compl C 0 hr, beta_zero_eq_alpha]

private lemma extensionWeightDistribution_eq_zero_of_card_lt {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] (C : LinearCode F ι) (m : ℕ) {ℓ : ℕ} (hℓ : Fintype.card ι < ℓ) :
    C.extensionWeightDistribution m ℓ = 0 := by
  classical
  rw [TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule,
    Nat.card_eq_zero]
  refine .inl ⟨fun ⟨M, hM⟩ ↦ ?_⟩
  have hle : #{i : ι | ∃ r : Fin m, M.1 r i ≠ 0} ≤ Fintype.card ι := by
    simpa only [Finset.card_univ] using
      Finset.card_le_univ (Finset.univ.filter fun i : ι ↦ ∃ r : Fin m, M.1 r i ≠ 0)
  omega

/-- **Equation (`first_equality_weight_distr`)**: double-counting identity on row-codewords
with support size at most `r'`:
$$\sum_{j=0}^n q^{j m} \widehat{\beta}_j(\mathcal{C}, r') =
  \sum_{\ell=0}^{r'} \binom{n - \ell}{r' - \ell} W_\ell(\mathcal{C} \otimes_{\mathbb{F}_q}
    \mathbb{F}_{q^m}).$$ -/
theorem sum_pow_mul_betaHat_eq {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (m r' : ℕ) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), Fintype.card F ^ (j * m) * betaHat C j r' =
      ∑ ℓ ∈ Finset.range (r' + 1),
        (Fintype.card ι - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ := by
  classical
  let n : ℕ := Fintype.card ι
  let q : ℕ := Fintype.card F
  let Pairs :=
    {p : C.rowCodewordSubmodule (Fin m) × Finset ι //
      p.2.card = r' ∧ ∀ i ∉ p.2, ∀ a : Fin m, p.1.1 a i = 0}
  have _ : Finite (C.rowCodewordSubmodule (Fin m)) := Subtype.finite
  let _ : Fintype (C.rowCodewordSubmodule (Fin m)) := Fintype.ofFinite _
  let _ : Fintype Pairs := Fintype.ofFinite Pairs
  let SSet := {S : Finset ι // S.card = r'}
  let eLHS : Pairs ≃ Σ S : SSet, (Fin m → C.supportedSubcode (S.1 : Set ι)) :=
    { toFun := fun ⟨⟨M, S⟩, hScard, hM0⟩ ↦
        ⟨⟨S, hScard⟩, fun a ↦
          ⟨M.1.row a, TauCeti.LinearCode.mem_supportedSubcode.mpr
            ⟨(TauCeti.LinearCode.mem_rowCodewordSubmodule.mp M.2) a,
              fun i hi ↦ hM0 i hi a⟩⟩⟩
      invFun := fun ⟨S, f⟩ ↦
        ⟨⟨⟨Matrix.of fun a i ↦ (f a).1 i,
            TauCeti.LinearCode.mem_rowCodewordSubmodule.mpr fun a ↦
              (TauCeti.LinearCode.mem_supportedSubcode.mp (f a).2).1⟩, S.1⟩,
          S.2, fun i hi a ↦ (TauCeti.LinearCode.mem_supportedSubcode.mp (f a).2).2 i hi⟩
      left_inv := fun ⟨⟨M, S⟩, _, _⟩ ↦
        Subtype.ext (Prod.ext (Subtype.ext (by ext a i; rfl)) rfl)
      right_inv := fun ⟨S, f⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun a ↦ Subtype.ext rfl)) }
  have hLHS :
      Nat.card Pairs = ∑ j ∈ Finset.range (n + 1), q ^ (j * m) * betaHat C j r' := by
    rw [Nat.card_congr eLHS, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ S : SSet,
        Fintype.card (Fin m → C.supportedSubcode (S.1 : Set ι)) =
          q ^ (Module.finrank F (C.supportedSubcode (S.1 : Set ι)) * m) := fun S ↦ by
      rw [Fintype.card_fun, Fintype.card_fin,
        Module.card_eq_pow_finrank (K := F) (V := C.supportedSubcode (S.1 : Set ι)), ← pow_mul]
    simp_rw [hfib]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset SSet)) (t := Finset.range (n + 1))
      (g := fun S : SSet ↦ Module.finrank F (C.supportedSubcode (S.1 : Set ι)))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm :
          ∀ S ∈ (Finset.univ : Finset SSet).filter
              (fun S : SSet ↦ Module.finrank F (C.supportedSubcode (S.1 : Set ι)) = j),
            q ^ (Module.finrank F (C.supportedSubcode (S.1 : Set ι)) * m) = q ^ (j * m) :=
        fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      let eB :
          {S : SSet // Module.finrank F (C.supportedSubcode (S.1 : Set ι)) = j} ≃
            {S : Finset ι //
              S.card = r' ∧ Module.finrank F (C.supportedSubcode (S : Set ι)) = j} :=
        { toFun := fun S ↦ ⟨S.1.1, S.1.2, S.2⟩
          invFun := fun S ↦ ⟨⟨S.1, S.2.1⟩, S.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr eB, ← Nat.card_eq_fintype_card,
        ← betaHat_def]
    · intro S _
      have hle : Module.finrank F (C.supportedSubcode (S.1 : Set ι)) ≤ n :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card F)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  let colSupp : C.rowCodewordSubmodule (Fin m) → Finset ι :=
    fun M ↦ Finset.univ.filter fun i : ι ↦ ∃ a : Fin m, M.1 a i ≠ 0
  let eRHS : Pairs ≃
      Σ M : C.rowCodewordSubmodule (Fin m), {S : Finset ι // S.card = r' ∧ colSupp M ⊆ S} :=
    { toFun := fun ⟨⟨M, S⟩, hScard, hM0⟩ ↦
        ⟨M, S, hScard, fun i hi ↦ by
          by_contra hiS
          obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
          exact ha (hM0 i hiS a)⟩
      invFun := fun ⟨M, S, hScard, hsub⟩ ↦
        ⟨⟨M, S⟩, hScard, fun i hiS a ↦ by
          by_contra ha
          exact hiS (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨a, ha⟩⟩))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib_M : ∀ M : C.rowCodewordSubmodule (Fin m),
      Fintype.card {S : Finset ι // S.card = r' ∧ colSupp M ⊆ S} =
        if (colSupp M).card ≤ r' then (n - (colSupp M).card).choose (r' - (colSupp M).card)
        else 0 := by
    intro M
    by_cases hle : (colSupp M).card ≤ r'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      let eSub :
          {S : Finset ι // S.card = r' ∧ colSupp M ⊆ S} ≃
            ((colSupp M)ᶜ).powersetCard (r' - (colSupp M).card) :=
        { toFun := fun S ↦ ⟨S.1 \ colSupp M, Finset.mem_powersetCard.mpr ⟨by
            intro i hi
            rw [Finset.mem_sdiff] at hi
            exact Finset.mem_compl.mpr hi.2, by
            rw [Finset.card_sdiff_of_subset S.2.2, S.2.1]⟩⟩
          invFun := fun T ↦ ⟨colSupp M ∪ T.1, by
            have hT := Finset.mem_powersetCard.mp T.2
            have hdisj : Disjoint (colSupp M) T.1 :=
              Finset.disjoint_left.mpr fun i hi hTi ↦ Finset.mem_compl.mp (hT.1 hTi) hi
            rw [Finset.card_union_of_disjoint hdisj, hT.2]
            omega, Finset.subset_union_left⟩
          left_inv := fun S ↦ Subtype.ext (Finset.union_sdiff_of_subset S.2.2)
          right_inv := fun T ↦ Subtype.ext <| by
            have hT := Finset.mem_powersetCard.mp T.2
            have hdisj : Disjoint (colSupp M) T.1 :=
              Finset.disjoint_left.mpr fun i hi hTi ↦ Finset.mem_compl.mp (hT.1 hTi) hi
            exact Finset.union_sdiff_cancel_left hdisj }
      rw [Fintype.card_congr eSub, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_compl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Fintype.card_eq_zero_iff]
      refine ⟨fun S ↦ hle ?_⟩
      simpa only [S.2.1] using Finset.card_le_card S.2.2
  have hRHS :
      Nat.card Pairs =
        ∑ ℓ ∈ Finset.range (r' + 1),
          (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ := by
    rw [Nat.card_congr eRHS, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib_M]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (C.rowCodewordSubmodule (Fin m))))
      (t := Finset.range (n + 1)) (g := fun M ↦ (colSupp M).card)]
    · have hgroup : ∀ ℓ ∈ Finset.range (n + 1),
          (∑ M ∈ (Finset.univ : Finset (C.rowCodewordSubmodule (Fin m))).filter
              (fun M ↦ (colSupp M).card = ℓ),
            if (colSupp M).card ≤ r' then (n - (colSupp M).card).choose (r' - (colSupp M).card)
            else 0) =
            if ℓ ≤ r' then
              (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ
            else 0 := by
        intro ℓ _
        have hcongr :
            (∑ M ∈ (Finset.univ : Finset (C.rowCodewordSubmodule (Fin m))).filter
                (fun M ↦ (colSupp M).card = ℓ),
              if (colSupp M).card ≤ r' then (n - (colSupp M).card).choose (r' - (colSupp M).card)
              else 0) =
              ∑ _ ∈ (Finset.univ : Finset (C.rowCodewordSubmodule (Fin m))).filter
                  (fun M ↦ (colSupp M).card = ℓ),
                if ℓ ≤ r' then (n - ℓ).choose (r' - ℓ) else 0 :=
          Finset.sum_congr rfl fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]
        rw [hcongr, Finset.sum_const, smul_eq_mul]
        split_ifs with hlr
        · rw [mul_comm]
          congr 1
          rw [TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule,
            Nat.card_eq_fintype_card, Fintype.card_subtype]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hgroup]
      have hmin :
          ∑ ℓ ∈ Finset.range (n + 1),
              (if ℓ ≤ r' then
                (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ
              else 0) =
            ∑ ℓ ∈ Finset.range (min n r' + 1),
              (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ := by
        have hsub : Finset.range (min n r' + 1) ⊆ Finset.range (n + 1) := by
          intro ℓ hℓ
          rw [Finset.mem_range] at hℓ ⊢
          omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [Finset.mem_range] at hℓ
          rw [ite_eq_left_iff.mpr (by omega)]
        · intro ℓ hℓ hnot
          rw [Finset.mem_range] at hℓ hnot
          rw [ite_eq_right_iff.mpr (by omega)]
      have hmin' :
          ∑ ℓ ∈ Finset.range (r' + 1),
              (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ =
            ∑ ℓ ∈ Finset.range (min n r' + 1),
              (n - ℓ).choose (r' - ℓ) * C.extensionWeightDistribution m ℓ := by
        have hsub : Finset.range (min n r' + 1) ⊆ Finset.range (r' + 1) := by
          intro ℓ hℓ
          rw [Finset.mem_range] at hℓ ⊢
          omega
        rw [← Finset.sum_subset hsub]
        · intro ℓ hℓ hnot
          rw [Finset.mem_range] at hℓ hnot
          rw [extensionWeightDistribution_eq_zero_of_card_lt C m (by omega), mul_zero]
      exact hmin.trans hmin'.symm
    · intro M _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  exact hLHS.symm.trans hRHS

end DoubleCounting

/-! ### Main weight-distribution theorem (`Theorem expectation_weight_distr`) -/

section MainTheorem

private lemma sum_range_sum_range_swap {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), f j m =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc m n, f j m := by
  have hl : ∀ j ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (j + 1), f j m =
        ∑ m ∈ Finset.range (n + 1), if m ≤ j then f j m else 0 := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hset : Finset.range (j + 1) = (Finset.range (n + 1)).filter fun m ↦ m ≤ j := by
      ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hset, Finset.sum_filter]
  have hr : ∀ m ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc m n, f j m =
        ∑ j ∈ Finset.range (n + 1), if m ≤ j then f j m else 0 := by
    intro m _
    have hset : Finset.Icc m n = (Finset.range (n + 1)).filter fun j ↦ m ≤ j := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter]
  rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]

private lemma neg_one_pow_mul_neg_one_pow_sub {m j : ℕ} (hmj : m ≤ j) :
    (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - m) = (-1 : ℝ) ^ m := by
  have hj : j = m + (j - m) := (Nat.add_sub_cancel' hmj).symm
  conv_lhs => arg 1; rw [hj, pow_add]
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma range_succ_eq_Icc_zero (k : ℕ) : Finset.range (k + 1) = Finset.Icc 0 k := by
  ext x; simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]; omega

/-- Expression for `alpha C r` (`r ≤ Fintype.card ι`) in terms of the extension weight
distributions $W_\ell(\mathcal{C} \otimes_{\mathbb{F}_q} \mathbb{F}_{q^m})$ and $\gamma(q, m, n)$.
-/
theorem alpha_eq_sum_extensionWeightDistribution {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] (C : LinearCode F ι) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    (alpha C r : ℝ) =
      ∑ ℓ ∈ Finset.Icc 0 (Fintype.card ι - r),
        (((Fintype.card ι - ℓ).choose r : ℕ) : ℝ) *
          ∑ m ∈ Finset.Icc 0 (Fintype.card ι),
            (-1 : ℝ) ^ m * (C.extensionWeightDistribution m ℓ : ℝ) *
              gamma (Fintype.card F) m (Fintype.card ι) := by
  let n : ℕ := Fintype.card ι
  let q : ℕ := Fintype.card F
  let r' : ℕ := n - r
  have hq : 1 < q := Fintype.one_lt_card
  let x : ℕ → ℝ := fun i ↦
    (∏ s ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ s)) *
      ∑ j ∈ Finset.range (n + 1), qBinom (q : ℝ) j i * (betaHat C j r' : ℝ)
  let y : ℕ → ℝ := fun m ↦
    ∑ ℓ ∈ Finset.range (r' + 1),
      ((n - ℓ).choose (r' - ℓ) : ℝ) * (C.extensionWeightDistribution m ℓ : ℝ)
  have hy : ∀ m : ℕ, y m = ∑ i ∈ Finset.range (m + 1), qBinom (q : ℝ) m i * x i := by
    intro m
    have hnat : (∑ j ∈ Finset.range (n + 1), (q : ℝ) ^ (j * m) * (betaHat C j r' : ℝ)) = y m := by
      dsimp only [n, q, y]
      exact_mod_cast sum_pow_mul_betaHat_eq C m r'
    rw [← hnat]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (q : ℝ) ^ (j * m) * (betaHat C j r' : ℝ) =
          ∑ i ∈ Finset.range (m + 1),
            qBinom (q : ℝ) m i *
              ((∏ s ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ s)) *
                (qBinom (q : ℝ) j i * (betaHat C j r' : ℝ))) := fun j _ ↦ by
      rw [q_pow_mul_inversion (q : ℝ) j m, Finset.sum_mul, Finset.sum_congr rfl]
      intro i _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    ring
  let b : ℕ → ℝ := fun i ↦
    (∏ ν ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ ν)⁻¹) *
      ∑ m ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - m) * (q : ℝ) ^ Nat.choose (i - m) 2 * qBinom (q : ℝ) i m * y m
  have hb : ∀ i ≤ n,
      b i = ∑ j ∈ Finset.Icc i n, qBinom (q : ℝ) j i * (betaHat C j r' : ℝ) := by
    intro i _
    have hinv1 := first_q_inversion (q : ℝ) hy i
    have hprod_inv :
        (∏ ν ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ ν)⁻¹) *
          (∏ s ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ s)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun s hs ↦ ?_
      have hlt : q ^ s < q ^ i := Nat.pow_lt_pow_right hq (Finset.mem_range.mp hs)
      have hltR : (q : ℝ) ^ s < (q : ℝ) ^ i := by exact_mod_cast hlt
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hltR.ne')
    have hleft :
        b i = ∑ j ∈ Finset.range (n + 1), qBinom (q : ℝ) j i * (betaHat C j r' : ℝ) := by
      calc b i
          = (∏ ν ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ ν)⁻¹) * x i := by
              dsimp only [b]; rw [← hinv1]
        _ = (∏ ν ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ ν)⁻¹) *
              (∏ s ∈ Finset.range i, ((q : ℝ) ^ i - (q : ℝ) ^ s)) *
              ∑ j ∈ Finset.range (n + 1), qBinom (q : ℝ) j i * (betaHat C j r' : ℝ) := by
              dsimp only [x]; ring
        _ = ∑ j ∈ Finset.range (n + 1), qBinom (q : ℝ) j i * (betaHat C j r' : ℝ) := by
              rw [hprod_inv, one_mul]
    rw [hleft]
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hnot
      rw [qBinom_eq_zero_of_lt (q : ℝ) (by omega : j < i), zero_mul]
  have hinv2 := second_q_inversion (q : ℝ) (x := fun j ↦ (betaHat C j r' : ℝ)) (y := b)
    (n := n) (j := 0) (Nat.zero_le n) fun i hi ↦ hb i hi
  have halpha : (alpha C r : ℝ) = (betaHat C 0 r' : ℝ) := by
    exact_mod_cast (betaHat_zero_eq_alpha C hr).symm
  rw [halpha, hinv2, ← range_succ_eq_Icc_zero]
  have hstep1 :
      ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (j - 0) * (q : ℝ) ^ Nat.choose (j - 0) 2 * qBinom (q : ℝ) j 0 * b j =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ m * (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) *
            (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) * qBinom (q : ℝ) j m) *
            y m := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.sub_zero, qBinom_zero_right, mul_one, b]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc (-1 : ℝ) ^ j * (q : ℝ) ^ Nat.choose j 2 *
          ((∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) *
            ((-1 : ℝ) ^ (j - m) * (q : ℝ) ^ Nat.choose (j - m) 2 * qBinom (q : ℝ) j m * y m))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - m)) *
            ((q : ℝ) ^ Nat.choose j 2 * (q : ℝ) ^ Nat.choose (j - m) 2) *
            (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) * qBinom (q : ℝ) j m *
            y m := by ring
      _ = (-1 : ℝ) ^ m * (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) *
            (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) * qBinom (q : ℝ) j m *
            y m := by rw [neg_one_pow_mul_neg_one_pow_sub hmj, ← pow_add]
  rw [hstep1, sum_range_sum_range_swap]
  have hstep2 :
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc m n,
          ((-1 : ℝ) ^ m * (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) *
            (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) * qBinom (q : ℝ) j m) *
            y m =
        ∑ m ∈ Finset.range (n + 1), ((-1 : ℝ) ^ m * gamma q m n) * y m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc ∑ j ∈ Finset.Icc m n,
          ((-1 : ℝ) ^ m * (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) *
            (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) * qBinom (q : ℝ) j m) *
            y m
        = ((-1 : ℝ) ^ m * y m) *
            ∑ j ∈ Finset.Icc m n,
              (∏ ν ∈ Finset.range j, ((q : ℝ) ^ j - (q : ℝ) ^ ν)⁻¹) *
                (q : ℝ) ^ (Nat.choose j 2 + Nat.choose (j - m) 2) * qBinom (q : ℝ) j m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ((-1 : ℝ) ^ m * gamma q m n) * y m := by rw [gamma_def]; ring
  rw [hstep2]
  have hstep3 :
      ∑ m ∈ Finset.range (n + 1), ((-1 : ℝ) ^ m * gamma q m n) * y m =
        ∑ ℓ ∈ Finset.range (r' + 1),
          ((n - ℓ).choose (r' - ℓ) : ℝ) *
            ∑ m ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ m * (C.extensionWeightDistribution m ℓ : ℝ) * gamma q m n := by
    have hmul : ∀ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ m * gamma q m n) * y m =
          ∑ ℓ ∈ Finset.range (r' + 1),
            ((n - ℓ).choose (r' - ℓ) : ℝ) *
              ((-1 : ℝ) ^ m * (C.extensionWeightDistribution m ℓ : ℝ) * gamma q m n) := by
      intro m _
      dsimp only [y]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hstep3, range_succ_eq_Icc_zero r', range_succ_eq_Icc_zero n]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ n - r := (Finset.mem_Icc.mp hℓ).2
  have hsymm : (n - ℓ).choose (r' - ℓ) = (n - ℓ).choose r := by
    have hsub : n - ℓ - (r' - ℓ) = r := by dsimp only [r']; omega
    rw [← Nat.choose_symm (by dsimp only [r']; omega : r' - ℓ ≤ n - ℓ), hsub]
  rw [hsymm]

/-- **Theorem (`expectation_weight_distr`)**: for any nonzero linear code `C ≤ ι → F` of length
`n = Fintype.card ι`, dimension `k = Module.finrank F C`, and minimum distance
`d = (C : Set (ι → F)).hammingMinDist`,
$$\mathbb{E}[\mathcal{C}] = n(H_n - H_{d-1}) - \sum_{r=k}^{n-d} \frac{1}{\binom{n-1}{r}}
  \sum_{\ell=0}^{n-r} \binom{n-\ell}{r} \sum_{m=0}^n (-1)^m
  W_\ell(\mathcal{C} \otimes_{\mathbb{F}_q} \mathbb{F}_{q^m}) \gamma(q, m, n).$$ -/
theorem expectedCoverageDepth_eq_sum_extensionWeightDistribution {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι] {C : LinearCode F ι} (hC : C ≠ ⊥) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic ((C : Set (ι → F)).hammingMinDist - 1) : ℝ)) -
        ∑ r ∈ Finset.Icc (Module.finrank F C)
            (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
          (((Fintype.card ι - 1).choose r : ℕ) : ℝ)⁻¹ *
            ∑ ℓ ∈ Finset.Icc 0 (Fintype.card ι - r),
              (((Fintype.card ι - ℓ).choose r : ℕ) : ℝ) *
                ∑ m ∈ Finset.Icc 0 (Fintype.card ι),
                  (-1 : ℝ) ^ m * (C.extensionWeightDistribution m ℓ : ℝ) *
                    gamma (Fintype.card F) m (Fintype.card ι) := by
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha_sub_hammingMinDist hC]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ Fintype.card ι := by
    have h := (Finset.mem_Icc.mp hr).2
    omega
  rw [alpha_eq_sum_extensionWeightDistribution C hr_le, div_eq_inv_mul]

end MainTheorem

end Papers.arxiv_2603_06489
