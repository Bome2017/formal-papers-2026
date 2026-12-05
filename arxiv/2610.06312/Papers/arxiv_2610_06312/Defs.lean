module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Zhiyuan Guo, Hongju Li, Yuying
   Man, "Cryptanalysis of a Class of Ideal Secret Sharing Schemes Based on the CRT for
   Polynomial Rings", arXiv:2610.06312 (v1), https://arxiv.org/abs/2610.06312. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Cryptography.AccessStructure.Compartmented
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2610_06312.PolynomialCRT

/-!
# Definitions, Public Parameters, and Share Construction for the Scheme of Yang et al.

This module defines the public parameters, secret and randomness spaces, share distribution
operators, reconstruction operators, and public-board coalition reconstruction predicate for the
compartmented secret sharing scheme of Yang et al. reviewed in Section III (`\label{Sec: review}`)
of Jian Ding, Zhiyuan Guo, Hongju Li, and Yuying Man, *"Cryptanalysis of a Class of Ideal Secret
Sharing Schemes Based on the CRT for Polynomial Rings"* (`arXiv:2610.06312v1`).

## Main declarations

- `Papers.«arxiv-2610.06312».prefixDegreeSum`, `Papers.«arxiv-2610.06312».suffixDegreeSum`,
  `Papers.«arxiv-2610.06312».prefixDegreeSum_le_sum_of_card_ge`,
  `Papers.«arxiv-2610.06312».sum_le_suffixDegreeSum_of_card_lt`:
  monotone-sequence extremal sum bounds used in Lemma 2(ii) and Section IV.B.
- `Papers.«arxiv-2610.06312».YangParameters`:
  public parameters (`cs : SecretSharing.CompartmentedAccessStructure (Fin n) (Fin q)`, `2 ≤ q`,
  `1 ≤ d₀`, pairwise coprime participant moduli `m θ` coprime to `x ^ d₀`, monotone degrees, and
  Step 2(iii)–(iv) degree inequalities).
- `Papers.«arxiv-2610.06312».YangParameters.SecretSpace`,
  `Papers.«arxiv-2610.06312».YangParameters.secretFinset`,
  `Papers.«arxiv-2610.06312».YangParameters.RandomSpace`,
  `Papers.«arxiv-2610.06312».YangDeal`:
  canonical Mathlib `Polynomial.degreeLT K params.d₀` secret space, finite dealer randomness space,
  and full valid deal structures for Section III Steps 4–8.
- `Papers.«arxiv-2610.06312».YangDeal.globalPiecePoly`,
  `Papers.«arxiv-2610.06312».YangDeal.compartmentSecretPoly`,
  `Papers.«arxiv-2610.06312».YangDeal.globalSecretPoly`,
  `Papers.«arxiv-2610.06312».YangDeal.privateShare`,
  `Papers.«arxiv-2610.06312».YangDeal.publicShare`,
  `Papers.«arxiv-2610.06312».YangDeal.leakagePoly`,
  `Papers.«arxiv-2610.06312».YangParameters.reconstructSecret`,
  `Papers.«arxiv-2610.06312».YangParameters.CanReconstructWithPublicBoard`:
  share distribution, public board, reconstruction algorithms, and public-board reconstructibility.

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section II–III, lines 86–147 (`\label{def: CSS}`, `\label{Sec: review}`):
    `YangParameters`, `YangParameters.SecretSpace`, `YangParameters.RandomSpace`, `YangDeal`,
    `YangDeal.globalPiecePoly`, `YangDeal.compartmentSecretPoly`, `YangDeal.globalSecretPoly`,
    `YangDeal.privateShare`, `YangDeal.publicShare`, `YangParameters.reconstructSecret`.
  - Section IV.A, lines 188 & 232–240 (`\label{le: leakage}`, `\label{Th: attack}`):
    `YangDeal.leakagePoly`, `YangParameters.CanReconstructWithPublicBoard`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

/-! ### 1. Monotone Sequence Prefix and Suffix Sum Bounds -/

/-- The prefix sum $\sum_{\theta=1}^k d_\theta$ of the first $k$ values of $d : \mathrm{Fin}\, n \to
\mathbb{N}$. -/
@[expose] def prefixDegreeSum {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ θ ∈ univ.filter (fun θ : Fin n ↦ θ.1 < k), d θ

/-- Definitional unfolding of `prefixDegreeSum`. -/
theorem prefixDegreeSum_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    prefixDegreeSum d k = ∑ θ ∈ univ.filter (fun θ : Fin n ↦ θ.1 < k), d θ :=
  rfl

/-- Evaluating `prefixDegreeSum` at `0` gives `0`. -/
@[simp]
theorem prefixDegreeSum_zero {n : ℕ} (d : Fin n → ℕ) :
    prefixDegreeSum d 0 = 0 := by
  simp [prefixDegreeSum_def]

/-- The suffix sum $\sum_{\theta = n - k + 2}^n d_\theta$ of the last $k - 1$ values of
$d : \mathrm{Fin}\, n \to \mathbb{N}$ (Step 2(iii)–(iv) of Section III, lines 122–123). -/
@[expose] def suffixDegreeSum {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ θ ∈ univ.filter (fun θ : Fin n ↦ n - (k - 1) ≤ θ.1), d θ

/-- Definitional unfolding of `suffixDegreeSum`. -/
theorem suffixDegreeSum_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    suffixDegreeSum d k = ∑ θ ∈ univ.filter (fun θ : Fin n ↦ n - (k - 1) ≤ θ.1), d θ :=
  rfl

/-- `prefixDegreeSum d` is monotone in the threshold $k$. -/
theorem prefixDegreeSum_mono {n : ℕ} (d : Fin n → ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixDegreeSum d k₁ ≤ prefixDegreeSum d k₂ := by
  apply sum_le_sum_of_subset
  intro θ hθ
  rw [mem_filter] at hθ ⊢
  exact ⟨hθ.1, lt_of_lt_of_le hθ.2 hk⟩

/-- For any $k : \mathbb{N}$, $\{\theta \in \mathrm{Fin}\, n : \theta.1 < k\}$ has cardinality
at most $k$. -/
theorem card_filter_val_lt_le (n k : ℕ) :
    (univ.filter (fun θ : Fin n ↦ θ.1 < k)).card ≤ k := by
  calc
    (univ.filter (fun θ : Fin n ↦ θ.1 < k)).card
      ≤ (range k).card := by
        refine card_le_card_of_injOn (fun θ : Fin n ↦ θ.1)
          (fun θ hθ ↦ ?_) (fun θ₁ _ θ₂ _ h ↦ ?_)
        · rw [mem_coe, mem_filter] at hθ
          exact mem_coe.mpr (mem_range.mpr hθ.2)
        · exact Fin.ext h
    _ = k := card_range k

/-- If $d : \mathrm{Fin}\, n \to \mathbb{N}$ is monotone and $\mathcal{X} \subseteq
\mathrm{Fin}\, n$ has $\lvert\mathcal{X}\rvert \ge k$, then
$\sum_{\theta=1}^k d_\theta \le \sum_{\theta \in \mathcal{X}} d_\theta$. -/
theorem prefixDegreeSum_le_sum_of_card_ge {n : ℕ} {d : Fin n → ℕ} (hmono : Monotone d)
    {X : Finset (Fin n)} {k : ℕ} (hk : k ≤ X.card) :
    prefixDegreeSum d k ≤ ∑ θ ∈ X, d θ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hX_le : X.card ≤ n := by
      have h := card_le_card (subset_univ X)
      rwa [card_fin] at h
    have hkn : k - 1 < n := by omega
    let p₀ : Fin n := ⟨k - 1, hkn⟩
    let P : Finset (Fin n) := univ.filter (fun θ : Fin n ↦ θ.1 < k)
    have hP_card : P.card ≤ X.card := (card_filter_val_lt_le n k).trans hk
    have hcard_diff : (P \ X).card ≤ (X \ P).card := by
      have h1 : (P ∩ X).card + (P \ X).card = P.card := card_inter_add_card_sdiff P X
      have h2 : (X ∩ P).card + (X \ P).card = X.card := card_inter_add_card_sdiff X P
      rw [inter_comm] at h2
      omega
    have hle_P : ∑ θ ∈ P \ X, d θ ≤ (P \ X).card * d p₀ := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul (P \ X) d (d p₀) fun θ hθ ↦ ?_
      have hθP : θ.1 < k := by
        have hmem := (mem_sdiff.mp hθ).1
        simpa [P] using hmem
      have hθ_le : θ ≤ p₀ := Fin.le_def.mpr (by dsimp [p₀]; omega)
      exact hmono hθ_le
    have hle_X : (X \ P).card * d p₀ ≤ ∑ θ ∈ X \ P, d θ := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum (X \ P) d (d p₀) fun θ hθ ↦ ?_
      have hθP : ¬ θ.1 < k := by
        have hmem := (mem_sdiff.mp hθ).2
        simpa [P] using hmem
      have hp₀_le : p₀ ≤ θ := Fin.le_def.mpr (by dsimp [p₀]; omega)
      exact hmono hp₀_le
    have hmid : (P \ X).card * d p₀ ≤ (X \ P).card * d p₀ :=
      Nat.mul_le_mul_right (d p₀) hcard_diff
    have hdiff_sum : ∑ θ ∈ P \ X, d θ ≤ ∑ θ ∈ X \ P, d θ :=
      hle_P.trans (hmid.trans hle_X)
    have hsumP : ∑ θ ∈ P, d θ = ∑ θ ∈ P \ X, d θ + ∑ θ ∈ P ∩ X, d θ := by
      conv_lhs => rw [← sdiff_union_inter P X]
      exact sum_union (disjoint_sdiff_inter P X)
    have hsumX : ∑ θ ∈ X, d θ = ∑ θ ∈ X \ P, d θ + ∑ θ ∈ P ∩ X, d θ := by
      conv_lhs => rw [← sdiff_union_inter X P]
      rw [sum_union (disjoint_sdiff_inter X P), inter_comm]
    change ∑ θ ∈ P, d θ ≤ ∑ θ ∈ X, d θ
    rw [hsumP, hsumX]
    exact Nat.add_le_add_right hdiff_sum _

/-- If $d : \mathrm{Fin}\, n \to \mathbb{N}$ is monotone, $k \le n$, and
$\mathcal{X} \subseteq \mathrm{Fin}\, n$ has $\lvert\mathcal{X}\rvert < k$, then
$\sum_{\theta \in \mathcal{X}} d_\theta \le \sum_{\theta = n - k + 2}^n d_\theta$. -/
theorem sum_le_suffixDegreeSum_of_card_lt {n : ℕ} {d : Fin n → ℕ} (hmono : Monotone d)
    {X : Finset (Fin n)} {k : ℕ} (hkn : k ≤ n) (hk : X.card < k) :
    ∑ θ ∈ X, d θ ≤ suffixDegreeSum d k := by
  rcases eq_empty_or_nonempty X with rfl | hXne
  · simp
  · have hX_pos : 0 < X.card := card_pos.mpr hXne
    have hkn1 : n - (k - 1) < n := by omega
    let p₁ : Fin n := ⟨n - (k - 1), hkn1⟩
    let S : Finset (Fin n) := univ.filter (fun θ : Fin n ↦ n - (k - 1) ≤ θ.1)
    let P : Finset (Fin n) := univ.filter (fun θ : Fin n ↦ θ.1 < n - (k - 1))
    have hdisj_PS : Disjoint P S := by
      rw [disjoint_filter]
      intro θ _ hlt hge
      omega
    have hunion_PS : P ∪ S = univ := by
      ext θ
      simp only [P, S, mem_union, mem_filter, mem_univ, true_and]
      exact iff_true_intro (lt_or_ge θ.1 (n - (k - 1)))
    have hcard_PS : P.card + S.card = n := by
      rw [← card_union_of_disjoint hdisj_PS, hunion_PS, card_fin]
    have hP_le : P.card ≤ n - (k - 1) := card_filter_val_lt_le n (n - (k - 1))
    have hX_le_S : X.card ≤ S.card := by omega
    have hcard_diff : (X \ S).card ≤ (S \ X).card := by
      have h1 : (X ∩ S).card + (X \ S).card = X.card := card_inter_add_card_sdiff X S
      have h2 : (S ∩ X).card + (S \ X).card = S.card := card_inter_add_card_sdiff S X
      rw [inter_comm] at h2
      omega
    have hle_X : ∑ θ ∈ X \ S, d θ ≤ (X \ S).card * d p₁ := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul (X \ S) d (d p₁) fun θ hθ ↦ ?_
      have hθS : ¬ n - (k - 1) ≤ θ.1 := by
        have hmem := (mem_sdiff.mp hθ).2
        simpa [S] using hmem
      have hθ_le : θ ≤ p₁ := Fin.le_def.mpr (by dsimp [p₁]; omega)
      exact hmono hθ_le
    have hle_S : (S \ X).card * d p₁ ≤ ∑ θ ∈ S \ X, d θ := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum (S \ X) d (d p₁) fun θ hθ ↦ ?_
      have hθS : n - (k - 1) ≤ θ.1 := by
        have hmem := (mem_sdiff.mp hθ).1
        simpa [S] using hmem
      have hp₁_le : p₁ ≤ θ := Fin.le_def.mpr (by dsimp [p₁]; omega)
      exact hmono hp₁_le
    have hmid : (X \ S).card * d p₁ ≤ (S \ X).card * d p₁ :=
      Nat.mul_le_mul_right (d p₁) hcard_diff
    have hdiff_sum : ∑ θ ∈ X \ S, d θ ≤ ∑ θ ∈ S \ X, d θ :=
      hle_X.trans (hmid.trans hle_S)
    have hsumX : ∑ θ ∈ X, d θ = ∑ θ ∈ X \ S, d θ + ∑ θ ∈ X ∩ S, d θ := by
      conv_lhs => rw [← sdiff_union_inter X S]
      exact sum_union (disjoint_sdiff_inter X S)
    have hsumS : ∑ θ ∈ S, d θ = ∑ θ ∈ S \ X, d θ + ∑ θ ∈ X ∩ S, d θ := by
      conv_lhs => rw [← sdiff_union_inter S X]
      rw [sum_union (disjoint_sdiff_inter S X), inter_comm]
    change ∑ θ ∈ X, d θ ≤ ∑ θ ∈ S, d θ
    rw [hsumX, hsumS]
    exact Nat.add_le_add_right hdiff_sum _

/-! ### 2. Public Parameters of the Scheme of Yang et al. (Section III) -/

/-- **Public parameters of the compartmented secret sharing scheme of Yang et al.**
(Section II lines 100 & 111 and Section III Steps 1–3, lines 115–125). -/
@[ext]
structure YangParameters (n q : ℕ) (K : Type*) [Field K] where
  /-- The underlying compartmented access structure with lower bounds $\Gamma_L$. -/
  cs : CompartmentedAccessStructure (Fin n) (Fin q)
  /-- Standing assumption $q \ge 2$ (lines 100 and 111). -/
  two_le_q : 2 ≤ q
  /-- The degree parameter $d_0 \ge 1$ of the secret modulus $m_0(x) = x^{d_0}$. -/
  d₀ : ℕ
  /-- The participant moduli $m_\theta(x) \in K[x]$ for $\theta \in \mathrm{Fin}\, n$. -/
  m : Fin n → K[X]
  /-- Step 1: $d_0 \ge 1$. -/
  one_le_d₀ : 1 ≤ d₀
  /-- Step 2: the participant moduli $m_\theta(x)$ ($\theta \in [n]$) are pairwise coprime. -/
  pairwise_coprime_m : Pairwise (fun θ₁ θ₂ ↦ IsCoprime (m θ₁) (m θ₂))
  /-- Step 2(i): $m_0(x) = x^{d_0}$ and $m_\theta(x)$ are coprime for all $\theta \in [n]$. -/
  coprime_X_pow_m : ∀ θ : Fin n, IsCoprime ((X : K[X]) ^ d₀) (m θ)
  /-- Step 2(ii): $d_0 \le d_\theta$ for all $\theta \in [n]$, where
  $d_\theta = \deg(m_\theta(x))$. -/
  d₀_le_natDegree_m : ∀ θ : Fin n, d₀ ≤ (m θ).natDegree
  /-- Step 2(ii): $d_1 \le d_2 \le \cdots \le d_n$. -/
  monotone_natDegree_m : Monotone (fun θ : Fin n ↦ (m θ).natDegree)
  /-- Step 2(iii):
  $d_0 + \sum_{\theta^{(i)} = n - t_i + 2}^n d_{\theta^{(i)}} \le
  \sum_{\theta^{(i)} = 1}^{t_i} d_{\theta^{(i)}}$ for all $i \in [q]$. -/
  compartment_degree_ineq :
    ∀ i : Fin q,
      d₀ + suffixDegreeSum (fun θ ↦ (m θ).natDegree) (cs.compartmentThreshold i) ≤
        prefixDegreeSum (fun θ ↦ (m θ).natDegree) (cs.compartmentThreshold i)
  /-- Step 2(iv):
  $d_0 + \sum_{\theta = n - t + 2}^n d_\theta \le \sum_{\theta = 1}^t d_\theta$. -/
  global_degree_ineq :
    d₀ + suffixDegreeSum (fun θ ↦ (m θ).natDegree) cs.globalThreshold ≤
      prefixDegreeSum (fun θ ↦ (m θ).natDegree) cs.globalThreshold

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-- There are at least two compartments (`2 ≤ Fintype.card (Fin q)`). -/
theorem two_le_card_q (params : YangParameters n q K) : 2 ≤ Fintype.card (Fin q) := by
  rw [Fintype.card_fin]
  exact params.two_le_q

/-- Every compartment $u \in [q]$ has a distinct compartment $w \ne u$. -/
theorem exists_ne_compartment (params : YangParameters n q K) (u : Fin q) :
    ∃ w : Fin q, w ≠ u :=
  CompartmentedAccessStructure.exists_ne_compartment params.two_le_card_q u

/-- The number of participants $n$ is strictly positive (`0 < n`), hence `Fin n` is nonempty. -/
theorem n_pos (params : YangParameters n q K) : 0 < n := by
  have hq : 0 < q := by
    have := params.two_le_q
    omega
  let u₀ : Fin q := ⟨0, hq⟩
  have hle : params.cs.compartmentThreshold u₀ ≤ n := by
    simpa [Fintype.card_fin] using
      (params.cs.compartmentThreshold_le_globalThreshold u₀).trans params.cs.globalThreshold_le
  exact (params.cs.compartmentThreshold_pos u₀).trans_le hle

/-- The global threshold satisfies `params.cs.globalThreshold ≤ n`. -/
theorem globalThreshold_le_n : params.cs.globalThreshold ≤ n := by
  simpa [Fintype.card_fin] using params.cs.globalThreshold_le

/-- The compartment size satisfies `params.cs.compartmentSize u ≤ n`. -/
theorem compartmentSize_le_n (u : Fin q) : params.cs.compartmentSize u ≤ n := by
  simpa [Fintype.card_fin] using params.cs.compartmentSize_le u

/-- The secret modulus $m_0(x) = x^{d_0} \in K[x]$ (Section III, Step 1, line 117). -/
@[expose] noncomputable def m₀ : K[X] :=
  (X : K[X]) ^ params.d₀

/-- Definitional unfolding of `YangParameters.m₀`. -/
theorem m₀_def : params.m₀ = (X : K[X]) ^ params.d₀ := rfl

/-- The secret modulus $m_0(x) = x^{d_0}$ is nonzero. -/
theorem m₀_ne_zero : params.m₀ ≠ 0 :=
  X_pow_ne_zero params.d₀

/-- The degree of $m_0(x) = x^{d_0}$ is $d_0$. -/
@[simp]
theorem degree_m₀ : params.m₀.degree = (params.d₀ : WithBot ℕ) := by
  simp [m₀_def]

/-- The natural degree of $m_0(x) = x^{d_0}$ is $d_0$. -/
@[simp]
theorem natDegree_m₀ : params.m₀.natDegree = params.d₀ := by
  simp [m₀_def]

/-- The degree $d_\theta = \deg(m_\theta(x))$ of participant $\theta$'s modulus $m_\theta(x)$
(Section III, Step 2, line 118). -/
@[expose] def d (θ : Fin n) : ℕ :=
  (params.m θ).natDegree

/-- Definitional unfolding of `YangParameters.d`. -/
theorem d_def (θ : Fin n) : params.d θ = (params.m θ).natDegree := rfl

/-- Every participant modulus degree satisfies $1 \le d_\theta$. -/
theorem one_le_d (θ : Fin n) : 1 ≤ params.d θ :=
  params.one_le_d₀.trans (params.d₀_le_natDegree_m θ)

/-- Every participant modulus $m_\theta(x)$ is nonzero. -/
theorem m_ne_zero (θ : Fin n) : params.m θ ≠ 0 := by
  intro h0
  have h1 := params.one_le_d θ
  rw [d_def, h0, natDegree_zero] at h1
  omega

/-- The degree of $m_\theta(x)$ in $\mathrm{WithBot}\, \mathbb{N}$ equals $(d_\theta :
\mathrm{WithBot}\, \mathbb{N})$. -/
@[simp]
theorem degree_m (θ : Fin n) : (params.m θ).degree = (params.d θ : WithBot ℕ) :=
  degree_eq_natDegree (params.m_ne_zero θ)

/-- Pairwise coprimality of $(m_\theta(x))_{\theta \in \mathcal{X}}$ on any subset
$\mathcal{X} \subseteq [n]$. -/
theorem pairwise_coprime_on (X : Finset (Fin n)) :
    Set.Pairwise (X : Set (Fin n)) (fun θ₁ θ₂ ↦ IsCoprime (params.m θ₁) (params.m θ₂)) :=
  fun _ _ _ _ hne ↦ params.pairwise_coprime_m hne

/-- The subset product modulus $M_{\mathcal{X}}(x) = \prod_{\theta \in \mathcal{X}} m_\theta(x)$
for $\mathcal{X} \subseteq [n]$ (Section IV.A, line 154). -/
@[expose] noncomputable def subsetModulus (X : Finset (Fin n)) : K[X] :=
  crtModulusProd X params.m

/-- Definitional unfolding of `YangParameters.subsetModulus`. -/
theorem subsetModulus_def (X : Finset (Fin n)) :
    params.subsetModulus X = crtModulusProd X params.m := rfl

/-- The total degree $D_{\mathcal{X}} = \sum_{\theta \in \mathcal{X}} d_\theta =
\deg(M_{\mathcal{X}}(x))$ for $\mathcal{X} \subseteq [n]$ (Section IV.A, line 154). -/
@[expose] def subsetDegree (X : Finset (Fin n)) : ℕ :=
  ∑ θ ∈ X, params.d θ

/-- Definitional unfolding of `YangParameters.subsetDegree`. -/
theorem subsetDegree_def (X : Finset (Fin n)) :
    params.subsetDegree X = ∑ θ ∈ X, params.d θ := rfl

/-- For any $\mathcal{X} \subseteq [n]$, $\deg(M_{\mathcal{X}}(x)) = D_{\mathcal{X}}$ in
$\mathrm{WithBot}\, \mathbb{N}$. -/
@[simp]
theorem degree_subsetModulus (X : Finset (Fin n)) :
    (params.subsetModulus X).degree = (params.subsetDegree X : WithBot ℕ) :=
  degree_crtModulusProd fun θ _ ↦ params.m_ne_zero θ

/-- For disjoint subsets $\mathcal{X}, \mathcal{Y} \subseteq [n]$,
$D_{\mathcal{X} \cup \mathcal{Y}} = D_{\mathcal{X}} + D_{\mathcal{Y}}$. -/
theorem subsetDegree_union_of_disjoint {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) :
    params.subsetDegree (X ∪ Y) = params.subsetDegree X + params.subsetDegree Y :=
  sum_union hdisj

/-- The compartment degree threshold $T_u = \sum_{\theta=1}^{t_u} d_\theta$ for $u \in [q]$
(Section IV.A, line 155). -/
@[expose] def compartmentDegreeThreshold (u : Fin q) : ℕ :=
  prefixDegreeSum params.d (params.cs.compartmentThreshold u)

/-- Definitional unfolding of `YangParameters.compartmentDegreeThreshold`. -/
theorem compartmentDegreeThreshold_def (u : Fin q) :
    params.compartmentDegreeThreshold u =
      prefixDegreeSum params.d (params.cs.compartmentThreshold u) := rfl

/-- The global degree threshold $T = \sum_{\theta=1}^t d_\theta$ (Section IV.A, line 155). -/
@[expose] def globalDegreeThreshold : ℕ :=
  prefixDegreeSum params.d params.cs.globalThreshold

/-- Definitional unfolding of `YangParameters.globalDegreeThreshold`. -/
theorem globalDegreeThreshold_def :
    params.globalDegreeThreshold = prefixDegreeSum params.d params.cs.globalThreshold := rfl

/-- From Step 2(iii), $d_0 \le T_u$ for every $u \in [q]$. -/
theorem d₀_le_compartmentDegreeThreshold (u : Fin q) :
    params.d₀ ≤ params.compartmentDegreeThreshold u :=
  Nat.le_add_right _ _ |>.trans (params.compartment_degree_ineq u)

/-- From Step 2(iv), $d_0 \le T$. -/
theorem d₀_le_globalDegreeThreshold :
    params.d₀ ≤ params.globalDegreeThreshold :=
  Nat.le_add_right _ _ |>.trans params.global_degree_ineq

/-! ### 3. Secret Space, Randomness Space, and Valid Deals (Section III Steps 4–8) -/

/-- Membership in the secret space
$\mathcal{S} = \{g(x) \in K[x] : \deg(g(x)) < d_0\}$ (Section III, Step 4, line 126). -/
@[expose] def IsInSecretSpace (g : K[X]) : Prop :=
  g ∈ Polynomial.degreeLT K params.d₀

/-- Definitional unfolding of `YangParameters.IsInSecretSpace`. -/
theorem isInSecretSpace_def (g : K[X]) :
    params.IsInSecretSpace g = (g ∈ Polynomial.degreeLT K params.d₀) := rfl

/-- Degree characterization of `YangParameters.IsInSecretSpace`. -/
@[simp, grind =]
theorem isInSecretSpace_iff {g : K[X]} :
    params.IsInSecretSpace g ↔ g.degree < (params.d₀ : WithBot ℕ) :=
  Polynomial.mem_degreeLT

/-- The canonical Mathlib submodule carrier
`Polynomial.degreeLT K params.d₀` representing $\mathcal{S} = \{g \in K[x] : \deg(g) < d_0\}$. -/
abbrev SecretSpace : Type _ :=
  Polynomial.degreeLT K params.d₀

/-- The secret space $\mathcal{S} = \{g \in K[x] : \deg(g) < d_0\}$ is nontrivial since
$d_0 \ge 1$ and $0 \ne 1$ in $K[x]$. -/
theorem nontrivial_secretSpace : Nontrivial params.SecretSpace := by
  refine ⟨0, ⟨1, ?_⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  rw [Polynomial.mem_degreeLT, degree_one]
  exact WithBot.coe_lt_coe.mpr params.one_le_d₀

/-- When `K` is finite, the finite set of all secrets in `params.SecretSpace`, constructed via
`Polynomial.degreeLTEquiv K params.d₀`. -/
@[expose] noncomputable def secretFinset [Fintype K] :
    Finset params.SecretSpace :=
  (univ : Finset (Fin params.d₀ → K)).map
    (Polynomial.degreeLTEquiv K params.d₀).symm.toEquiv.toEmbedding

/-- Definitional unfolding of `YangParameters.secretFinset`. -/
theorem secretFinset_def [Fintype K] :
    params.secretFinset =
      (univ : Finset (Fin params.d₀ → K)).map
        (Polynomial.degreeLTEquiv K params.d₀).symm.toEquiv.toEmbedding := rfl

/-- Every element of `params.SecretSpace` belongs to `params.secretFinset`. -/
@[simp]
theorem mem_secretFinset [Fintype K] (s : params.SecretSpace) :
    s ∈ params.secretFinset := by
  rw [secretFinset_def, mem_map]
  refine ⟨Polynomial.degreeLTEquiv K params.d₀ s, mem_univ _, ?_⟩
  exact (Polynomial.degreeLTEquiv K params.d₀).symm_apply_apply s

/-- The cardinality of $\mathcal{S}$ over a finite field $K$ is $\lvert K\rvert^{d_0}$. -/
@[simp]
theorem card_secretFinset [Fintype K] :
    params.secretFinset.card = (Fintype.card K) ^ params.d₀ := by
  rw [secretFinset_def, card_map, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- For any finite field $K$, `params.secretFinset` is nonempty. -/
theorem secretFinset_nonempty [Fintype K] :
    params.secretFinset.Nonempty :=
  ⟨0, params.mem_secretFinset 0⟩

/-- For any finite field $K$, $\lvert\mathcal{S}\rvert = \lvert K\rvert^{d_0} \ge 2$. -/
theorem two_le_card_secretFinset [Fintype K] :
    2 ≤ params.secretFinset.card := by
  rw [card_secretFinset]
  have hK : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
    omega
  have hpow : 2 ^ params.d₀ ≤ (Fintype.card K) ^ params.d₀ :=
    Nat.pow_le_pow_left hK params.d₀
  have h2 : 2 ≤ 2 ^ params.d₀ := by
    have hd₀ : params.d₀ ≠ 0 := by
      have := params.one_le_d₀
      omega
    exact Nat.le_self_pow hd₀ 2
  exact h2.trans hpow

/-- The dealer randomness space $\mathcal{R}$ in Steps 5–7 of the Share Distribution Phase
(Section III, lines 127–131), built directly from canonical `Polynomial.degreeLT` submodules. -/
@[ext]
structure RandomSpace where
  /-- Step 5: the $q$ piece polynomials $s_1(x), \ldots, s_q(x) \in \mathcal{S}$. -/
  piecePoly : Fin q → Polynomial.degreeLT K params.d₀
  /-- Step 6: the compartment mask polynomials $\alpha'_u(x) \in \mathcal{G}'_u$ ($u \in [q]$). -/
  compartmentMask :
    ∀ u : Fin q, Polynomial.degreeLT K (params.compartmentDegreeThreshold u - params.d₀)
  /-- Step 7: the global mask polynomial $\alpha'_{q+1}(x) \in \mathcal{G}'_{q+1}$. -/
  globalMask : Polynomial.degreeLT K (params.globalDegreeThreshold - params.d₀)

/-- Zero polynomials inhabit `params.RandomSpace`. -/
instance instNonemptyRandomSpace : Nonempty params.RandomSpace :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, 0⟩⟩

/-- Canonical equivalence between `params.RandomSpace` and coefficient tuples over $K$. -/
noncomputable def randomSpaceEquiv :
    params.RandomSpace ≃
      (Fin q → (Fin params.d₀ → K)) ×
      ((u : Fin q) → (Fin (params.compartmentDegreeThreshold u - params.d₀) → K)) ×
      (Fin (params.globalDegreeThreshold - params.d₀) → K) where
  toFun r :=
    (fun u ↦ Polynomial.degreeLTEquiv K params.d₀ (r.piecePoly u),
     fun u ↦ Polynomial.degreeLTEquiv K
       (params.compartmentDegreeThreshold u - params.d₀) (r.compartmentMask u),
     Polynomial.degreeLTEquiv K (params.globalDegreeThreshold - params.d₀) r.globalMask)
  invFun t :=
    ⟨fun u ↦ (Polynomial.degreeLTEquiv K params.d₀).symm (t.1 u),
     fun u ↦ (Polynomial.degreeLTEquiv K
       (params.compartmentDegreeThreshold u - params.d₀)).symm (t.2.1 u),
     (Polynomial.degreeLTEquiv K (params.globalDegreeThreshold - params.d₀)).symm t.2.2⟩
  left_inv r := by
    refine RandomSpace.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_) ?_
    · exact (Polynomial.degreeLTEquiv K params.d₀).symm_apply_apply (r.piecePoly u)
    · exact (Polynomial.degreeLTEquiv K
        (params.compartmentDegreeThreshold u - params.d₀)).symm_apply_apply (r.compartmentMask u)
    · exact (Polynomial.degreeLTEquiv K
        (params.globalDegreeThreshold - params.d₀)).symm_apply_apply r.globalMask
  right_inv t := by
    refine Prod.ext (funext fun u ↦ ?_) (Prod.ext (funext fun u ↦ ?_) ?_)
    · simp
    · simp
    · simp

/-- When `K` is a finite field, `params.RandomSpace` is finite (`Fintype`). -/
noncomputable instance instFintypeRandomSpace [Fintype K] :
    Fintype params.RandomSpace :=
  Fintype.ofEquiv _ params.randomSpaceEquiv.symm

end YangParameters

/-- **Dealer secret and random polynomials in the Share Distribution Phase of Yang et al.**
(Section III, Steps 4–7, lines 126–131). -/
@[ext]
structure YangDeal {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K) where
  /-- Step 4: the secret polynomial $s(x) \in \mathcal{S}$. -/
  secret : K[X]
  /-- Step 5: the $q$ piece polynomials $s_1(x), \ldots, s_q(x) \in \mathcal{S}$. -/
  piecePoly : Fin q → K[X]
  /-- Step 6: the compartment mask polynomials $\alpha'_u(x) \in \mathcal{G}'_u$ ($u \in [q]$). -/
  compartmentMask : Fin q → K[X]
  /-- Step 7: the global mask polynomial $\alpha'_{q+1}(x) \in \mathcal{G}'_{q+1}$. -/
  globalMask : K[X]
  /-- Step 4: $\deg(s(x)) < d_0$. -/
  degree_secret_lt : secret.degree < (params.d₀ : WithBot ℕ)
  /-- Step 5: $\deg(s_u(x)) < d_0$ for all $u \in [q]$. -/
  degree_piecePoly_lt : ∀ u : Fin q, (piecePoly u).degree < (params.d₀ : WithBot ℕ)
  /-- Step 6: $\deg(\alpha'_u(x)) < T_u - d_0$ for all $u \in [q]$. -/
  degree_compartmentMask_lt :
    ∀ u : Fin q,
      (compartmentMask u).degree <
        ((params.compartmentDegreeThreshold u - params.d₀ : ℕ) : WithBot ℕ)
  /-- Step 7: $\deg(\alpha'_{q+1}(x)) < T - d_0$. -/
  degree_globalMask_lt :
    globalMask.degree < ((params.globalDegreeThreshold - params.d₀ : ℕ) : WithBot ℕ)

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-- Assemble a `YangDeal params` from a secret $s \in \mathcal{S}$ and random input
$r \in \mathcal{R}$. -/
@[expose] noncomputable def toDeal (s : params.SecretSpace) (r : params.RandomSpace) :
    YangDeal params where
  secret := s.1
  piecePoly u := (r.piecePoly u).1
  compartmentMask u := (r.compartmentMask u).1
  globalMask := r.globalMask.1
  degree_secret_lt := Polynomial.mem_degreeLT.mp s.2
  degree_piecePoly_lt u := Polynomial.mem_degreeLT.mp (r.piecePoly u).2
  degree_compartmentMask_lt u := Polynomial.mem_degreeLT.mp (r.compartmentMask u).2
  degree_globalMask_lt := Polynomial.mem_degreeLT.mp r.globalMask.2

@[simp]
theorem toDeal_secret (s : params.SecretSpace) (r : params.RandomSpace) :
    (params.toDeal s r).secret = s.1 := rfl

@[simp]
theorem toDeal_piecePoly (s : params.SecretSpace) (r : params.RandomSpace) (u : Fin q) :
    (params.toDeal s r).piecePoly u = (r.piecePoly u).1 := rfl

@[simp]
theorem toDeal_compartmentMask (s : params.SecretSpace) (r : params.RandomSpace) (u : Fin q) :
    (params.toDeal s r).compartmentMask u = (r.compartmentMask u).1 := rfl

@[simp]
theorem toDeal_globalMask (s : params.SecretSpace) (r : params.RandomSpace) :
    (params.toDeal s r).globalMask = r.globalMask.1 := rfl

/-- Project a `YangDeal params` to its secret in `params.SecretSpace`. -/
@[expose] noncomputable def dealSecret (deal : YangDeal params) : params.SecretSpace :=
  ⟨deal.secret, Polynomial.mem_degreeLT.mpr deal.degree_secret_lt⟩

@[simp]
theorem dealSecret_coe (deal : YangDeal params) :
    (params.dealSecret deal : K[X]) = deal.secret := rfl

/-- Project a `YangDeal params` to its random input in `params.RandomSpace`. -/
@[expose] noncomputable def dealRandom (deal : YangDeal params) : params.RandomSpace where
  piecePoly u := ⟨deal.piecePoly u, Polynomial.mem_degreeLT.mpr (deal.degree_piecePoly_lt u)⟩
  compartmentMask u :=
    ⟨deal.compartmentMask u, Polynomial.mem_degreeLT.mpr (deal.degree_compartmentMask_lt u)⟩
  globalMask := ⟨deal.globalMask, Polynomial.mem_degreeLT.mpr deal.degree_globalMask_lt⟩

@[simp]
theorem toDeal_dealSecret_dealRandom (deal : YangDeal params) :
    params.toDeal (params.dealSecret deal) (params.dealRandom deal) = deal := by
  ext <;> rfl

end YangParameters

namespace YangDeal

variable {n q : ℕ} {K : Type*} [Field K] {params : YangParameters n q K}
  (deal : YangDeal params)

/-- Step 5 (line 127): the $(q+1)$-st piece polynomial
$s_{q+1}(x) = \left(s(x) - \sum_{u=1}^q s_u(x)\right) \bmod m_0(x)$. -/
@[expose] noncomputable def globalPiecePoly : K[X] :=
  (deal.secret - ∑ u : Fin q, deal.piecePoly u) % params.m₀

/-- Definitional unfolding of `YangDeal.globalPiecePoly`. -/
theorem globalPiecePoly_def :
    deal.globalPiecePoly = (deal.secret - ∑ u : Fin q, deal.piecePoly u) % params.m₀ := rfl

/-- The $(q+1)$-st piece polynomial $s_{q+1}(x)$ satisfies $\deg(s_{q+1}(x)) < d_0$. -/
theorem degree_globalPiecePoly_lt :
    deal.globalPiecePoly.degree < (params.d₀ : WithBot ℕ) := by
  rw [globalPiecePoly_def, ← params.degree_m₀]
  exact degree_mod_lt _ params.m₀_ne_zero

/-- Step 6 (line 129): the compartment secret polynomial
$s'_u(x) = s_u(x) + \alpha'_u(x) x^{d_0}$ for $u \in [q]$. -/
@[expose] noncomputable def compartmentSecretPoly (u : Fin q) : K[X] :=
  deal.piecePoly u + deal.compartmentMask u * params.m₀

/-- Definitional unfolding of `YangDeal.compartmentSecretPoly`. -/
theorem compartmentSecretPoly_def (u : Fin q) :
    deal.compartmentSecretPoly u = deal.piecePoly u + deal.compartmentMask u * params.m₀ := rfl

/-- Step 7 (line 131): the global secret polynomial
$s'_{q+1}(x) = s_{q+1}(x) + \alpha'_{q+1}(x) x^{d_0}$. -/
@[expose] noncomputable def globalSecretPoly : K[X] :=
  deal.globalPiecePoly + deal.globalMask * params.m₀

/-- Definitional unfolding of `YangDeal.globalSecretPoly`. -/
theorem globalSecretPoly_def :
    deal.globalSecretPoly = deal.globalPiecePoly + deal.globalMask * params.m₀ := rfl

/-- Step 8 (line 133): the private share
$s_{u,v}(x) = s'_u(x) \bmod m_{u,v}(x)$ allocated to participant $P_\theta = P_{u,v}$ (where
$u = \mathrm{cs.compartmentOf}\, \theta$). -/
@[expose] noncomputable def privateShare (θ : Fin n) : K[X] :=
  deal.compartmentSecretPoly (params.cs.compartmentOf θ) % params.m θ

/-- Definitional unfolding of `YangDeal.privateShare`. -/
theorem privateShare_def (θ : Fin n) :
    deal.privateShare θ =
      deal.compartmentSecretPoly (params.cs.compartmentOf θ) % params.m θ := rfl

/-- For any participant $\theta \in \gamma_u$, the private share of $\theta$ is
$s'_u(x) \bmod m_\theta(x)$. -/
theorem privateShare_eq_of_mem_compartment {θ : Fin n} {u : Fin q}
    (hθ : θ ∈ params.cs.compartment u) :
    deal.privateShare θ = deal.compartmentSecretPoly u % params.m θ := by
  rw [privateShare_def, (params.cs.compartmentOf_eq_iff θ u).mpr hθ]

/-- Step 8 (line 135): the published polynomial
$\omega_{u,v}(x) = (s'_{q+1}(x) - s_{u,v}(x)) \bmod m_{u,v}(x)$ associated with participant
$P_\theta = P_{u,v}$. -/
@[expose] noncomputable def publicShare (θ : Fin n) : K[X] :=
  (deal.globalSecretPoly - deal.privateShare θ) % params.m θ

/-- Definitional unfolding of `YangDeal.publicShare`. -/
theorem publicShare_def (θ : Fin n) :
    deal.publicShare θ = (deal.globalSecretPoly - deal.privateShare θ) % params.m θ := rfl

/-- Lemma 3 (line 188): the leakage polynomial
$g_u(x) = s'_{q+1}(x) - s'_u(x)$ for $u \in [q]$. -/
@[expose] noncomputable def leakagePoly (u : Fin q) : K[X] :=
  deal.globalSecretPoly - deal.compartmentSecretPoly u

/-- Definitional unfolding of `YangDeal.leakagePoly`. -/
theorem leakagePoly_def (u : Fin q) :
    deal.leakagePoly u = deal.globalSecretPoly - deal.compartmentSecretPoly u := rfl

/-- Reducing $s'_u(x)$ modulo $m_0(x) = x^{d_0}$ recovers $s_u(x)$ (Section III, line 146). -/
@[simp]
theorem compartmentSecretPoly_mod_m₀ (u : Fin q) :
    deal.compartmentSecretPoly u % params.m₀ = deal.piecePoly u := by
  rw [compartmentSecretPoly_def, add_mul_mod_self]
  exact mod_eq_self_of_degree_lt (by simpa using deal.degree_piecePoly_lt u)

/-- Reducing $s'_{q+1}(x)$ modulo $m_0(x) = x^{d_0}$ recovers $s_{q+1}(x)$ (Section III,
line 146). -/
@[simp]
theorem globalSecretPoly_mod_m₀ :
    deal.globalSecretPoly % params.m₀ = deal.globalPiecePoly := by
  rw [globalSecretPoly_def, add_mul_mod_self]
  exact mod_eq_self_of_degree_lt (by simpa using deal.degree_globalPiecePoly_lt)

/-- The sum of the $q + 1$ piece polynomials modulo $m_0(x)$ equals the secret $s(x)$
(Section III, line 146 & Lemma 2(v), line 181). -/
theorem sum_piecePoly_add_globalPiecePoly_mod_m₀ :
    (∑ u : Fin q, deal.piecePoly u + deal.globalPiecePoly) % params.m₀ = deal.secret := by
  have hcong :
      (∑ u : Fin q, deal.piecePoly u + deal.globalPiecePoly) % params.m₀ =
        (∑ u : Fin q, deal.piecePoly u +
          (deal.secret - ∑ u : Fin q, deal.piecePoly u)) % params.m₀ := by
    refine add_mod_congr rfl ?_
    rw [globalPiecePoly_def, mod_mod_self]
  rw [hcong, add_sub_cancel,
    mod_eq_self_of_degree_lt (by simpa using deal.degree_secret_lt)]

end YangDeal

/-! ### 4. Reconstruction Operators and Public-Board Coalition Reconstruction -/

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-- The combined residue $c_\theta(x) = (s_\theta(x) + \omega_\theta(x)) \bmod m_\theta(x)$
computed by participant $P_\theta$ from their private share $s_\theta(x)$ and published polynomial
$\omega_\theta(x)$ (Section III line 144 & Lemma 3(ii) line 194). -/
@[expose] noncomputable def combinedResidue (s_priv ω : K[X]) (θ : Fin n) : K[X] :=
  (s_priv + ω) % params.m θ

/-- Definitional unfolding of `YangParameters.combinedResidue`. -/
theorem combinedResidue_def (s_priv ω : K[X]) (θ : Fin n) :
    params.combinedResidue s_priv ω θ = (s_priv + ω) % params.m θ := rfl

/-- Public CRT recovery of $g_u(x)$ from the published polynomials $\omega$ alone when
$n_u \ge t$ (Lemma 3(iii), line 198). -/
@[expose] noncomputable def publicLeakageRecover (u : Fin q) (ω : Fin n → K[X]) : K[X] :=
  crtInterpolate (params.cs.compartment u) params.m ω

/-- Definitional unfolding of `YangParameters.publicLeakageRecover`. -/
theorem publicLeakageRecover_def (u : Fin q) (ω : Fin n → K[X]) :
    params.publicLeakageRecover u ω = crtInterpolate (params.cs.compartment u) params.m ω := rfl

/-- Reconstruction of the compartment secret polynomial $s'_u(x)$ from the public polynomials
$\omega$ and a candidate global secret polynomial $s'_{q+1}(x)$ (Lemma 3(iv), line 226). -/
@[expose] noncomputable def compartmentPolyFromGlobal (u : Fin q) (ω : Fin n → K[X])
    (s_global : K[X]) : K[X] :=
  crtInterpolate (params.cs.compartment u) params.m (fun θ ↦ s_global - ω θ)

/-- Definitional unfolding of `YangParameters.compartmentPolyFromGlobal`. -/
theorem compartmentPolyFromGlobal_def (u : Fin q) (ω : Fin n → K[X]) (s_global : K[X]) :
    params.compartmentPolyFromGlobal u ω s_global =
      crtInterpolate (params.cs.compartment u) params.m (fun θ ↦ s_global - ω θ) := rfl

/-- Reconstruction of the secret $s(x)$ from the public polynomials $\omega$ and a candidate global
secret polynomial $s'_{q+1}(x)$ (Lemma 3(iv), line 227). -/
@[expose] noncomputable def secretFromGlobalPoly (ω : Fin n → K[X]) (s_global : K[X]) : K[X] :=
  (∑ u : Fin q, params.compartmentPolyFromGlobal u ω s_global + s_global) % params.m₀

/-- Definitional unfolding of `YangParameters.secretFromGlobalPoly`. -/
theorem secretFromGlobalPoly_def (ω : Fin n → K[X]) (s_global : K[X]) :
    params.secretFromGlobalPoly ω s_global =
      (∑ u : Fin q, params.compartmentPolyFromGlobal u ω s_global + s_global) % params.m₀ := rfl

/-- Section III Secret Reconstruction Phase, Step 1 (line 139):
participants in $\mathcal{A}^{(i)} = \mathcal{A} \cap \gamma_i$ pool their private shares to
reconstruct $s'_i(x)$ via CRT over $\mathcal{A}^{(i)}$. -/
@[expose] noncomputable def reconstructCompartmentSecretPoly (A : Finset (Fin n)) (i : Fin q)
    (s_priv : Fin n → K[X]) : K[X] :=
  crtInterpolate (A ∩ params.cs.compartment i) params.m s_priv

/-- Definitional unfolding of `YangParameters.reconstructCompartmentSecretPoly`. -/
theorem reconstructCompartmentSecretPoly_def (A : Finset (Fin n)) (i : Fin q)
    (s_priv : Fin n → K[X]) :
    params.reconstructCompartmentSecretPoly A i s_priv =
      crtInterpolate (A ∩ params.cs.compartment i) params.m s_priv := rfl

/-- Section III Secret Reconstruction Phase, Step 2 (line 143):
participants in $\mathcal{A}$ pool their private shares and public shares to reconstruct
$s'_{q+1}(x)$ via CRT over $\mathcal{A}$ from $c_\theta(x) = \omega_\theta(x) + s_\theta(x)$. -/
@[expose] noncomputable def reconstructGlobalSecretPoly (A : Finset (Fin n))
    (s_priv ω : Fin n → K[X]) : K[X] :=
  crtInterpolate A params.m (fun θ ↦ params.combinedResidue (s_priv θ) (ω θ) θ)

/-- Definitional unfolding of `YangParameters.reconstructGlobalSecretPoly`. -/
theorem reconstructGlobalSecretPoly_def (A : Finset (Fin n)) (s_priv ω : Fin n → K[X]) :
    params.reconstructGlobalSecretPoly A s_priv ω =
      crtInterpolate A params.m (fun θ ↦ params.combinedResidue (s_priv θ) (ω θ) θ) := rfl

/-- Section III Secret Reconstruction Phase, Step 3 (line 146):
recover $s_i(x) = s'_i(x) \bmod m_0(x)$ for $i \in [q+1]$ and
$s(x) = (\sum_{i=1}^q s_i(x) + s_{q+1}(x)) \bmod m_0(x)$. -/
@[expose] noncomputable def reconstructSecret (A : Finset (Fin n))
    (s_priv ω : Fin n → K[X]) : K[X] :=
  (∑ i : Fin q, (params.reconstructCompartmentSecretPoly A i s_priv % params.m₀) +
    (params.reconstructGlobalSecretPoly A s_priv ω % params.m₀)) % params.m₀

/-- Definitional unfolding of `YangParameters.reconstructSecret`. -/
theorem reconstructSecret_def (A : Finset (Fin n)) (s_priv ω : Fin n → K[X]) :
    params.reconstructSecret A s_priv ω =
      (∑ i : Fin q, (params.reconstructCompartmentSecretPoly A i s_priv % params.m₀) +
        (params.reconstructGlobalSecretPoly A s_priv ω % params.m₀)) % params.m₀ := rfl

/-- A subset $\mathcal{B} \subseteq [n]$ *can reconstruct the secret with the public board* if
there exists a reconstruction map taking only the private shares
$(s_\theta(x))_{\theta \in \mathcal{B}}$ of $\mathcal{B}$ and all published polynomials
$(\omega_\theta(x))_{\theta \in [n]}$ that recovers $s(x)$ for every valid deal. -/
@[expose] def CanReconstructWithPublicBoard (B : Finset (Fin n)) : Prop :=
  ∃ reco : (∀ _ : B, K[X]) → (Fin n → K[X]) → K[X],
    ∀ deal : YangDeal params,
      reco (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare = deal.secret

/-- Definitional unfolding of `YangParameters.CanReconstructWithPublicBoard`. -/
theorem canReconstructWithPublicBoard_def (B : Finset (Fin n)) :
    params.CanReconstructWithPublicBoard B =
      (∃ reco : (∀ _ : B, K[X]) → (Fin n → K[X]) → K[X],
        ∀ deal : YangDeal params,
          reco (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare = deal.secret) := rfl

/-- Equivalence characterization of `YangParameters.CanReconstructWithPublicBoard`. -/
@[simp, grind =]
theorem canReconstructWithPublicBoard_iff (B : Finset (Fin n)) :
    params.CanReconstructWithPublicBoard B ↔
      ∃ reco : (∀ _ : B, K[X]) → (Fin n → K[X]) → K[X],
        ∀ deal : YangDeal params,
          reco (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare = deal.secret := Iff.rfl

/-- Public-board reconstructibility is monotone with respect to coalition inclusion. -/
theorem CanReconstructWithPublicBoard.mono {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hA : params.CanReconstructWithPublicBoard A) : params.CanReconstructWithPublicBoard B := by
  obtain ⟨reco, hreco⟩ := hA
  exact ⟨fun sh ω ↦ reco (fun θ ↦ sh ⟨θ.1, hAB θ.2⟩) ω, fun deal ↦ hreco deal⟩

/-- Given shares $s_{\mathrm{sub}} : \mathcal{B} \to K[x]$ known only on $\mathcal{B} \subseteq
[n]$, extend $s_{\mathrm{sub}}$ by $0$ outside $\mathcal{B}$ for CRT indexing. -/
@[expose] noncomputable def extendSubsetShares (B : Finset (Fin n)) (s_sub : ∀ _ : B, K[X])
    (θ : Fin n) : K[X] :=
  if hθ : θ ∈ B then s_sub ⟨θ, hθ⟩ else 0

/-- Definitional unfolding of `YangParameters.extendSubsetShares`. -/
theorem extendSubsetShares_def (B : Finset (Fin n)) (s_sub : ∀ _ : B, K[X]) (θ : Fin n) :
    extendSubsetShares B s_sub θ = if hθ : θ ∈ B then s_sub ⟨θ, hθ⟩ else 0 := rfl

/-- Evaluation of `extendSubsetShares` on a member $\theta \in \mathcal{B}$. -/
@[simp]
theorem extendSubsetShares_eq_of_mem {B : Finset (Fin n)} (s_sub : ∀ _ : B, K[X])
    {θ : Fin n} (hθ : θ ∈ B) :
    extendSubsetShares B s_sub θ = s_sub ⟨θ, hθ⟩ := by
  simp [extendSubsetShares_def, hθ]

end YangParameters

end Papers.arxiv_2610_06312
