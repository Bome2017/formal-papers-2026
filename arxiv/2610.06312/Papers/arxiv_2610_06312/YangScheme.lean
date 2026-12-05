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

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Papers.arxiv_2610_06312.Defs

/-!
# Scheme Properties, Lemmas 2–3, and Canonical `SecretSharingScheme` Packaging

This module formalizes correctness of the Section III (`\label{Sec: review}`) secret
reconstruction algorithm, packages the scheme of Yang et al. as a canonical
`SecretSharing.SecretSharingScheme` over a finite field $K$, and proves Lemmas 2–3
(`\label{lemma:1}`, `\label{le: leakage}`) in Section IV.A (`\label{Subsec:attack}`) of Jian
Ding, Zhiyuan Guo, Hongju Li, and Yuying Man, *"Cryptanalysis of a Class of Ideal Secret Sharing
Schemes Based on the CRT for Polynomial Rings"* (`arXiv:2610.06312v1`).

## Main declarations

- `Papers.«arxiv-2610.06312».YangParameters.lemma2_i_compartment`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma2_i_global`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma2_ii`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma2_iii`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma2_iv`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma2_v`:
  Lemma 2 (`\label{lemma:1}`), degree bounds, subset degree monotonicity, threshold ordering,
  and secret summation identity.
- `Papers.«arxiv-2610.06312».YangParameters.lemma3_i`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma3_ii`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma3_iii`,
  `Papers.«arxiv-2610.06312».YangParameters.lemma3_iv`:
  Lemma 3 (`\label{le: leakage}`), leakage polynomials $g_u(x) = s'_{q+1}(x) - s'_u(x)$,
  combined residues $c_\theta(x)$, public recovery of $g_u(x)$ when $n_u \ge t$, and secret
  reduction to $s'_{q+1}(x)$.
- `Papers.«arxiv-2610.06312».YangParameters.reconstructCompartmentSecretPoly_eq`,
  `Papers.«arxiv-2610.06312».YangParameters.reconstructGlobalSecretPoly_eq`,
  `Papers.«arxiv-2610.06312».YangParameters.reconstructSecret_eq`:
  correctness of the Section III Secret Reconstruction Phase for all
  $\mathcal{A} \in \Gamma_L$.
- `Papers.«arxiv-2610.06312».YangParameters.yangSecretSharingScheme`,
  `Papers.«arxiv-2610.06312».YangParameters.canReconstruct_yangSecretSharingScheme_iff_of_nonempty`,
  `Papers.«arxiv-2610.06312».YangParameters.not_canReconstruct_yangSecretSharingScheme_empty`,
  `Papers.«arxiv-2610.06312».YangParameters.yangSecretSharingScheme_isCorrectOn_access`:
  canonical `SecretSharing.SecretSharingScheme` packaging over `[Fintype K]`,
  equivalence with `CanReconstructWithPublicBoard` on nonempty coalitions, impossibility for `∅`,
  and correctness on `params.cs.toAccessStructure`.

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section III, lines 137–147 (`\label{Sec: review}`):
    `YangParameters.reconstructCompartmentSecretPoly_eq`,
    `YangParameters.reconstructGlobalSecretPoly_eq`, `YangParameters.reconstructSecret_eq`,
    `YangParameters.yangSecretSharingScheme`,
    `YangParameters.yangSecretSharingScheme_isCorrectOn_access`.
  - Section IV.A, lines 158–186 (`\label{lemma:1}`, Lemma 2):
    `YangParameters.lemma2_i_compartment`, `YangParameters.lemma2_i_global`,
    `YangParameters.lemma2_ii`, `YangParameters.lemma2_iii`, `YangParameters.lemma2_iv`,
    `YangParameters.lemma2_v`.
  - Section IV.A, lines 187–230 (`\label{le: leakage}`, Lemma 3):
    `YangParameters.lemma3_i_degree`, `YangParameters.lemma3_i_mod_eq`,
    `YangParameters.lemma3_i`, `YangParameters.lemma3_ii`, `YangParameters.lemma3_iii`,
    `YangParameters.lemma3_iv_compartment`, `YangParameters.lemma3_iv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-! ### 1. Lemma 2 (`\label{lemma:1}`): Degree Bounds and Summation Identities -/

private theorem degree_add_mul_m₀_lt {s α : K[X]} {B : ℕ}
    (hd₀ : params.d₀ ≤ B)
    (hs : s.degree < (params.d₀ : WithBot ℕ))
    (hα : α.degree < ((B - params.d₀ : ℕ) : WithBot ℕ)) :
    (s + α * params.m₀).degree < (B : WithBot ℕ) := by
  have hs_lt : s.degree < (B : WithBot ℕ) :=
    hs.trans_le (WithBot.coe_le_coe.mpr hd₀)
  have hαm_lt : (α * params.m₀).degree < (B : WithBot ℕ) := by
    rcases eq_or_ne α 0 with rfl | hα0
    · simp only [zero_mul, degree_zero]
      exact WithBot.bot_lt_coe B
    · rw [degree_mul, degree_eq_natDegree hα0, params.degree_m₀]
      rw [degree_eq_natDegree hα0] at hα
      have hα_nat : α.natDegree < B - params.d₀ := WithBot.coe_lt_coe.mp hα
      exact_mod_cast (by omega : α.natDegree + params.d₀ < B)
  exact (degree_add_le s (α * params.m₀)).trans_lt (max_lt hs_lt hαm_lt)

/-- **Lemma 2(i), compartment polynomial bound (`\label{lemma:1}`).**
For every $u \in [q]$, $\deg(s'_u(x)) < T_u$. -/
theorem lemma2_i_compartment (deal : YangDeal params) (u : Fin q) :
    (deal.compartmentSecretPoly u).degree < (params.compartmentDegreeThreshold u : WithBot ℕ) :=
  params.degree_add_mul_m₀_lt (params.d₀_le_compartmentDegreeThreshold u)
    (deal.degree_piecePoly_lt u) (deal.degree_compartmentMask_lt u)

/-- **Lemma 2(i), global polynomial bound (`\label{lemma:1}`).**
$\deg(s'_{q+1}(x)) < T$. -/
theorem lemma2_i_global (deal : YangDeal params) :
    deal.globalSecretPoly.degree < (params.globalDegreeThreshold : WithBot ℕ) :=
  params.degree_add_mul_m₀_lt params.d₀_le_globalDegreeThreshold
    deal.degree_globalPiecePoly_lt deal.degree_globalMask_lt

/-- **Lemma 2(ii) (`\label{lemma:1}`).**
For any subset $\mathcal{X} \subseteq [n]$ and any $k : \mathbb{N}$, if
$\lvert\mathcal{X}\rvert \ge k$, then $D_{\mathcal{X}} \ge \sum_{\theta=1}^k d_\theta$. -/
theorem lemma2_ii {X : Finset (Fin n)} {k : ℕ} (hk : k ≤ X.card) :
    prefixDegreeSum params.d k ≤ params.subsetDegree X :=
  prefixDegreeSum_le_sum_of_card_ge params.monotone_natDegree_m hk

/-- **Lemma 2(iii) (`\label{lemma:1}`).**
For every $u \in [q]$, $T \ge T_u$. -/
theorem lemma2_iii (u : Fin q) :
    params.compartmentDegreeThreshold u ≤ params.globalDegreeThreshold :=
  prefixDegreeSum_mono params.d (params.cs.compartmentThreshold_le_globalThreshold u)

/-- **Lemma 2(iv) (`\label{lemma:1}`).**
For every $u \in [q]$, $D_{\gamma_u} \ge T_u$. -/
theorem lemma2_iv (u : Fin q) :
    params.compartmentDegreeThreshold u ≤ params.subsetDegree (params.cs.compartment u) := by
  apply params.lemma2_ii
  rw [params.cs.compartmentSize_eq_card u |>.symm]
  exact params.cs.compartmentThreshold_le u

/-- **Lemma 2(v) (`\label{lemma:1}`).**
$s(x) = \left(\sum_{u=1}^q s'_u(x) + s'_{q+1}(x)\right) \bmod m_0(x)$. -/
theorem lemma2_v (deal : YangDeal params) :
    (∑ u : Fin q, deal.compartmentSecretPoly u + deal.globalSecretPoly) % params.m₀ =
      deal.secret := by
  have h1 :
      (∑ u : Fin q, deal.compartmentSecretPoly u + deal.globalSecretPoly) % params.m₀ =
        (∑ u : Fin q, deal.piecePoly u + deal.globalPiecePoly) % params.m₀ := by
    refine add_mod_congr ?_ ?_
    · refine sum_mod_congr fun u _ ↦ ?_
      rw [deal.compartmentSecretPoly_mod_m₀ u,
        mod_eq_self_of_degree_lt (by simpa using deal.degree_piecePoly_lt u)]
    · rw [deal.globalSecretPoly_mod_m₀,
        mod_eq_self_of_degree_lt (by simpa using deal.degree_globalPiecePoly_lt)]
  rw [h1, deal.sum_piecePoly_add_globalPiecePoly_mod_m₀]

/-! ### 2. Lemma 3 (`\label{le: leakage}`): Leakage Polynomials and Secret Reduction -/

/-- **Lemma 3(i), degree bound (`\label{le: leakage}`).**
For every $u \in [q]$, $\deg(g_u(x)) < T$. -/
theorem lemma3_i_degree (deal : YangDeal params) (u : Fin q) :
    (deal.leakagePoly u).degree < (params.globalDegreeThreshold : WithBot ℕ) := by
  rw [YangDeal.leakagePoly_def]
  have h1 : deal.globalSecretPoly.degree < (params.globalDegreeThreshold : WithBot ℕ) :=
    params.lemma2_i_global deal
  have h2 : (deal.compartmentSecretPoly u).degree < (params.globalDegreeThreshold : WithBot ℕ) :=
    (params.lemma2_i_compartment deal u).trans_le
      (WithBot.coe_le_coe.mpr (params.lemma2_iii u))
  exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)

/-- **Lemma 3(i), congruence property (`\label{le: leakage}`).**
For every $u \in [q]$ and every participant $\theta \in \gamma_u$,
$\omega_\theta(x) = g_u(x) \bmod m_\theta(x)$. -/
theorem lemma3_i_mod_eq (deal : YangDeal params) {u : Fin q} {θ : Fin n}
    (hθ : θ ∈ params.cs.compartment u) :
    deal.publicShare θ = deal.leakagePoly u % params.m θ := by
  rw [YangDeal.publicShare_def, deal.privateShare_eq_of_mem_compartment hθ,
    YangDeal.leakagePoly_def]
  refine sub_mod_congr rfl ?_
  exact mod_mod_self _ _

/-- **Lemma 3(i) (`\label{le: leakage}`).**
For every $u \in [q]$, $\deg(g_u(x)) < T$ and $g_u(x) \equiv \omega_\theta(x) \pmod{m_\theta(x)}$
for all $\theta \in \gamma_u$. -/
theorem lemma3_i (deal : YangDeal params) (u : Fin q) :
    (deal.leakagePoly u).degree < (params.globalDegreeThreshold : WithBot ℕ) ∧
      ∀ θ ∈ params.cs.compartment u,
        deal.leakagePoly u % params.m θ = deal.publicShare θ % params.m θ := by
  refine ⟨params.lemma3_i_degree deal u, fun θ hθ ↦ ?_⟩
  rw [params.lemma3_i_mod_eq deal hθ, mod_mod_self]

/-- **Lemma 3(ii) (`\label{le: leakage}`).**
For every participant $\theta \in [n]$,
$c_\theta(x) = (s_\theta(x) + \omega_\theta(x)) \bmod m_\theta(x) =
s'_{q+1}(x) \bmod m_\theta(x)$. -/
theorem lemma3_ii (deal : YangDeal params) (θ : Fin n) :
    params.combinedResidue (deal.privateShare θ) (deal.publicShare θ) θ =
      deal.globalSecretPoly % params.m θ := by
  rw [combinedResidue_def, YangDeal.publicShare_def]
  have hcong :
      (deal.privateShare θ + (deal.globalSecretPoly - deal.privateShare θ) % params.m θ) %
        params.m θ =
      (deal.privateShare θ + (deal.globalSecretPoly - deal.privateShare θ)) % params.m θ :=
    add_mod_congr rfl (mod_mod_self _ _)
  rw [hcong, add_sub_cancel]

/-- **Lemma 3(iii) (`\label{le: leakage}`).**
If $n_u \ge t$ for some $u \in [q]$, then $g_u(x)$ is recovered from the public polynomials
$\omega$ alone via CRT over $\gamma_u$:
`params.publicLeakageRecover u deal.publicShare = deal.leakagePoly u`. -/
theorem lemma3_iii (deal : YangDeal params) {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u) :
    params.publicLeakageRecover u deal.publicShare = deal.leakagePoly u := by
  symm
  rw [publicLeakageRecover_def]
  have hD : params.globalDegreeThreshold ≤ params.subsetDegree (params.cs.compartment u) := by
    apply params.lemma2_ii
    rwa [← params.cs.compartmentSize_eq_card u]
  have hdeg :
      (deal.leakagePoly u).degree <
        (crtModulusProd (params.cs.compartment u) params.m).degree := by
    rw [← subsetModulus_def, params.degree_subsetModulus]
    exact (params.lemma3_i_degree deal u).trans_le (WithBot.coe_le_coe.mpr hD)
  exact eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on _)
    hdeg (params.lemma3_i deal u).2

/-- **Lemma 3(iv), compartment secret polynomial recovery (`\label{le: leakage}`).**
For every $u \in [q]$, `compartmentPolyFromGlobal u deal.publicShare deal.globalSecretPoly`
recovers $s'_u(x)$. -/
theorem lemma3_iv_compartment (deal : YangDeal params) (u : Fin q) :
    params.compartmentPolyFromGlobal u deal.publicShare deal.globalSecretPoly =
      deal.compartmentSecretPoly u := by
  symm
  rw [compartmentPolyFromGlobal_def]
  have hdeg :
      (deal.compartmentSecretPoly u).degree <
        (crtModulusProd (params.cs.compartment u) params.m).degree := by
    rw [← subsetModulus_def, params.degree_subsetModulus]
    exact (params.lemma2_i_compartment deal u).trans_le
      (WithBot.coe_le_coe.mpr (params.lemma2_iv u))
  refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on _) hdeg fun θ hθ ↦ ?_
  have hω := (params.lemma3_i deal u).2 θ hθ
  have hsub :
      (deal.globalSecretPoly - deal.publicShare θ) % params.m θ =
        (deal.globalSecretPoly - deal.leakagePoly u) % params.m θ :=
    sub_mod_congr rfl hω.symm
  rw [hsub, YangDeal.leakagePoly_def, sub_sub_cancel]

/-- **Lemma 3(iv), secret recovery from $s'_{q+1}(x)$ (`\label{le: leakage}`).**
If $s'_{q+1}(x)$ is known, then every compartment secret polynomial $s'_u(x)$ and the secret
$s(x)$ are reconstructed from the public polynomials $\omega$ and $s'_{q+1}(x)$. -/
theorem lemma3_iv (deal : YangDeal params) :
    (∀ u : Fin q,
      params.compartmentPolyFromGlobal u deal.publicShare deal.globalSecretPoly =
        deal.compartmentSecretPoly u) ∧
      params.secretFromGlobalPoly deal.publicShare deal.globalSecretPoly = deal.secret := by
  refine ⟨params.lemma3_iv_compartment deal, ?_⟩
  rw [secretFromGlobalPoly_def]
  simp_rw [params.lemma3_iv_compartment deal]
  exact params.lemma2_v deal

/-! ### 3. Section III Secret Reconstruction Correctness and Canonical Scheme Packaging -/

/-- If $\lvert\mathcal{A} \cap \gamma_i\rvert \ge t_i$, then
`reconstructCompartmentSecretPoly A i deal.privateShare` recovers $s'_i(x)$
(Section III, line 139 & Theorem 1 Case (ii), line 255). -/
theorem reconstructCompartmentSecretPoly_eq (deal : YangDeal params)
    {A : Finset (Fin n)} {i : Fin q}
    (hAi : params.cs.compartmentThreshold i ≤ (A ∩ params.cs.compartment i).card) :
    params.reconstructCompartmentSecretPoly A i deal.privateShare =
      deal.compartmentSecretPoly i := by
  symm
  rw [reconstructCompartmentSecretPoly_def]
  have hdeg :
      (deal.compartmentSecretPoly i).degree <
        (crtModulusProd (A ∩ params.cs.compartment i) params.m).degree := by
    rw [← subsetModulus_def, params.degree_subsetModulus]
    exact (params.lemma2_i_compartment deal i).trans_le
      (WithBot.coe_le_coe.mpr (params.lemma2_ii hAi))
  refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on _) hdeg fun θ hθ ↦ ?_
  have hθ_comp : θ ∈ params.cs.compartment i := (mem_inter.mp hθ).2
  rw [deal.privateShare_eq_of_mem_compartment hθ_comp, mod_mod_self]

/-- If $\lvert\mathcal{A}\rvert \ge t$, then
`reconstructGlobalSecretPoly A deal.privateShare deal.publicShare` recovers $s'_{q+1}(x)$
(Section III, line 143 & Theorem 1 Case (i), line 249). -/
theorem reconstructGlobalSecretPoly_eq (deal : YangDeal params)
    {A : Finset (Fin n)} (hA : params.cs.globalThreshold ≤ A.card) :
    params.reconstructGlobalSecretPoly A deal.privateShare deal.publicShare =
      deal.globalSecretPoly := by
  symm
  rw [reconstructGlobalSecretPoly_def]
  have hdeg :
      deal.globalSecretPoly.degree < (crtModulusProd A params.m).degree := by
    rw [← subsetModulus_def, params.degree_subsetModulus]
    exact (params.lemma2_i_global deal).trans_le
      (WithBot.coe_le_coe.mpr (params.lemma2_ii hA))
  refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on _) hdeg fun θ _ ↦ ?_
  rw [params.lemma3_ii deal θ, mod_mod_self]

/-- **Correctness of the Section III Secret Reconstruction Phase**:
for every authorized subset $\mathcal{A} \in \Gamma_L$, `reconstructSecret` recovers the secret
$s(x)$. -/
theorem reconstructSecret_eq (deal : YangDeal params)
    {A : Finset (Fin n)} (hA : A ∈ params.cs.toAccessStructure) :
    params.reconstructSecret A deal.privateShare deal.publicShare = deal.secret := by
  rcases (CompartmentedAccessStructure.mem_toAccessStructure_iff params.cs).mp hA with
    ⟨hcomp, hglob⟩
  rw [reconstructSecret_def]
  have h1 :
      (∑ i : Fin q,
        (params.reconstructCompartmentSecretPoly A i deal.privateShare % params.m₀)) =
      ∑ i : Fin q, deal.piecePoly i := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [params.reconstructCompartmentSecretPoly_eq deal (hcomp i),
      deal.compartmentSecretPoly_mod_m₀ i]
  rw [h1, params.reconstructGlobalSecretPoly_eq deal hglob,
    deal.globalSecretPoly_mod_m₀, deal.sum_piecePoly_add_globalPiecePoly_mod_m₀]

private theorem reconstructSecret_congr_on {A : Finset (Fin n)}
    {s₁ s₂ : Fin n → K[X]} {ω₁ ω₂ : Fin n → K[X]}
    (hs : ∀ θ ∈ A, s₁ θ = s₂ θ) (hω : ∀ θ ∈ A, ω₁ θ = ω₂ θ) :
    params.reconstructSecret A s₁ ω₁ = params.reconstructSecret A s₂ ω₂ := by
  rw [reconstructSecret_def, reconstructSecret_def]
  congr 1
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [reconstructCompartmentSecretPoly_def, reconstructCompartmentSecretPoly_def]
    exact crtInterpolate_congr fun θ hθ ↦ hs θ (mem_inter.mp hθ).1
  · congr 1
    rw [reconstructGlobalSecretPoly_def, reconstructGlobalSecretPoly_def]
    refine crtInterpolate_congr fun θ hθ ↦ ?_
    rw [hs θ hθ, hω θ hθ]

/-- The scheme of Yang et al. packaged as a canonical `SecretSharing.SecretSharingScheme` over a
finite field `K`, in which each participant $\theta \in [n]$ holds their private share
$s_\theta(x)$ together with the published board $\omega = (\omega_1(x), \ldots, \omega_n(x))$. -/
@[expose] noncomputable def yangSecretSharingScheme [Fintype K] :
    SecretSharingScheme (Fin n) params.SecretSpace params.RandomSpace
      (fun _ : Fin n ↦ K[X] × (Fin n → K[X])) where
  secrets := params.secretFinset
  secrets_nonempty := params.secretFinset_nonempty
  share s r θ := ((params.toDeal s r).privateShare θ, (params.toDeal s r).publicShare)
  access := params.cs.toAccessStructure
  recover_unique A hA s₁ _ s₂ _ r₁ r₂ hshares := by
    have hq : 0 < q := by
      have := params.two_le_q
      omega
    let u₀ : Fin q := ⟨0, hq⟩
    have hglob : params.cs.globalThreshold ≤ A.card :=
      (params.cs.mem_toAccessStructure_iff.mp hA).2
    have hA_pos : 0 < A.card :=
      (params.cs.compartmentThreshold_pos u₀).trans_le
        ((params.cs.compartmentThreshold_le_globalThreshold u₀).trans hglob)
    obtain ⟨θ₀, hθ₀⟩ := Finset.card_pos.mp hA_pos
    have hpub : (params.toDeal s₁ r₁).publicShare = (params.toDeal s₂ r₂).publicShare :=
      congrArg Prod.snd (hshares θ₀ hθ₀)
    have hpriv : ∀ θ ∈ A,
        (params.toDeal s₁ r₁).privateShare θ = (params.toDeal s₂ r₂).privateShare θ :=
      fun θ hθ ↦ congrArg Prod.fst (hshares θ hθ)
    have h1 := params.reconstructSecret_eq (params.toDeal s₁ r₁) hA
    have h2 := params.reconstructSecret_eq (params.toDeal s₂ r₂) hA
    have hcong :=
      params.reconstructSecret_congr_on hpriv (fun θ _ ↦ congrFun hpub θ)
    apply Subtype.ext
    change (params.toDeal s₁ r₁).secret = (params.toDeal s₂ r₂).secret
    rw [← h1, ← h2, hcong]

@[simp]
theorem yangSecretSharingScheme_secrets [Fintype K] :
    params.yangSecretSharingScheme.secrets = params.secretFinset := rfl

@[simp]
theorem yangSecretSharingScheme_access [Fintype K] :
    params.yangSecretSharingScheme.access = params.cs.toAccessStructure := rfl

@[simp]
theorem yangSecretSharingScheme_share [Fintype K]
    (s : params.SecretSpace) (r : params.RandomSpace) (θ : Fin n) :
    params.yangSecretSharingScheme.share s r θ =
      ((params.toDeal s r).privateShare θ, (params.toDeal s r).publicShare) := rfl

/-- Any nonempty coalition $\mathcal{B} \subseteq [n]$ that can reconstruct the secret with the
public board can reconstruct the secret in `params.yangSecretSharingScheme`. -/
theorem canReconstruct_yangSecretSharingScheme_of_nonempty [Fintype K]
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (hrec : params.CanReconstructWithPublicBoard B) :
    params.yangSecretSharingScheme.CanReconstruct B := by
  obtain ⟨reco, hreco⟩ := hrec
  obtain ⟨θ₀, hθ₀⟩ := hB
  refine ⟨fun shares ↦
    ⟨reco (fun θ ↦ (shares θ).1) (shares ⟨θ₀, hθ₀⟩).2 % params.m₀,
      Polynomial.mem_degreeLT.mpr (by
        rw [← params.degree_m₀]
        exact degree_mod_lt _ params.m₀_ne_zero)⟩,
    fun s _ r ↦ ?_⟩
  apply Subtype.ext
  change reco (fun θ : B ↦ (params.toDeal s r).privateShare θ.1)
    (params.toDeal s r).publicShare % params.m₀ = s.1
  rw [hreco (params.toDeal s r)]
  exact mod_eq_self_of_degree_lt (by rw [params.degree_m₀]; exact Polynomial.mem_degreeLT.mp s.2)

/-- Conversely, if $\mathcal{B}$ can reconstruct the secret in `params.yangSecretSharingScheme`,
then $\mathcal{B}$ can reconstruct the secret with the public board. -/
theorem canReconstructWithPublicBoard_of_canReconstruct [Fintype K]
    {B : Finset (Fin n)} (hrec : params.yangSecretSharingScheme.CanReconstruct B) :
    params.CanReconstructWithPublicBoard B := by
  obtain ⟨reco, hreco⟩ := hrec
  refine ⟨fun s_sub ω ↦ (reco (fun θ ↦ (s_sub θ, ω))).1, fun deal ↦ ?_⟩
  have h := hreco (params.dealSecret deal) (params.mem_secretFinset _) (params.dealRandom deal)
  exact congrArg Subtype.val h

/-- For any nonempty coalition $\mathcal{B} \subseteq [n]$ over a finite field `K`,
`params.yangSecretSharingScheme.CanReconstruct B` holds if and only if
`params.CanReconstructWithPublicBoard B` holds. -/
theorem canReconstruct_yangSecretSharingScheme_iff_of_nonempty [Fintype K]
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    params.yangSecretSharingScheme.CanReconstruct B ↔
      params.CanReconstructWithPublicBoard B :=
  ⟨params.canReconstructWithPublicBoard_of_canReconstruct,
    params.canReconstruct_yangSecretSharingScheme_of_nonempty hB⟩

/-- Over a finite field `K`, the empty coalition `∅` cannot reconstruct the secret inside
`params.yangSecretSharingScheme` (since querying zero participants returns no shares and no
public board copy). -/
theorem not_canReconstruct_yangSecretSharingScheme_empty [Fintype K] :
    ¬ params.yangSecretSharingScheme.CanReconstruct ∅ := by
  rw [SecretSharingScheme.canReconstruct_iff_recover_unique]
  intro huniq
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ :=
    one_lt_card.mp
      (by have := params.two_le_card_secretFinset; omega : 1 < params.secretFinset.card)
  obtain ⟨r⟩ := params.instNonemptyRandomSpace
  exact hne (huniq s₁ hs₁ s₂ hs₂ r r fun θ hθ ↦ False.elim (notMem_empty θ hθ))

/-- Every authorized subset $\mathcal{A} \in \Gamma_L$ can reconstruct the secret in
`params.yangSecretSharingScheme`. -/
theorem yangSecretSharingScheme_isCorrectOn_access [Fintype K] :
    ∀ A ∈ params.cs.toAccessStructure, params.yangSecretSharingScheme.CanReconstruct A :=
  params.yangSecretSharingScheme.isCorrectOn_access

end YangParameters

end Papers.arxiv_2610_06312
