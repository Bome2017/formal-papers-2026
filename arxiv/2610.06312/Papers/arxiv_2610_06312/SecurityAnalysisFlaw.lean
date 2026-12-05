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

public import Papers.arxiv_2610_06312.UnauthorizedWitnesses

/-!
# The Flaw in the Security Analysis (Section IV.B)

This module formalizes Section IV.B (`\label{Subsec: discussion}`, The flaw in the security
analysis) of Jian Ding, Zhiyuan Guo, Hongju Li, and Yuying Man, *"Cryptanalysis of a Class of
Ideal Secret Sharing Schemes Based on the CRT for Polynomial Rings"* (`arXiv:2610.06312v1`):

- **Partial-view candidate sets ($\mathcal{G}_i$ and $\mathcal{G}$)**:
  Formalizes `yangCandidateCompartmentSet` and `yangCandidateGlobalSet` (lines 304–314), proves
  that $\mathcal{G}_i$ ignores all published polynomials $\omega_\theta$ and $\mathcal{G}$
  ignores $\omega_\theta$ for $\theta \notin \mathcal{A}_1$, and proves over any finite field
  `K` that when $\lvert\mathcal{A}_1 \cap \gamma_i\rvert < t_i$ (respectively
  $\lvert\mathcal{A}_1\rvert < t$), every secret $s^* \in \mathcal{S}$ appears in
  $\mathcal{G}_i \bmod m_0$ (respectively $\mathcal{G} \bmod m_0$) with strictly positive and
  *uniform* fiber cardinality across all $s^* \in \mathcal{S}$.
- **Full-view singleton collapse**:
  Formalizes full-view consistency (`FullViewConsistentCandidate`, `fullViewConsistentSecretSet`)
  incorporating all published polynomials $\omega_\theta$ ($\theta \in [n]$), and proves that for
  every coalition $\mathcal{A}_1$ satisfying `AttackCondition A₁` (including unauthorized
  coalitions), the consistent secret set collapses to the singleton $\{s(x)\}$.

Concrete finite-field witnesses ($\mathbb{F}_5[x]$ and $\mathbb{F}_3[x]$) are in
`Papers.«arxiv-2610.06312».Witnesses`.

## Main declarations

- `Papers.«arxiv-2610.06312».YangParameters.yangCandidateCompartmentSet`,
  `Papers.«arxiv-2610.06312».YangParameters.yangCandidateGlobalSet`,
  `Papers.«arxiv-2610.06312».YangParameters.exists_mem_yangCandidateCompartmentSet_of_card_lt`,
  `Papers.«arxiv-2610.06312».YangParameters.exists_mem_yangCandidateGlobalSet_of_card_lt`,
  `Papers.«arxiv-2610.06312».YangParameters.yangCandidateCompartmentFinset_uniform_fiber_card`,
  `Papers.«arxiv-2610.06312».YangParameters.yangCandidateGlobalFinset_uniform_fiber_card`,
  `Papers.«arxiv-2610.06312».YangParameters.FullViewConsistentCandidate`,
  `Papers.«arxiv-2610.06312».YangParameters.fullViewConsistentSecretSet_eq_singleton`:
  Section IV.B (`\label{Subsec: discussion}`).

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section IV.B, lines 300–320 (`\label{Subsec: discussion}`):
    `YangParameters.yangCandidateCompartmentSet`, `YangParameters.yangCandidateGlobalSet`,
    `YangParameters.yangCandidateCompartmentSet_congr_on`,
    `YangParameters.yangCandidateGlobalSet_congr_on`,
    `YangParameters.exists_mem_yangCandidateCompartmentSet_of_card_lt`,
    `YangParameters.exists_mem_yangCandidateGlobalSet_of_card_lt`,
    `YangParameters.yangCandidateCompartmentFinset_uniform_fiber_card`,
    `YangParameters.yangCandidateGlobalFinset_uniform_fiber_card`,
    `YangParameters.FullViewConsistentCandidate`,
    `YangParameters.fullViewConsistentSecretSet_eq_singleton`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-! ### 1. Section IV.B (`\label{Subsec: discussion}`): The Flaw in the Security Analysis -/

/-- The candidate compartment polynomial set
$\mathcal{G}_i = \{g(x) \in K[x] : \deg(g(x)) < T_i \land \forall \theta \in \mathcal{A}_1 \cap
\gamma_i,\, g(x) \equiv s_\theta(x) \pmod{m_\theta(x)}\}$ introduced in the security analysis of
Yang et al. (Section IV.B, lines 304–307). -/
@[expose] def yangCandidateCompartmentSet (A₁ : Finset (Fin n)) (i : Fin q)
    (s_priv : Fin n → K[X]) : Set K[X] :=
  {g : K[X] |
    g.degree < (params.compartmentDegreeThreshold i : WithBot ℕ) ∧
      ∀ θ ∈ A₁ ∩ params.cs.compartment i, g % params.m θ = s_priv θ % params.m θ}

/-- Definitional unfolding of `YangParameters.yangCandidateCompartmentSet`. -/
theorem yangCandidateCompartmentSet_def (A₁ : Finset (Fin n)) (i : Fin q)
    (s_priv : Fin n → K[X]) :
    params.yangCandidateCompartmentSet A₁ i s_priv =
      {g : K[X] |
        g.degree < (params.compartmentDegreeThreshold i : WithBot ℕ) ∧
          ∀ θ ∈ A₁ ∩ params.cs.compartment i, g % params.m θ = s_priv θ % params.m θ} := rfl

/-- The candidate global polynomial set
$\mathcal{G} = \{g(x) \in K[x] : \deg(g(x)) < T \land \forall \theta \in \mathcal{A}_1,\,
g(x) \equiv c_\theta(x) \pmod{m_\theta(x)}\}$ introduced in the security analysis of Yang et al.
(Section IV.B, lines 311–314). -/
@[expose] def yangCandidateGlobalSet (A₁ : Finset (Fin n))
    (s_priv ω : Fin n → K[X]) : Set K[X] :=
  {g : K[X] |
    g.degree < (params.globalDegreeThreshold : WithBot ℕ) ∧
      ∀ θ ∈ A₁, g % params.m θ = params.combinedResidue (s_priv θ) (ω θ) θ % params.m θ}

/-- Definitional unfolding of `YangParameters.yangCandidateGlobalSet`. -/
theorem yangCandidateGlobalSet_def (A₁ : Finset (Fin n)) (s_priv ω : Fin n → K[X]) :
    params.yangCandidateGlobalSet A₁ s_priv ω =
      {g : K[X] |
        g.degree < (params.globalDegreeThreshold : WithBot ℕ) ∧
          ∀ θ ∈ A₁,
            g % params.m θ = params.combinedResidue (s_priv θ) (ω θ) θ % params.m θ} := rfl

/-- The true compartment secret polynomial $s'_i(x)$ always belongs to $\mathcal{G}_i$. -/
theorem compartmentSecretPoly_mem_yangCandidateCompartmentSet (deal : YangDeal params)
    (A₁ : Finset (Fin n)) (i : Fin q) :
    deal.compartmentSecretPoly i ∈
      params.yangCandidateCompartmentSet A₁ i deal.privateShare := by
  refine ⟨params.lemma2_i_compartment deal i, fun θ hθ ↦ ?_⟩
  have hθ_comp : θ ∈ params.cs.compartment i := (mem_inter.mp hθ).2
  rw [deal.privateShare_eq_of_mem_compartment hθ_comp, mod_mod_self]

/-- The true global secret polynomial $s'_{q+1}(x)$ always belongs to $\mathcal{G}$. -/
theorem globalSecretPoly_mem_yangCandidateGlobalSet (deal : YangDeal params)
    (A₁ : Finset (Fin n)) :
    deal.globalSecretPoly ∈
      params.yangCandidateGlobalSet A₁ deal.privateShare deal.publicShare := by
  refine ⟨params.lemma2_i_global deal, fun θ _ ↦ ?_⟩
  rw [params.lemma3_ii deal θ, mod_mod_self]

/-- **Section IV.B observation 1 (line 318)**:
the set $\mathcal{G}_i$ depends *only* on the private shares of $\mathcal{A}_1 \cap \gamma_i$ and
is completely independent of the published polynomials $\omega_\theta(x)$ ($\theta \in [n]$). -/
theorem yangCandidateCompartmentSet_congr_on {A₁ : Finset (Fin n)} {i : Fin q}
    {s₁ s₂ : Fin n → K[X]}
    (h : ∀ θ ∈ A₁ ∩ params.cs.compartment i, s₁ θ = s₂ θ) :
    params.yangCandidateCompartmentSet A₁ i s₁ = params.yangCandidateCompartmentSet A₁ i s₂ := by
  ext g
  refine and_congr_right fun _ ↦ forall₂_congr fun θ hθ ↦ ?_
  rw [h θ hθ]

/-- **Section IV.B observation 2 (line 319)**:
the set $\mathcal{G}$ depends *only* on the shares and partial published polynomials
$\omega_\theta(x)$ for $\theta \in \mathcal{A}_1$, ignoring $\omega_\theta(x)$ for all
$\theta \notin \mathcal{A}_1$. -/
theorem yangCandidateGlobalSet_congr_on {A₁ : Finset (Fin n)}
    {s₁ s₂ ω₁ ω₂ : Fin n → K[X]}
    (hs : ∀ θ ∈ A₁, s₁ θ = s₂ θ) (hω : ∀ θ ∈ A₁, ω₁ θ = ω₂ θ) :
    params.yangCandidateGlobalSet A₁ s₁ ω₁ = params.yangCandidateGlobalSet A₁ s₂ ω₂ := by
  ext g
  refine and_congr_right fun _ ↦ forall₂_congr fun θ hθ ↦ ?_
  rw [hs θ hθ, hω θ hθ]

/-- For any subset $\mathcal{X} \subseteq [n]$, the secret modulus $m_0(x) = x^{d_0}$ is coprime
to the product modulus $M_{\mathcal{X}}(x) = \prod_{\theta \in \mathcal{X}} m_\theta(x)$
(by Step 2(i)). -/
theorem isCoprime_m₀_subsetModulus (X : Finset (Fin n)) :
    IsCoprime params.m₀ (params.subsetModulus X) := by
  rw [m₀_def, subsetModulus_def]
  exact IsCoprime.prod_right fun θ _ ↦ params.coprime_X_pow_m θ

/-- **Why omitting $\omega_{\theta \notin \mathcal{A}_1}$ makes every secret piece appear
realizable (Section IV.B, lines 302–316)**:
for any subset $\mathcal{X} \subseteq [n]$ and degree bound $B$ satisfying
$d_0 + D_{\mathcal{X}} \le B$, and any $g_0 \in K[x]$ with $\deg(g_0) < B$, every target piece
$s^* \in \mathcal{S}$ ($\deg(s^*) < d_0$) is realized as $\widetilde{g}(x) \bmod m_0(x) = s^*(x)$
for some polynomial $\widetilde{g}(x) \in K[x]$ with $\deg(\widetilde{g}(x)) < B$ and
$\widetilde{g}(x) \equiv g_0(x) \pmod{m_\theta(x)}$ for all $\theta \in \mathcal{X}$. -/
theorem exists_degree_lt_and_mod_eq_and_mod_m₀_eq {X : Finset (Fin n)} {B : ℕ}
    (hDB : params.d₀ + params.subsetDegree X ≤ B)
    {g₀ : K[X]} (hg₀ : g₀.degree < (B : WithBot ℕ))
    {s_star : K[X]} (hs_star : params.IsInSecretSpace s_star) :
    ∃ g : K[X],
      g.degree < (B : WithBot ℕ) ∧
        (∀ θ ∈ X, g % params.m θ = g₀ % params.m θ) ∧
        g % params.m₀ = s_star := by
  obtain ⟨u, v, huv⟩ := params.isCoprime_m₀_subsetModulus X
  let q := ((s_star - g₀) * v) % params.m₀
  let g := g₀ + q * params.subsetModulus X
  have hq_deg : q.degree < (params.d₀ : WithBot ℕ) := by
    rw [← params.degree_m₀]
    exact degree_mod_lt _ params.m₀_ne_zero
  have hqM_deg : (q * params.subsetModulus X).degree < (B : WithBot ℕ) := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp only [hq0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe B
    · rw [degree_mul, degree_eq_natDegree hq0, params.degree_subsetModulus X]
      rw [degree_eq_natDegree hq0] at hq_deg
      have hq_nat : q.natDegree < params.d₀ := WithBot.coe_lt_coe.mp hq_deg
      exact_mod_cast (by omega : q.natDegree + params.subsetDegree X < B)
  have hg_deg : g.degree < (B : WithBot ℕ) :=
    (degree_add_le g₀ (q * params.subsetModulus X)).trans_lt (max_lt hg₀ hqM_deg)
  have hg_mod_X : ∀ θ ∈ X, g % params.m θ = g₀ % params.m θ := by
    intro θ hθ
    rw [mod_eq_mod_iff_dvd_sub]
    have hsub : g - g₀ = q * params.subsetModulus X := by dsimp [g]; ring
    rw [hsub]
    have hdvd_M : params.m θ ∣ params.subsetModulus X := by
      rw [subsetModulus_def]
      exact dvd_prod_of_mem params.m hθ
    exact hdvd_M.mul_left q
  have hg_mod_m₀ : g % params.m₀ = s_star := by
    have hdvd : params.m₀ ∣ g - s_star := by
      have hdvd1 : params.m₀ ∣ q - (s_star - g₀) * v := by
        dsimp [q]
        rw [← mod_eq_mod_iff_dvd_sub, mod_mod_self]
      obtain ⟨k, hk⟩ := hdvd1
      refine ⟨k * params.subsetModulus X - (s_star - g₀) * u, ?_⟩
      calc
        g - s_star
          = (q - (s_star - g₀) * v) * params.subsetModulus X +
              (s_star - g₀) * (u * params.m₀ + v * params.subsetModulus X) -
              (s_star - g₀) * u * params.m₀ - (s_star - g₀) := by
            dsimp [g]; ring
        _ = (params.m₀ * k) * params.subsetModulus X +
              (s_star - g₀) * 1 -
              (s_star - g₀) * u * params.m₀ - (s_star - g₀) := by
            rw [hk, huv]
        _ = params.m₀ * (k * params.subsetModulus X - (s_star - g₀) * u) := by ring
    have hmod_eq : g % params.m₀ = s_star % params.m₀ :=
      (mod_eq_mod_iff_dvd_sub params.m₀ g s_star).mpr hdvd
    rw [hmod_eq]
    rw [isInSecretSpace_iff] at hs_star
    exact mod_eq_self_of_degree_lt (by rw [params.degree_m₀]; exact hs_star)
  exact ⟨g, hg_deg, hg_mod_X, hg_mod_m₀⟩

/-- **Partial-view degree inequality for $\mathcal{G}_i$ (Step 2(iii) & Section IV.B, line 306)**:
if $\lvert\mathcal{A}_1 \cap \gamma_i\rvert < t_i$, then
$d_0 + D_{\mathcal{A}_1 \cap \gamma_i} \le T_i$. -/
theorem d₀_add_subsetDegree_inter_le_of_card_lt {A₁ : Finset (Fin n)} {i : Fin q}
    (hlt : (A₁ ∩ params.cs.compartment i).card < params.cs.compartmentThreshold i) :
    params.d₀ + params.subsetDegree (A₁ ∩ params.cs.compartment i) ≤
      params.compartmentDegreeThreshold i := by
  have hti_le_n : params.cs.compartmentThreshold i ≤ n :=
    (params.cs.compartmentThreshold_le_globalThreshold i).trans params.globalThreshold_le_n
  have hsub :
      params.subsetDegree (A₁ ∩ params.cs.compartment i) ≤
        suffixDegreeSum params.d (params.cs.compartmentThreshold i) :=
    sum_le_suffixDegreeSum_of_card_lt params.monotone_natDegree_m hti_le_n hlt
  exact (Nat.add_le_add_left hsub params.d₀).trans (params.compartment_degree_ineq i)

/-- **Partial-view degree inequality for $\mathcal{G}$ (Step 2(iv) & Section IV.B, line 313)**:
if $\lvert\mathcal{A}_1\rvert < t$, then $d_0 + D_{\mathcal{A}_1} \le T$. -/
theorem d₀_add_subsetDegree_le_of_card_lt {A₁ : Finset (Fin n)}
    (hlt : A₁.card < params.cs.globalThreshold) :
    params.d₀ + params.subsetDegree A₁ ≤ params.globalDegreeThreshold := by
  have hsub :
      params.subsetDegree A₁ ≤ suffixDegreeSum params.d params.cs.globalThreshold :=
    sum_le_suffixDegreeSum_of_card_lt params.monotone_natDegree_m
      params.globalThreshold_le_n hlt
  exact (Nat.add_le_add_left hsub params.d₀).trans params.global_degree_ineq

/-- **Section IV.B partial-view surjectivity on $\mathcal{G}_i$ (lines 304–316)**:
for any subset $\mathcal{A}_1 \subseteq [n]$ with $\lvert\mathcal{A}_1 \cap \gamma_i\rvert < t_i$,
every candidate secret piece $s^* \in \mathcal{S}$ is realized as
$\widetilde{s'_i}(x) \bmod m_0(x) = s^*(x)$ for some $\widetilde{s'_i}(x) \in \mathcal{G}_i$. -/
theorem exists_mem_yangCandidateCompartmentSet_of_card_lt (deal : YangDeal params)
    {A₁ : Finset (Fin n)} {i : Fin q}
    (hlt : (A₁ ∩ params.cs.compartment i).card < params.cs.compartmentThreshold i)
    {s_star : K[X]} (hs_star : params.IsInSecretSpace s_star) :
    ∃ g ∈ params.yangCandidateCompartmentSet A₁ i deal.privateShare,
      g % params.m₀ = s_star := by
  obtain ⟨g, hg_deg, hg_mod, hg_m₀⟩ :=
    params.exists_degree_lt_and_mod_eq_and_mod_m₀_eq
      (params.d₀_add_subsetDegree_inter_le_of_card_lt hlt)
      (params.lemma2_i_compartment deal i) hs_star
  refine ⟨g, ⟨hg_deg, fun θ hθ ↦ ?_⟩, hg_m₀⟩
  have hθ_comp : θ ∈ params.cs.compartment i := (mem_inter.mp hθ).2
  rw [hg_mod θ hθ, deal.privateShare_eq_of_mem_compartment hθ_comp, mod_mod_self]

/-- **Section IV.B partial-view surjectivity on $\mathcal{G}$ (lines 311–316)**:
for any subset $\mathcal{A}_1 \subseteq [n]$ with $\lvert\mathcal{A}_1\rvert < t$, every candidate
global piece $s^* \in \mathcal{S}$ is realized as $\widetilde{s'}(x) \bmod m_0(x) = s^*(x)$ for
some $\widetilde{s'}(x) \in \mathcal{G}$. -/
theorem exists_mem_yangCandidateGlobalSet_of_card_lt (deal : YangDeal params)
    {A₁ : Finset (Fin n)}
    (hlt : A₁.card < params.cs.globalThreshold)
    {s_star : K[X]} (hs_star : params.IsInSecretSpace s_star) :
    ∃ g ∈ params.yangCandidateGlobalSet A₁ deal.privateShare deal.publicShare,
      g % params.m₀ = s_star := by
  obtain ⟨g, hg_deg, hg_mod, hg_m₀⟩ :=
    params.exists_degree_lt_and_mod_eq_and_mod_m₀_eq
      (params.d₀_add_subsetDegree_le_of_card_lt hlt)
      (params.lemma2_i_global deal) hs_star
  refine ⟨g, ⟨hg_deg, fun θ hθ ↦ ?_⟩, hg_m₀⟩
  rw [hg_mod θ hθ, params.lemma3_ii deal θ, mod_mod_self]

/-- Finite set of bounded-degree polynomials `< B` agreeing with `f` modulo `m θ` for all
`θ ∈ X`, over a finite field `K`. -/
@[expose] noncomputable def candidatePolyFinset [Fintype K] [DecidableEq K]
    (X : Finset (Fin n)) (B : ℕ) (f : Fin n → K[X]) :
    Finset (Polynomial.degreeLT K B) :=
  ((univ : Finset (Fin B → K)).map
    (Polynomial.degreeLTEquiv K B).symm.toEquiv.toEmbedding).filter
      fun g ↦ ∀ θ ∈ X, g.1 % params.m θ = f θ % params.m θ

@[simp]
theorem mem_candidatePolyFinset [Fintype K] [DecidableEq K]
    (X : Finset (Fin n)) (B : ℕ) (f : Fin n → K[X])
    (g : Polynomial.degreeLT K B) :
    g ∈ params.candidatePolyFinset X B f ↔
      ∀ θ ∈ X, g.1 % params.m θ = f θ % params.m θ := by
  rw [candidatePolyFinset, mem_filter, mem_map]
  have hmem : ∃ a ∈ (univ : Finset (Fin B → K)),
      (Polynomial.degreeLTEquiv K B).symm.toEquiv.toEmbedding a = g :=
    ⟨Polynomial.degreeLTEquiv K B g, mem_univ _,
      (Polynomial.degreeLTEquiv K B).symm_apply_apply g⟩
  exact and_iff_right hmem

/-- Finite candidate set $\mathcal{G}_i$ as a `Finset (Polynomial.degreeLT K T_i)` over a finite
field `K`. -/
@[expose] noncomputable def yangCandidateCompartmentFinset [Fintype K] [DecidableEq K]
    (A₁ : Finset (Fin n)) (i : Fin q) (s_priv : Fin n → K[X]) :
    Finset (Polynomial.degreeLT K (params.compartmentDegreeThreshold i)) :=
  params.candidatePolyFinset (A₁ ∩ params.cs.compartment i)
    (params.compartmentDegreeThreshold i) s_priv

/-- Finite candidate set $\mathcal{G}$ as a `Finset (Polynomial.degreeLT K T)` over a finite field
`K`. -/
@[expose] noncomputable def yangCandidateGlobalFinset [Fintype K] [DecidableEq K]
    (A₁ : Finset (Fin n)) (s_priv ω : Fin n → K[X]) :
    Finset (Polynomial.degreeLT K params.globalDegreeThreshold) :=
  params.candidatePolyFinset A₁ params.globalDegreeThreshold
    (fun θ ↦ params.combinedResidue (s_priv θ) (ω θ) θ)

private theorem card_candidatePolyFinset_filter_mod_m₀_le [Fintype K] [DecidableEq K]
    {X : Finset (Fin n)} {B : ℕ} (hDB : params.d₀ + params.subsetDegree X ≤ B)
    (f : Fin n → K[X]) (s₁ s₂ : params.SecretSpace) :
    ((params.candidatePolyFinset X B f).filter fun g ↦ g.1 % params.m₀ = s₁.1).card ≤
      ((params.candidatePolyFinset X B f).filter fun g ↦ g.1 % params.m₀ = s₂.1).card := by
  have hB_pos : 0 < B := (params.one_le_d₀.trans (Nat.le_add_right _ _)).trans hDB
  have h0_deg : (0 : K[X]).degree < (B : WithBot ℕ) := by
    rw [degree_zero]
    exact WithBot.bot_lt_coe B
  have hs_diff : params.IsInSecretSpace (s₂.1 - s₁.1) := by
    rw [isInSecretSpace_iff, ← Polynomial.mem_degreeLT]
    exact (Polynomial.degreeLT K params.d₀).sub_mem s₂.2 s₁.2
  obtain ⟨δ, hδ_deg, hδ_mod, hδ_m₀⟩ :=
    params.exists_degree_lt_and_mod_eq_and_mod_m₀_eq hDB h0_deg hs_diff
  let δSub : Polynomial.degreeLT K B := ⟨δ, Polynomial.mem_degreeLT.mpr hδ_deg⟩
  refine card_le_card_of_injOn (fun g ↦ g + δSub) (fun g hg ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_)
  · rw [mem_coe, mem_filter, mem_candidatePolyFinset] at hg ⊢
    refine ⟨fun θ hθ ↦ ?_, ?_⟩
    · change (g.1 + δ) % params.m θ = f θ % params.m θ
      calc
        (g.1 + δ) % params.m θ = (f θ + 0) % params.m θ :=
          add_mod_congr (hg.1 θ hθ) (hδ_mod θ hθ)
        _ = f θ % params.m θ := by rw [add_zero]
    · change (g.1 + δ) % params.m₀ = s₂.1
      have hs₁_mod : g.1 % params.m₀ = s₁.1 % params.m₀ :=
        hg.2.trans
          (mod_eq_self_of_degree_lt
            (by rw [params.degree_m₀]; exact Polynomial.mem_degreeLT.mp s₁.2)).symm
      have hδ_mod' : δ % params.m₀ = (s₂.1 - s₁.1) % params.m₀ :=
        hδ_m₀.trans
          (mod_eq_self_of_degree_lt
            (by rw [params.degree_m₀]; exact Polynomial.mem_degreeLT.mp (s₂ - s₁).2)).symm
      calc
        (g.1 + δ) % params.m₀ = (s₁.1 + (s₂.1 - s₁.1)) % params.m₀ :=
          add_mod_congr hs₁_mod hδ_mod'
        _ = s₂.1 % params.m₀ := by rw [add_sub_cancel]
        _ = s₂.1 := mod_eq_self_of_degree_lt
          (by rw [params.degree_m₀]; exact Polynomial.mem_degreeLT.mp s₂.2)
  · exact add_right_cancel h

private theorem card_candidatePolyFinset_filter_mod_m₀_eq [Fintype K] [DecidableEq K]
    {X : Finset (Fin n)} {B : ℕ} (hDB : params.d₀ + params.subsetDegree X ≤ B)
    (f : Fin n → K[X]) (s₁ s₂ : params.SecretSpace) :
    ((params.candidatePolyFinset X B f).filter fun g ↦ g.1 % params.m₀ = s₁.1).card =
      ((params.candidatePolyFinset X B f).filter fun g ↦ g.1 % params.m₀ = s₂.1).card :=
  le_antisymm
    (params.card_candidatePolyFinset_filter_mod_m₀_le hDB f s₁ s₂)
    (params.card_candidatePolyFinset_filter_mod_m₀_le hDB f s₂ s₁)

/-- **Section IV.B uniform fiber counting on $\mathcal{G}_i$ (lines 304–316)**:
over any finite field `K`, if $\lvert\mathcal{A}_1 \cap \gamma_i\rvert < t_i$, then every two
candidate secret pieces $s_1, s_2 \in \mathcal{S}$ appear as $\widetilde{s'_i}(x) \bmod m_0(x)$
with the exact same strictly positive multiplicity across
$\widetilde{s'_i} \in \mathcal{G}_i$. -/
theorem yangCandidateCompartmentFinset_uniform_fiber_card [Fintype K] [DecidableEq K]
    (deal : YangDeal params) {A₁ : Finset (Fin n)} {i : Fin q}
    (hlt : (A₁ ∩ params.cs.compartment i).card < params.cs.compartmentThreshold i)
    (s₁ s₂ : params.SecretSpace) :
    ((params.yangCandidateCompartmentFinset A₁ i deal.privateShare).filter
        fun g ↦ g.1 % params.m₀ = s₁.1).card =
      ((params.yangCandidateCompartmentFinset A₁ i deal.privateShare).filter
        fun g ↦ g.1 % params.m₀ = s₂.1).card ∧
    0 < ((params.yangCandidateCompartmentFinset A₁ i deal.privateShare).filter
        fun g ↦ g.1 % params.m₀ = s₁.1).card := by
  have heq :=
    params.card_candidatePolyFinset_filter_mod_m₀_eq
      (params.d₀_add_subsetDegree_inter_le_of_card_lt hlt) deal.privateShare s₁ s₂
  have hs₁ : params.IsInSecretSpace s₁.1 := by
    rw [isInSecretSpace_iff, ← Polynomial.mem_degreeLT]
    exact s₁.2
  obtain ⟨g, hg_mem, hg_m₀⟩ :=
    params.exists_mem_yangCandidateCompartmentSet_of_card_lt deal hlt hs₁
  let gSub : Polynomial.degreeLT K (params.compartmentDegreeThreshold i) :=
    ⟨g, Polynomial.mem_degreeLT.mpr hg_mem.1⟩
  have hpos :
      0 < ((params.yangCandidateCompartmentFinset A₁ i deal.privateShare).filter
        fun g' ↦ g'.1 % params.m₀ = s₁.1).card := by
    refine card_pos.mpr ⟨gSub, mem_filter.mpr ⟨?_, hg_m₀⟩⟩
    rw [yangCandidateCompartmentFinset, mem_candidatePolyFinset]
    exact hg_mem.2
  exact ⟨heq, hpos⟩

/-- **Section IV.B uniform fiber counting on $\mathcal{G}$ (lines 311–316)**:
over any finite field `K`, if $\lvert\mathcal{A}_1\rvert < t$, then every two candidate pieces
$s_1, s_2 \in \mathcal{S}$ appear as $\widetilde{s'}(x) \bmod m_0(x)$ with the exact same
strictly positive multiplicity across $\widetilde{s'} \in \mathcal{G}$. -/
theorem yangCandidateGlobalFinset_uniform_fiber_card [Fintype K] [DecidableEq K]
    (deal : YangDeal params) {A₁ : Finset (Fin n)}
    (hlt : A₁.card < params.cs.globalThreshold)
    (s₁ s₂ : params.SecretSpace) :
    ((params.yangCandidateGlobalFinset A₁ deal.privateShare deal.publicShare).filter
        fun g ↦ g.1 % params.m₀ = s₁.1).card =
      ((params.yangCandidateGlobalFinset A₁ deal.privateShare deal.publicShare).filter
        fun g ↦ g.1 % params.m₀ = s₂.1).card ∧
    0 < ((params.yangCandidateGlobalFinset A₁ deal.privateShare deal.publicShare).filter
        fun g ↦ g.1 % params.m₀ = s₁.1).card := by
  have heq :=
    params.card_candidatePolyFinset_filter_mod_m₀_eq
      (params.d₀_add_subsetDegree_le_of_card_lt hlt)
      (fun θ ↦ params.combinedResidue (deal.privateShare θ) (deal.publicShare θ) θ) s₁ s₂
  have hs₁ : params.IsInSecretSpace s₁.1 := by
    rw [isInSecretSpace_iff, ← Polynomial.mem_degreeLT]
    exact s₁.2
  obtain ⟨g, hg_mem, hg_m₀⟩ :=
    params.exists_mem_yangCandidateGlobalSet_of_card_lt deal hlt hs₁
  let gSub : Polynomial.degreeLT K params.globalDegreeThreshold :=
    ⟨g, Polynomial.mem_degreeLT.mpr hg_mem.1⟩
  have hpos :
      0 < ((params.yangCandidateGlobalFinset A₁ deal.privateShare deal.publicShare).filter
        fun g' ↦ g'.1 % params.m₀ = s₁.1).card := by
    refine card_pos.mpr ⟨gSub, mem_filter.mpr ⟨?_, hg_m₀⟩⟩
    rw [yangCandidateGlobalFinset, mem_candidatePolyFinset]
    exact hg_mem.2
  exact ⟨heq, hpos⟩

/-- **Adversary's full view consistency (Section IV.B, lines 318–320)**:
a candidate tuple $(s'_1, \ldots, s'_q, s'_{q+1})$ of compartment and global secret polynomials is
consistent with the adversary's full view on $\mathcal{A}_1$ (private shares on $\mathcal{A}_1$
together with *all* published polynomials $\omega_\theta(x)$ for $\theta \in [n]$) if:
1. $\deg(s'_u(x)) < T_u$ for all $u \in [q]$ and $\deg(s'_{q+1}(x)) < T$;
2. $s'_u(x) \equiv s_\theta(x) \pmod{m_\theta(x)}$ for all $u \in [q]$ and
   $\theta \in \mathcal{A}_1 \cap \gamma_u$;
3. $(s'_{q+1}(x) - s'_u(x)) \equiv \omega_\theta(x) \pmod{m_\theta(x)}$ for *all* $u \in [q]$ and
   $\theta \in \gamma_u$. -/
@[expose] def FullViewConsistentCandidate (deal : YangDeal params) (A₁ : Finset (Fin n))
    (s_comp : Fin q → K[X]) (s_glob : K[X]) : Prop :=
  (∀ u : Fin q, (s_comp u).degree < (params.compartmentDegreeThreshold u : WithBot ℕ)) ∧
    s_glob.degree < (params.globalDegreeThreshold : WithBot ℕ) ∧
    (∀ u : Fin q, ∀ θ ∈ A₁ ∩ params.cs.compartment u,
      s_comp u % params.m θ = deal.privateShare θ % params.m θ) ∧
    (∀ u : Fin q, ∀ θ ∈ params.cs.compartment u,
      (s_glob - s_comp u) % params.m θ = deal.publicShare θ % params.m θ)

/-- The set of candidate secrets $s \in K[x]$ consistent with the adversary's full view on
$\mathcal{A}_1$ (private shares on $\mathcal{A}_1$ plus *all* published polynomials
$\omega_\theta(x)$ for $\theta \in [n]$). -/
@[expose] def fullViewConsistentSecretSet (deal : YangDeal params) (A₁ : Finset (Fin n)) :
    Set K[X] :=
  {s : K[X] |
    ∃ (s_comp : Fin q → K[X]) (s_glob : K[X]),
      params.FullViewConsistentCandidate deal A₁ s_comp s_glob ∧
        s = (∑ u : Fin q, s_comp u + s_glob) % params.m₀}

/-- The true polynomials $(s'_1, \ldots, s'_q, s'_{q+1})$ satisfy `FullViewConsistentCandidate`. -/
theorem fullViewConsistentCandidate_true (deal : YangDeal params) (A₁ : Finset (Fin n)) :
    params.FullViewConsistentCandidate deal A₁
      deal.compartmentSecretPoly deal.globalSecretPoly := by
  refine ⟨fun u ↦ params.lemma2_i_compartment deal u,
    params.lemma2_i_global deal,
    fun u θ hθ ↦ ?_,
    fun u θ hθ ↦ (params.lemma3_i deal u).2 θ hθ⟩
  have hθ_comp : θ ∈ params.cs.compartment u := (mem_inter.mp hθ).2
  rw [deal.privateShare_eq_of_mem_compartment hθ_comp, mod_mod_self]

/-- **Uniqueness under full public view (Section IV.B, lines 318–320)**:
if $\mathcal{A}_1 \subseteq [n]$ satisfies `params.AttackCondition A₁`, then every candidate tuple
$(s'_1, \ldots, s'_q, s'_{q+1})$ consistent with the adversary's full view on $\mathcal{A}_1$
(including all published polynomials $\omega_\theta(x)$, $\theta \in [n]$) must equal the true
deal polynomials $(deal.\mathrm{compartmentSecretPoly}, deal.\mathrm{globalSecretPoly})$. -/
theorem fullViewConsistentCandidate_unique (deal : YangDeal params) {A₁ : Finset (Fin n)}
    (hcond : params.AttackCondition A₁)
    {s_comp : Fin q → K[X]} {s_glob : K[X]}
    (hcand : params.FullViewConsistentCandidate deal A₁ s_comp s_glob) :
    s_comp = deal.compartmentSecretPoly ∧ s_glob = deal.globalSecretPoly := by
  rcases hcand with ⟨hdeg_comp, hdeg_glob, hpriv_cong, hpub_cong⟩
  have hglob_mod_on_A₁ :
      ∀ θ ∈ A₁, s_glob % params.m θ = deal.globalSecretPoly % params.m θ := by
    intro θ hθ
    let u := params.cs.compartmentOf θ
    have hθu : θ ∈ params.cs.compartment u := params.cs.mem_compartment_compartmentOf θ
    have hθ_inter : θ ∈ A₁ ∩ params.cs.compartment u := mem_inter.mpr ⟨hθ, hθu⟩
    have h1 := hpriv_cong u θ hθ_inter
    have h2 := hpub_cong u θ hθu
    have hsum :
        (s_comp u + (s_glob - s_comp u)) % params.m θ =
          (deal.privateShare θ + deal.publicShare θ) % params.m θ :=
      add_mod_congr h1 h2
    rw [add_sub_cancel] at hsum
    exact hsum.trans (params.lemma3_ii deal θ)
  have hcomp_from_glob :
      ∀ u : Fin q,
        s_comp u = params.compartmentPolyFromGlobal u deal.publicShare s_glob := by
    intro u
    rw [compartmentPolyFromGlobal_def]
    have hdeg_u :
        (s_comp u).degree < (crtModulusProd (params.cs.compartment u) params.m).degree := by
      rw [← subsetModulus_def, params.degree_subsetModulus]
      exact (hdeg_comp u).trans_le (WithBot.coe_le_coe.mpr (params.lemma2_iv u))
    refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on _) hdeg_u fun θ hθ ↦ ?_
    have h2 := hpub_cong u θ hθ
    have hsub :
        (s_glob - (s_glob - s_comp u)) % params.m θ =
          (s_glob - deal.publicShare θ) % params.m θ :=
      sub_mod_congr rfl h2
    rwa [sub_sub_cancel] at hsub
  have hglob_eq : s_glob = deal.globalSecretPoly := by
    rcases hcond with h1 | ⟨u, h2a, h2b⟩ | ⟨u, h3a, h3b⟩
    · have hdeg1 : s_glob.degree < (crtModulusProd A₁ params.m).degree := by
        rw [← subsetModulus_def, params.degree_subsetModulus]
        exact hdeg_glob.trans_le (WithBot.coe_le_coe.mpr (params.lemma2_ii h1))
      have hdeg2 :
          deal.globalSecretPoly.degree < (crtModulusProd A₁ params.m).degree := by
        rw [← subsetModulus_def, params.degree_subsetModulus]
        exact (params.lemma2_i_global deal).trans_le
          (WithBot.coe_le_coe.mpr (params.lemma2_ii h1))
      exact eq_of_degree_lt_of_forall_mod_eq (params.pairwise_coprime_on A₁)
        hdeg1 hdeg2 hglob_mod_on_A₁
    · have hsu_eq : s_comp u = deal.compartmentSecretPoly u := by
        have hdeg1 :
            (s_comp u).degree <
              (crtModulusProd (A₁ ∩ params.cs.compartment u) params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          exact (hdeg_comp u).trans_le (WithBot.coe_le_coe.mpr (params.lemma2_ii h2a))
        have hdeg2 :
            (deal.compartmentSecretPoly u).degree <
              (crtModulusProd (A₁ ∩ params.cs.compartment u) params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          exact (params.lemma2_i_compartment deal u).trans_le
            (WithBot.coe_le_coe.mpr (params.lemma2_ii h2a))
        refine eq_of_degree_lt_of_forall_mod_eq (params.pairwise_coprime_on _)
          hdeg1 hdeg2 fun θ hθ ↦ ?_
        have hθ_comp : θ ∈ params.cs.compartment u := (mem_inter.mp hθ).2
        rw [hpriv_cong u θ hθ, deal.privateShare_eq_of_mem_compartment hθ_comp, mod_mod_self]
      let U := params.cs.compartment u ∪ (A₁ \ params.cs.compartment u)
      have hU_card : params.cs.globalThreshold ≤ U.card := by
        rw [card_union_of_disjoint disjoint_sdiff, ← params.cs.compartmentSize_eq_card u, add_comm]
        exact h2b
      have hdeg1 : s_glob.degree < (crtModulusProd U params.m).degree := by
        rw [← subsetModulus_def, params.degree_subsetModulus]
        exact hdeg_glob.trans_le (WithBot.coe_le_coe.mpr (params.lemma2_ii hU_card))
      have hdeg2 :
          deal.globalSecretPoly.degree < (crtModulusProd U params.m).degree := by
        rw [← subsetModulus_def, params.degree_subsetModulus]
        exact (params.lemma2_i_global deal).trans_le
          (WithBot.coe_le_coe.mpr (params.lemma2_ii hU_card))
      refine eq_of_degree_lt_of_forall_mod_eq (params.pairwise_coprime_on U)
        hdeg1 hdeg2 fun θ hθ ↦ ?_
      rcases mem_union.mp hθ with hθu | hθdiff
      · have hpub := hpub_cong u θ hθu
        have htru := (params.lemma3_i deal u).2 θ hθu
        rw [YangDeal.leakagePoly_def] at htru
        have hcong : (s_glob - s_comp u) % params.m θ =
            (deal.globalSecretPoly - deal.compartmentSecretPoly u) % params.m θ :=
          hpub.trans htru.symm
        rw [hsu_eq] at hcong
        have hadd := add_mod_congr hcong (rfl : deal.compartmentSecretPoly u % params.m θ = _)
        rwa [sub_add_cancel, sub_add_cancel] at hadd
      · exact hglob_mod_on_A₁ θ (mem_sdiff.mp hθdiff).1
    · have hgu_eq : s_glob - s_comp u = deal.leakagePoly u := by
        have hU_card :
            params.cs.globalThreshold ≤ (params.cs.compartment u).card := by
          rwa [← params.cs.compartmentSize_eq_card u]
        have hdeg_diff :
            (s_glob - s_comp u).degree <
              (crtModulusProd (params.cs.compartment u) params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          have hcomp_lt_T :
              (s_comp u).degree < (params.globalDegreeThreshold : WithBot ℕ) :=
            (hdeg_comp u).trans_le (WithBot.coe_le_coe.mpr (params.lemma2_iii u))
          exact ((degree_sub_le _ _).trans_lt (max_lt hdeg_glob hcomp_lt_T)).trans_le
            (WithBot.coe_le_coe.mpr (params.lemma2_ii hU_card))
        have hdeg_leak :
            (deal.leakagePoly u).degree <
              (crtModulusProd (params.cs.compartment u) params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          exact (params.lemma3_i_degree deal u).trans_le
            (WithBot.coe_le_coe.mpr (params.lemma2_ii hU_card))
        refine eq_of_degree_lt_of_forall_mod_eq (params.pairwise_coprime_on _)
          hdeg_diff hdeg_leak fun θ hθ ↦ ?_
        exact (hpub_cong u θ hθ).trans ((params.lemma3_i deal u).2 θ hθ).symm
      have hsu_eq : s_comp u = deal.compartmentSecretPoly u := by
        have hdeg1 :
            (s_comp u).degree < (crtModulusProd A₁ params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          exact (hdeg_comp u).trans_le (WithBot.coe_le_coe.mpr (params.lemma2_ii h3b))
        have hdeg2 :
            (deal.compartmentSecretPoly u).degree < (crtModulusProd A₁ params.m).degree := by
          rw [← subsetModulus_def, params.degree_subsetModulus]
          exact (params.lemma2_i_compartment deal u).trans_le
            (WithBot.coe_le_coe.mpr (params.lemma2_ii h3b))
        refine eq_of_degree_lt_of_forall_mod_eq (params.pairwise_coprime_on A₁)
          hdeg1 hdeg2 fun θ hθ ↦ ?_
        have h1 := hglob_mod_on_A₁ θ hθ
        have hsub :
            (s_glob - (s_glob - s_comp u)) % params.m θ =
              (deal.globalSecretPoly - deal.leakagePoly u) % params.m θ := by
          rw [hgu_eq]
          exact sub_mod_congr h1 rfl
        rwa [sub_sub_cancel, YangDeal.leakagePoly_def, sub_sub_cancel] at hsub
      calc
        s_glob = (s_glob - s_comp u) + s_comp u := by ring
        _ = deal.leakagePoly u + deal.compartmentSecretPoly u := by rw [hgu_eq, hsu_eq]
        _ = deal.globalSecretPoly := by rw [YangDeal.leakagePoly_def]; ring
  refine ⟨funext fun u ↦ ?_, hglob_eq⟩
  rw [hcomp_from_glob u, hglob_eq, params.lemma3_iv_compartment deal u]

/-- **Section IV.B main conclusion (`\label{Subsec: discussion}`, lines 318–320)**:
once all published polynomials $\omega_\theta(x)$ ($\theta \in [n]$) are included in the
adversary's view, for every subset $\mathcal{A}_1 \subseteq [n]$ satisfying
`params.AttackCondition A₁` (including unauthorized subsets $\mathcal{A}_1 \notin \Gamma_L$ with
$\lvert\mathcal{A}_1 \cap \gamma_i\rvert < t_i$ or $\lvert\mathcal{A}_1\rvert < t$), the set of
candidate secrets consistent with the adversary's full view collapses to the singleton
$\{s(x)\}$. -/
theorem fullViewConsistentSecretSet_eq_singleton (deal : YangDeal params) {A₁ : Finset (Fin n)}
    (hcond : params.AttackCondition A₁) :
    params.fullViewConsistentSecretSet deal A₁ = {deal.secret} := by
  ext s
  rw [Set.mem_singleton_iff]
  change (∃ (s_comp : Fin q → K[X]) (s_glob : K[X]),
    params.FullViewConsistentCandidate deal A₁ s_comp s_glob ∧
      s = (∑ u : Fin q, s_comp u + s_glob) % params.m₀) ↔ s = deal.secret
  constructor
  · rintro ⟨s_comp, s_glob, hcand, rfl⟩
    rcases params.fullViewConsistentCandidate_unique deal hcond hcand with ⟨rfl, rfl⟩
    exact params.lemma2_v deal
  · rintro rfl
    exact ⟨deal.compartmentSecretPoly, deal.globalSecretPoly,
      params.fullViewConsistentCandidate_true deal A₁, (params.lemma2_v deal).symm⟩

end YangParameters

end Papers.arxiv_2610_06312
