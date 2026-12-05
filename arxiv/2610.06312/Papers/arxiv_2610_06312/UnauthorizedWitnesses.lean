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

public import Papers.arxiv_2610_06312.Cryptanalysis

/-!
# Unauthorized Witnesses and Threshold Degeneration: Corollary 1 and Remark 1

This module formalizes Corollary 1 (`\label{Cor: witnesses}`) and Remark 1
(`\label{Re: degeneration}`) in Section IV.A (`\label{Subsec:attack}`) of Jian Ding, Zhiyuan Guo,
Hongju Li, and Yuying Man, *"Cryptanalysis of a Class of Ideal Secret Sharing Schemes Based on the
CRT for Polynomial Rings"* (`arXiv:2610.06312v1`):

1. **Corollary 1 (`\label{Cor: witnesses}`)**:
   Each of the three conditions of Theorem 1 is satisfied by unauthorized subsets
   $\mathcal{B}_1, \mathcal{B}_2, \mathcal{B}_3 \notin \Gamma_L$ under the respective parameter
   regimes:
   (i) if $n - n_u + t_u - 1 \ge t$ for some $u \in [q]$, then the subset consisting of all
   participants outside $\gamma_u$ together with $t_u - 1$ participants of $\gamma_u$ is
   unauthorized and satisfies Theorem 1(i);
   (ii) if $t_u < n_u$ for some $u \in [q]$, then the subset consisting of $t_u$ participants of
   $\gamma_u$ together with $\max\{0, t - n_u\}$ participants outside $\gamma_u$ is unauthorized
   and satisfies Theorem 1(ii);
   (iii) if $n_u \ge t$ for some $u \in [q]$, then any subset consisting of $t_u$ participants of
   $\gamma_u$ is unauthorized and satisfies Theorem 1(iii).
   Consequently, the scheme of Yang et al. fails `BlocksUnauthorizedReconstruction`,
   `IsNoDiscarding`, `HasUniformPrivacy`, and `IsPerfectIdeal` unless $t_u = n_u$ for all
   $u \in [q]$, in which case $t = n$ and $\Gamma_L = \{\mathcal{P}\}$.
2. **Remark 1 (`\label{Re: degeneration}`)**:
   By Theorem 1(i), the family of reconstructing subsets contains the $(t, n)$-threshold access
   structure `AccessStructure.threshold (Fin n) t`. By Theorem 1(iii), if $n_u \ge t$ for some
   $u \in [q]$, the family of reconstructing subsets contains the $(t_u, n)$-threshold access
   structure `AccessStructure.threshold (Fin n) t_u` (and when $t_u = 1$, any single participant
   breaks the scheme).

## Main declarations

- `Papers.«arxiv-2610.06312».YangParameters.corollary1_i_subset`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_i`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_ii_subset`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_ii`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_iii_subset`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_iii`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_insecure_of_exists_lt`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_not_isPerfectIdeal`,
  `Papers.«arxiv-2610.06312».YangParameters.corollary1_degenerate_of_secure`,
  `Papers.«arxiv-2610.06312».YangParameters.exists_unauthorized_attackCondition_iff`:
  Corollary 1 (`\label{Cor: witnesses}`).
- `Papers.«arxiv-2610.06312».YangParameters.remark1_threshold_t`,
  `Papers.«arxiv-2610.06312».YangParameters.remark1_threshold_tu`,
  `Papers.«arxiv-2610.06312».YangParameters.remark1_single_participant`,
  `Papers.«arxiv-2610.06312».YangParameters.remark1_threshold_t_scheme`,
  `Papers.«arxiv-2610.06312».YangParameters.remark1_threshold_tu_scheme`,
  `Papers.«arxiv-2610.06312».YangParameters.remark1_single_participant_scheme`:
  Remark 1 (`\label{Re: degeneration}`).

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section IV.A, lines 274–295 (`\label{Cor: witnesses}`, Corollary 1):
    `YangParameters.corollary1_i_subset`, `YangParameters.corollary1_i`,
    `YangParameters.corollary1_ii_subset`, `YangParameters.corollary1_ii`,
    `YangParameters.corollary1_iii_subset`, `YangParameters.corollary1_iii`,
    `YangParameters.corollary1_insecure_of_exists_lt`,
    `YangParameters.corollary1_not_isPerfectIdeal`,
    `YangParameters.corollary1_degenerate_of_secure`,
    `YangParameters.exists_unauthorized_attackCondition_iff`.
  - Section IV.A, lines 296–298 (`\label{Re: degeneration}`, Remark 1):
    `YangParameters.remark1_threshold_t`, `YangParameters.remark1_threshold_tu`,
    `YangParameters.remark1_single_participant`, `YangParameters.remark1_threshold_t_scheme`,
    `YangParameters.remark1_threshold_tu_scheme`,
    `YangParameters.remark1_single_participant_scheme`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-! ### 1. Corollary 1 (`\label{Cor: witnesses}`): Unauthorized Subsets That Reconstruct $s(x)$ -/

/-- **Corollary 1(i), explicit subset characterization (`\label{Cor: witnesses}`,
lines 277 & 287)**:
if $n - n_u + t_u - 1 \ge t$ for some $u \in [q]$, then for any subset $S_u \subseteq \gamma_u$
of cardinality $\lvert S_u\rvert = t_u - 1$, the subset
$\mathcal{B}_1 = (\mathcal{P} \setminus \gamma_u) \cup S_u$ is unauthorized
($\mathcal{B}_1 \notin \Gamma_L$), satisfies Theorem 1(i) ($\lvert\mathcal{B}_1\rvert \ge t$),
and reconstructs the secret $s(x)$ with the public board. -/
theorem corollary1_i_subset {u : Fin q}
    (hparam : params.cs.globalThreshold ≤
      n - params.cs.compartmentSize u + params.cs.compartmentThreshold u - 1)
    {Su : Finset (Fin n)} (hSu_sub : Su ⊆ params.cs.compartment u)
    (hSu_card : Su.card = params.cs.compartmentThreshold u - 1) :
    let B₁ := (univ \ params.cs.compartment u) ∪ Su
    B₁ ∉ params.cs.toAccessStructure ∧
      params.cs.globalThreshold ≤ B₁.card ∧
      params.CanReconstructWithPublicBoard B₁ := by
  intro B₁
  have hdisj : Disjoint (univ \ params.cs.compartment u) Su :=
    disjoint_sdiff_self_left.mono_right hSu_sub
  have hB₁_card :
      B₁.card = (n - params.cs.compartmentSize u) + (params.cs.compartmentThreshold u - 1) := by
    dsimp only [B₁]
    rw [card_union_of_disjoint hdisj, params.cs.card_compl_compartment u, Fintype.card_fin,
      hSu_card]
  have htu_pos : 0 < params.cs.compartmentThreshold u := params.cs.compartmentThreshold_pos u
  have hnu_le : params.cs.compartmentSize u ≤ n := params.compartmentSize_le_n u
  have hB₁_ge_t : params.cs.globalThreshold ≤ B₁.card := by omega
  have hB₁_inter : B₁ ∩ params.cs.compartment u = Su := by
    dsimp only [B₁]
    rw [union_inter_distrib_right]
    have hempty : (univ \ params.cs.compartment u) ∩ params.cs.compartment u = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left
    rw [hempty, empty_union, inter_eq_left.mpr hSu_sub]
  have hB₁_unauth : B₁ ∉ params.cs.toAccessStructure := by
    intro hmem
    have hge := ((CompartmentedAccessStructure.mem_toAccessStructure_iff params.cs).mp hmem).1 u
    rw [hB₁_inter, hSu_card] at hge
    omega
  exact ⟨hB₁_unauth, hB₁_ge_t, params.theorem1_attack (Or.inl hB₁_ge_t)⟩

/-- **Corollary 1(i), existence of unauthorized witness $\mathcal{B}_1$ (`\label{Cor: witnesses}`,
line 277)**:
if $n - n_u + t_u - 1 \ge t$ for some $u \in [q]$, then there exists a subset
$\mathcal{B}_1 \subseteq [n]$ consisting of all participants outside $\gamma_u$ together with
$t_u - 1$ participants of $\gamma_u$ that is unauthorized ($\mathcal{B}_1 \notin \Gamma_L$),
satisfies Theorem 1(i), and reconstructs the secret $s(x)$ with the public board. -/
theorem corollary1_i {u : Fin q}
    (hparam : params.cs.globalThreshold ≤
      n - params.cs.compartmentSize u + params.cs.compartmentThreshold u - 1) :
    ∃ B₁ : Finset (Fin n),
      (∃ Su ⊆ params.cs.compartment u,
        Su.card = params.cs.compartmentThreshold u - 1 ∧
          B₁ = (univ \ params.cs.compartment u) ∪ Su) ∧
      B₁ ∉ params.cs.toAccessStructure ∧
      params.cs.globalThreshold ≤ B₁.card ∧
      params.CanReconstructWithPublicBoard B₁ := by
  have hle : params.cs.compartmentThreshold u - 1 ≤ (params.cs.compartment u).card := by
    have := params.cs.compartmentThreshold_le u
    omega
  obtain ⟨Su, hSu_sub, hSu_card⟩ := exists_subset_card_eq hle
  have hmain := params.corollary1_i_subset hparam hSu_sub hSu_card
  exact ⟨(univ \ params.cs.compartment u) ∪ Su, ⟨Su, hSu_sub, hSu_card, rfl⟩, hmain⟩

/-- **Corollary 1(ii), explicit subset characterization (`\label{Cor: witnesses}`,
lines 278 & 289)**:
if $t_u < n_u$ for some $u \in [q]$, then for any subset $S_u \subseteq \gamma_u$ of cardinality
$t_u$ and any subset $S_{\mathrm{out}} \subseteq \mathcal{P} \setminus \gamma_u$ of cardinality
$\max\{0, t - n_u\} = t - n_u$, the subset $\mathcal{B}_2 = S_u \cup S_{\mathrm{out}}$ is
unauthorized ($\mathcal{B}_2 \notin \Gamma_L$), satisfies Theorem 1(ii), and reconstructs the
secret $s(x)$ with the public board. -/
theorem corollary1_ii_subset {u : Fin q}
    (hlt : params.cs.compartmentThreshold u < params.cs.compartmentSize u)
    {Su Sout : Finset (Fin n)}
    (hSu_sub : Su ⊆ params.cs.compartment u)
    (hSu_card : Su.card = params.cs.compartmentThreshold u)
    (hSout_sub : Sout ⊆ univ \ params.cs.compartment u)
    (hSout_card : Sout.card = params.cs.globalThreshold - params.cs.compartmentSize u) :
    let B₂ := Su ∪ Sout
    B₂ ∉ params.cs.toAccessStructure ∧
      (params.cs.compartmentThreshold u ≤ (B₂ ∩ params.cs.compartment u).card ∧
        params.cs.globalThreshold ≤
          (B₂ \ params.cs.compartment u).card + params.cs.compartmentSize u) ∧
      params.CanReconstructWithPublicBoard B₂ := by
  intro B₂
  have hdisj_u_out : Disjoint (params.cs.compartment u) Sout :=
    disjoint_sdiff_self_right.mono_right hSout_sub
  have hdisj : Disjoint Su Sout := hdisj_u_out.mono_left hSu_sub
  have hB₂_inter_u : B₂ ∩ params.cs.compartment u = Su := by
    dsimp only [B₂]
    have hempty : Sout ∩ params.cs.compartment u = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hdisj_u_out.symm
    rw [union_inter_distrib_right, inter_eq_left.mpr hSu_sub, hempty, union_empty]
  have hB₂_sdiff_u : B₂ \ params.cs.compartment u = Sout := by
    dsimp only [B₂]
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hSu_sub, empty_union,
      sdiff_eq_self_of_disjoint hdisj_u_out.symm]
  have hcond_ii_a : params.cs.compartmentThreshold u ≤ (B₂ ∩ params.cs.compartment u).card := by
    rw [hB₂_inter_u, hSu_card]
  have hcond_ii_b :
      params.cs.globalThreshold ≤
        (B₂ \ params.cs.compartment u).card + params.cs.compartmentSize u := by
    rw [hB₂_sdiff_u, hSout_card]
    omega
  have hB₂_unauth : B₂ ∉ params.cs.toAccessStructure := by
    intro hmem
    rcases (CompartmentedAccessStructure.mem_toAccessStructure_iff params.cs).mp hmem with
      ⟨hcomp, hglob⟩
    rcases le_or_gt params.cs.globalThreshold (params.cs.compartmentSize u) with
      hnu_ge | hnu_lt
    · have hSout_empty : Sout = ∅ := by
        rw [← card_eq_zero, hSout_card]
        omega
      have hB₂_sub_u : B₂ ⊆ params.cs.compartment u := by
        dsimp only [B₂]
        rw [hSout_empty, union_empty]
        exact hSu_sub
      obtain ⟨w, hwu⟩ := params.exists_ne_compartment u
      have hdisj_uw : Disjoint (params.cs.compartment u) (params.cs.compartment w) :=
        params.cs.pairwise_disjoint hwu.symm
      have hB₂_inter_w : B₂ ∩ params.cs.compartment w = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_uw.mono_left hB₂_sub_u)
      have hgw := hcomp w
      rw [hB₂_inter_w, card_empty] at hgw
      exact not_lt_of_ge hgw (params.cs.compartmentThreshold_pos w)
    · have hB₂_card :
          B₂.card =
            params.cs.compartmentThreshold u +
              (params.cs.globalThreshold - params.cs.compartmentSize u) := by
        dsimp only [B₂]
        rw [card_union_of_disjoint hdisj, hSu_card, hSout_card]
      omega
  have hcond : params.AttackCondition B₂ := Or.inr (Or.inl ⟨u, hcond_ii_a, hcond_ii_b⟩)
  exact ⟨hB₂_unauth, ⟨hcond_ii_a, hcond_ii_b⟩, params.theorem1_attack hcond⟩

/-- **Corollary 1(ii), existence of unauthorized witness $\mathcal{B}_2$ (`\label{Cor: witnesses}`,
line 278)**:
if $t_u < n_u$ for some $u \in [q]$, then there exists a subset $\mathcal{B}_2 \subseteq [n]$
consisting of $t_u$ participants of $\gamma_u$ together with $\max\{0, t - n_u\}$ participants
outside $\gamma_u$ that is unauthorized ($\mathcal{B}_2 \notin \Gamma_L$), satisfies Theorem 1(ii),
and reconstructs the secret $s(x)$ with the public board. -/
theorem corollary1_ii {u : Fin q}
    (hlt : params.cs.compartmentThreshold u < params.cs.compartmentSize u) :
    ∃ B₂ : Finset (Fin n),
      (∃ (Su : Finset (Fin n)) (Sout : Finset (Fin n)),
        Su ⊆ params.cs.compartment u ∧
          Su.card = params.cs.compartmentThreshold u ∧
          Sout ⊆ univ \ params.cs.compartment u ∧
          Sout.card = params.cs.globalThreshold - params.cs.compartmentSize u ∧
          B₂ = Su ∪ Sout) ∧
      B₂ ∉ params.cs.toAccessStructure ∧
      (params.cs.compartmentThreshold u ≤ (B₂ ∩ params.cs.compartment u).card ∧
        params.cs.globalThreshold ≤
          (B₂ \ params.cs.compartment u).card + params.cs.compartmentSize u) ∧
      params.CanReconstructWithPublicBoard B₂ := by
  have hSu_le : params.cs.compartmentThreshold u ≤ (params.cs.compartment u).card :=
    params.cs.compartmentThreshold_le u
  have hSout_le :
      params.cs.globalThreshold - params.cs.compartmentSize u ≤
        (univ \ params.cs.compartment u).card := by
    rw [params.cs.card_compl_compartment u, Fintype.card_fin]
    exact Nat.sub_le_sub_right params.globalThreshold_le_n _
  obtain ⟨Su, hSu_sub, hSu_card⟩ := exists_subset_card_eq hSu_le
  obtain ⟨Sout, hSout_sub, hSout_card⟩ := exists_subset_card_eq hSout_le
  have hmain := params.corollary1_ii_subset hlt hSu_sub hSu_card hSout_sub hSout_card
  exact ⟨Su ∪ Sout, ⟨Su, Sout, hSu_sub, hSu_card, hSout_sub, hSout_card, rfl⟩, hmain⟩

/-- **Corollary 1(iii), universal subset characterization (`\label{Cor: witnesses}`,
lines 279 & 291)**:
if $n_u \ge t$ for some $u \in [q]$, then *every* subset $\mathcal{B}_3 \subseteq \gamma_u$ of
cardinality $\lvert\mathcal{B}_3\rvert = t_u$ is unauthorized ($\mathcal{B}_3 \notin \Gamma_L$),
satisfies Theorem 1(iii), and reconstructs the secret $s(x)$ with the public board. -/
theorem corollary1_iii_subset {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u)
    {B₃ : Finset (Fin n)} (hB₃_sub : B₃ ⊆ params.cs.compartment u)
    (hB₃_card : B₃.card = params.cs.compartmentThreshold u) :
    B₃ ∉ params.cs.toAccessStructure ∧
      (params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
        params.cs.compartmentThreshold u ≤ B₃.card) ∧
      params.CanReconstructWithPublicBoard B₃ := by
  have hB₃_unauth : B₃ ∉ params.cs.toAccessStructure := by
    intro hmem
    rcases (CompartmentedAccessStructure.mem_toAccessStructure_iff params.cs).mp hmem with
      ⟨hcomp, _⟩
    obtain ⟨w, hwu⟩ := params.exists_ne_compartment u
    have hdisj_uw : Disjoint (params.cs.compartment u) (params.cs.compartment w) :=
      params.cs.pairwise_disjoint hwu.symm
    have hB₃_inter_w : B₃ ∩ params.cs.compartment w = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj_uw.mono_left hB₃_sub)
    have hgw := hcomp w
    rw [hB₃_inter_w, card_empty] at hgw
    exact not_lt_of_ge hgw (params.cs.compartmentThreshold_pos w)
  have hcond_iii :
      params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
        params.cs.compartmentThreshold u ≤ B₃.card :=
    ⟨hnu, le_of_eq hB₃_card.symm⟩
  have hcond : params.AttackCondition B₃ := Or.inr (Or.inr ⟨u, hcond_iii⟩)
  exact ⟨hB₃_unauth, hcond_iii, params.theorem1_attack hcond⟩

/-- **Corollary 1(iii), existence of unauthorized witness $\mathcal{B}_3$ (`\label{Cor: witnesses}`,
line 279)**:
if $n_u \ge t$ for some $u \in [q]$, then there exists a subset $\mathcal{B}_3 \subseteq \gamma_u$
of cardinality $t_u$ that is unauthorized ($\mathcal{B}_3 \notin \Gamma_L$), satisfies Theorem 1
item (iii), and reconstructs the secret $s(x)$ with the public board. -/
theorem corollary1_iii {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u) :
    ∃ B₃ ⊆ params.cs.compartment u,
      B₃.card = params.cs.compartmentThreshold u ∧
        B₃ ∉ params.cs.toAccessStructure ∧
        (params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
          params.cs.compartmentThreshold u ≤ B₃.card) ∧
        params.CanReconstructWithPublicBoard B₃ := by
  have hle : params.cs.compartmentThreshold u ≤ (params.cs.compartment u).card :=
    params.cs.compartmentThreshold_le u
  obtain ⟨B₃, hB₃_sub, hB₃_card⟩ := exists_subset_card_eq hle
  have hmain := params.corollary1_iii_subset hnu hB₃_sub hB₃_card
  exact ⟨B₃, hB₃_sub, hB₃_card, hmain⟩

/-- **Corollary 1, insecurity under non-degenerate parameters (`\label{Cor: witnesses}`,
lines 281 & 293)**:
over a finite field `K`, if $t_u \ne n_u$ (hence $t_u < n_u$) for some $u \in [q]$, then there
exists an unauthorized subset $\mathcal{B} \notin \Gamma_L$ that can reconstruct the secret
$s(x)$, refuting `BlocksUnauthorizedReconstruction`, `IsNoDiscarding`, and `HasUniformPrivacy`. -/
theorem corollary1_insecure_of_exists_lt [Fintype K] [DecidableEq K]
    (hex : ∃ u : Fin q, params.cs.compartmentThreshold u < params.cs.compartmentSize u) :
    (∃ B ∉ params.cs.toAccessStructure,
      params.CanReconstructWithPublicBoard B ∧
        params.yangSecretSharingScheme.CanReconstruct B) ∧
      ¬ params.yangSecretSharingScheme.BlocksUnauthorizedReconstruction ∧
      ¬ params.yangSecretSharingScheme.IsNoDiscarding ∧
      ¬ params.yangSecretSharingScheme.HasUniformPrivacy := by
  obtain ⟨u, hlt⟩ := hex
  obtain ⟨B₂, _, hB₂_unauth, hB₂_ii, hrec_pub⟩ := params.corollary1_ii hlt
  have hcond : params.AttackCondition B₂ := Or.inr (Or.inl ⟨u, hB₂_ii⟩)
  have hrec_scheme : params.yangSecretSharingScheme.CanReconstruct B₂ :=
    params.theorem1_canReconstruct hcond
  have hB₂_acc : B₂ ∉ params.yangSecretSharingScheme.access := by
    simpa [yangSecretSharingScheme_access] using hB₂_unauth
  have hnot_block :
      ¬ params.yangSecretSharingScheme.BlocksUnauthorizedReconstruction :=
    fun hblock ↦ hblock B₂ hB₂_acc hrec_scheme
  have hnot_nd : ¬ params.yangSecretSharingScheme.IsNoDiscarding :=
    hrec_scheme.not_isNoDiscarding
      (by simpa [yangSecretSharingScheme_secrets] using params.two_le_card_secretFinset) hB₂_acc
  have hnot_priv : ¬ params.yangSecretSharingScheme.HasUniformPrivacy :=
    hrec_scheme.not_hasUniformPrivacy
      (by simpa [yangSecretSharingScheme_secrets] using params.two_le_card_secretFinset) hB₂_acc
  exact ⟨⟨B₂, hB₂_unauth, hrec_pub, hrec_scheme⟩, hnot_block, hnot_nd, hnot_priv⟩

/-- Over a finite field `K` (with `[Nonempty (Fin n)]`), non-degenerate parameters
($\exists u,\, t_u < n_u$) also refute `IsPerfectIdeal`. -/
theorem corollary1_not_isPerfectIdeal [Fintype K] [DecidableEq K] [Nonempty (Fin n)]
    (hex : ∃ u : Fin q, params.cs.compartmentThreshold u < params.cs.compartmentSize u) :
    ¬ params.yangSecretSharingScheme.IsPerfectIdeal := by
  have hinsec := params.corollary1_insecure_of_exists_lt hex
  exact fun hpi ↦ hinsec.2.2.2 hpi.1

/-- **Corollary 1, degeneracy of secure parameters (`\label{Cor: witnesses}`,
lines 281 & 293–294)**:
if no unauthorized subset $\mathcal{B} \notin \Gamma_L$ can reconstruct the secret in
`params.yangSecretSharingScheme`, then $t_u = n_u$ for all $u \in [q]$, $t = n$, and
$\Gamma_L = \{\mathcal{P}\}$. -/
theorem corollary1_degenerate_of_secure [Fintype K]
    (hsec : params.yangSecretSharingScheme.BlocksUnauthorizedReconstruction) :
    (∀ u : Fin q, params.cs.compartmentThreshold u = params.cs.compartmentSize u) ∧
      params.cs.globalThreshold = n ∧
      params.cs.toAccessStructure.authorized = {(univ : Finset (Fin n))} := by
  classical
  have hall : ∀ u : Fin q, params.cs.compartmentThreshold u = params.cs.compartmentSize u := by
    intro u
    by_contra hne
    have hlt : params.cs.compartmentThreshold u < params.cs.compartmentSize u :=
      lt_of_le_of_ne (params.cs.compartmentThreshold_le u) hne
    exact (params.corollary1_insecure_of_exists_lt ⟨u, hlt⟩).2.1 hsec
  have hdeg := params.cs.globalThreshold_eq_and_eq_singleton_univ hall
  rw [Fintype.card_fin] at hdeg
  exact ⟨hall, hdeg⟩

/-- **Corollary 1, exact characterization of unauthorized Theorem 1 attacks
(`\label{Cor: witnesses}`)**:
an unauthorized subset $\mathcal{B} \notin \Gamma_L$ satisfying one of the three attack
conditions of Theorem 1 exists if and only if $t_u < n_u$ for some $u \in [q]$. -/
theorem exists_unauthorized_attackCondition_iff :
    (∃ B ∉ params.cs.toAccessStructure, params.AttackCondition B) ↔
      ∃ u : Fin q, params.cs.compartmentThreshold u < params.cs.compartmentSize u := by
  constructor
  · rintro ⟨B, hBunauth, hcond⟩
    by_contra hnot
    push Not at hnot
    have hall : ∀ u : Fin q, params.cs.compartmentThreshold u = params.cs.compartmentSize u :=
      fun u ↦ le_antisymm (params.cs.compartmentThreshold_le u) (hnot u)
    rcases params.cs.globalThreshold_eq_and_eq_singleton_univ hall with ⟨ht, hlcas⟩
    rw [Fintype.card_fin] at ht
    have hB_le : B.card ≤ n := by
      have h := card_le_card (subset_univ B)
      rwa [card_fin] at h
    have hB_lt_n : B.card < n := by
      refine lt_of_le_of_ne hB_le fun hEq ↦ hBunauth ?_
      change B ∈ params.cs.toAccessStructure.authorized
      rw [hlcas, Set.mem_singleton_iff]
      exact eq_univ_of_card B (by rw [Fintype.card_fin]; exact hEq)
    rcases hcond with h1 | ⟨u, h2a, h2b⟩ | ⟨u, h3a, _⟩
    · omega
    · have hinter_le : (B ∩ params.cs.compartment u).card ≤ params.cs.compartmentSize u := by
        rw [params.cs.compartmentSize_eq_card u]
        exact card_le_card inter_subset_right
      have hinter_eq : (B ∩ params.cs.compartment u).card = params.cs.compartmentSize u := by
        have := hall u
        omega
      have hsplit :
          (B ∩ params.cs.compartment u).card + (B \ params.cs.compartment u).card = B.card :=
        card_inter_add_card_sdiff B (params.cs.compartment u)
      omega
    · obtain ⟨w, hwu⟩ := params.exists_ne_compartment u
      have hdisj : Disjoint (params.cs.compartment u) (params.cs.compartment w) :=
        params.cs.pairwise_disjoint hwu.symm
      have hsum_le :
          params.cs.compartmentSize u + params.cs.compartmentSize w ≤ n := by
        rw [params.cs.compartmentSize_eq_card u, params.cs.compartmentSize_eq_card w,
          ← card_union_of_disjoint hdisj]
        have h := card_le_card (subset_univ (params.cs.compartment u ∪ params.cs.compartment w))
        rwa [card_fin] at h
      have hnw_pos : 0 < params.cs.compartmentSize w := by
        rw [← hall w]
        exact params.cs.compartmentThreshold_pos w
      omega
  · rintro ⟨u, hlt⟩
    obtain ⟨B₂, _, hB₂_unauth, hB₂_ii, _⟩ := params.corollary1_ii hlt
    exact ⟨B₂, hB₂_unauth, Or.inr (Or.inl ⟨u, hB₂_ii⟩)⟩

/-! ### 2. Remark 1 (`\label{Re: degeneration}`): Collapse to Threshold Access Structures -/

/-- **Remark 1, first part (`\label{Re: degeneration}`, lines 296–297)**:
by Theorem 1(i), the compartment thresholds play no role at all — every subset
$\mathcal{B}$ in `AccessStructure.threshold (Fin n) params.cs.globalThreshold` reconstructs the
secret with the public board. -/
theorem remark1_threshold_t :
    (AccessStructure.threshold (Fin n) params.cs.globalThreshold : Set (Finset (Fin n))) ⊆
      {B : Finset (Fin n) | params.CanReconstructWithPublicBoard B} := by
  intro B hB
  change B ∈ AccessStructure.threshold (Fin n) params.cs.globalThreshold at hB
  rw [AccessStructure.mem_threshold] at hB
  exact params.theorem1_attack (Or.inl hB)

/-- **Remark 1, second part (`\label{Re: degeneration}`, lines 297–298)**:
by Theorem 1(iii), if $n_u \ge t$ for some $u \in [q]$, any $t_u$ participants (from whatever
compartments) reconstruct the secret with the public board, so the reconstructing family contains
`AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u)`. -/
theorem remark1_threshold_tu {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u) :
    (AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u) :
        Set (Finset (Fin n))) ⊆
      {B : Finset (Fin n) | params.CanReconstructWithPublicBoard B} := by
  intro B hB
  change B ∈ AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u) at hB
  rw [AccessStructure.mem_threshold] at hB
  exact params.theorem1_attack (Or.inr (Or.inr ⟨u, hnu, hB⟩))

/-- **Remark 1, single-participant break (`\label{Re: degeneration}`, line 298)**:
if $n_u \ge t$ and $t_u = 1$ for some $u \in [q]$, then *any* single participant
$\theta \in \mathcal{P}$ can reconstruct the secret $s(x)$ alone with the public board. -/
theorem remark1_single_participant {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u)
    (htu : params.cs.compartmentThreshold u = 1) (θ : Fin n) :
    params.CanReconstructWithPublicBoard {θ} := by
  apply params.remark1_threshold_tu hnu
  change ({θ} : Finset (Fin n)) ∈
    AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u)
  rw [AccessStructure.mem_threshold, htu, card_singleton]

/-- Scheme-level version of Remark 1(i) over a finite field `K`: every coalition in
`AccessStructure.threshold (Fin n) params.cs.globalThreshold` reconstructs in
`params.yangSecretSharingScheme`. -/
theorem remark1_threshold_t_scheme [Fintype K] :
    (AccessStructure.threshold (Fin n) params.cs.globalThreshold : Set (Finset (Fin n))) ⊆
      {B : Finset (Fin n) | params.yangSecretSharingScheme.CanReconstruct B} := by
  intro B hB
  change B ∈ AccessStructure.threshold (Fin n) params.cs.globalThreshold at hB
  rw [AccessStructure.mem_threshold] at hB
  exact params.theorem1_canReconstruct (Or.inl hB)

/-- Scheme-level version of Remark 1(ii) over a finite field `K`: if $n_u \ge t$, every coalition
in `AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u)` reconstructs in
`params.yangSecretSharingScheme`. -/
theorem remark1_threshold_tu_scheme [Fintype K] {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u) :
    (AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u) :
        Set (Finset (Fin n))) ⊆
      {B : Finset (Fin n) | params.yangSecretSharingScheme.CanReconstruct B} := by
  intro B hB
  change B ∈ AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u) at hB
  rw [AccessStructure.mem_threshold] at hB
  exact params.theorem1_canReconstruct (Or.inr (Or.inr ⟨u, hnu, hB⟩))

/-- Scheme-level single-participant break of Remark 1 over a finite field `K`: if $n_u \ge t$
and $t_u = 1$, any single participant `{θ}` reconstructs in `params.yangSecretSharingScheme`. -/
theorem remark1_single_participant_scheme [Fintype K] {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u)
    (htu : params.cs.compartmentThreshold u = 1) (θ : Fin n) :
    params.yangSecretSharingScheme.CanReconstruct {θ} := by
  apply params.remark1_threshold_tu_scheme hnu
  change ({θ} : Finset (Fin n)) ∈
    AccessStructure.threshold (Fin n) (params.cs.compartmentThreshold u)
  rw [AccessStructure.mem_threshold, htu, card_singleton]

end YangParameters

end Papers.arxiv_2610_06312
