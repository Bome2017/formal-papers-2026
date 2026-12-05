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

public import Papers.arxiv_2610_06312.YangScheme

/-!
# Cryptanalysis of the Scheme of Yang et al.: Theorem 1

This module formalizes Theorem 1 (`\label{Th: attack}`) in Section IV.A (`\label{Subsec:attack}`)
of Jian Ding, Zhiyuan Guo, Hongju Li, and Yuying Man, *"Cryptanalysis of a Class of Ideal Secret
Sharing Schemes Based on the CRT for Polynomial Rings"* (`arXiv:2610.06312v1`):

- **Theorem 1 (`\label{Th: attack}`)**:
  In the scheme of Yang et al., the participants in $\mathcal{B} \subseteq [n]$ (with
  $\mathcal{B}^{(u)} = \mathcal{B} \cap \gamma_u$) can reconstruct the secret $s(x)$ from their
  private shares $\{s_\theta(x) : \theta \in \mathcal{B}\}$ and the published polynomials
  $\{\omega_\theta(x) : \theta \in [n]\}$ if one of the following three conditions holds:
  (i) $\lvert\mathcal{B}\rvert \ge t$;
  (ii) $\lvert\mathcal{B}^{(u)}\rvert \ge t_u$ and
  $\lvert\mathcal{B} \setminus \gamma_u\rvert + n_u \ge t$ for some $u \in [q]$;
  (iii) $n_u \ge t$ and $\lvert\mathcal{B}\rvert \ge t_u$ for some $u \in [q]$.
  Furthermore, every authorized subset $\mathcal{B} \in \Gamma_L$ satisfies conditions (i) and
  (ii).
- **Empty-coalition public-board remark (`canReconstructWithPublicBoard_empty_of_all_ge`)**:
  When $n_u \ge t$ for *every* $u \in [q]$ and $(q + 1 : K) = 0$, the public board $\omega$ alone
  reconstructs $s(x)$ (`CanReconstructWithPublicBoard ∅`), highlighting the distinction between
  the public-board coalition model and `yangSecretSharingScheme.CanReconstruct ∅` (which fails).

## Main declarations

- `Papers.«arxiv-2610.06312».YangParameters.AttackCondition`:
  the three attack conditions (i), (ii), (iii) of Theorem 1 (`\label{Th: attack}`).
- `Papers.«arxiv-2610.06312».YangParameters.theorem1_case_i`,
  `Papers.«arxiv-2610.06312».YangParameters.theorem1_case_ii`,
  `Papers.«arxiv-2610.06312».YangParameters.theorem1_case_iii`,
  `Papers.«arxiv-2610.06312».YangParameters.theorem1_attack`,
  `Papers.«arxiv-2610.06312».YangParameters.theorem1_canReconstruct`,
  `Papers.«arxiv-2610.06312».YangParameters.theorem1_authorized_satisfies_i_and_ii`:
  Theorem 1 (`\label{Th: attack}`).
- `Papers.«arxiv-2610.06312».YangParameters.canReconstructWithPublicBoard_empty_of_all_ge`:
  public-board secret recovery with $B = \emptyset$ when $\forall u,\, n_u \ge t$ and
  $(q + 1 : K) = 0$.

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section IV.A, lines 232–272 (`\label{Th: attack}`, Theorem 1):
    `YangParameters.AttackCondition`, `YangParameters.nonempty_of_attackCondition`,
    `YangParameters.attackGlobalPolyCase1`, `YangParameters.attackSecretCase1`,
    `YangParameters.attackCompartmentPolyCase2`, `YangParameters.attackLeakagePolyCase2`,
    `YangParameters.attackGlobalPolyCase2`, `YangParameters.attackSecretCase2`,
    `YangParameters.attackCompartmentPolyCase3`, `YangParameters.attackGlobalPolyCase3`,
    `YangParameters.attackSecretCase3`, `YangParameters.theorem1_case_i`,
    `YangParameters.theorem1_case_ii`, `YangParameters.theorem1_case_iii`,
    `YangParameters.theorem1_attack`, `YangParameters.theorem1_canReconstruct`,
    `YangParameters.theorem1_authorized_satisfies_i_and_ii`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

namespace YangParameters

variable {n q : ℕ} {K : Type*} [Field K] (params : YangParameters n q K)

/-! ### 1. Theorem 1 (`\label{Th: attack}`): Three Families of Reconstructing Coalitions -/

/-- **Theorem 1 Case (i) global secret polynomial recovery (lines 245–249)**:
recover $s'_{q+1}(x)$ via CRT over $\mathcal{B}$ from $c_\theta(x)$ ($\theta \in \mathcal{B}$). -/
noncomputable def attackGlobalPolyCase1 (B : Finset (Fin n))
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.reconstructGlobalSecretPoly B (extendSubsetShares B s_sub) ω

/-- **Theorem 1 Case (i) secret recovery**:
recover $s(x)$ from `attackGlobalPolyCase1` and $\omega$ via Lemma 3(iv). -/
noncomputable def attackSecretCase1 (B : Finset (Fin n))
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.secretFromGlobalPoly ω (params.attackGlobalPolyCase1 B s_sub ω)

/-- **Theorem 1, Case (i) (`\label{Th: attack}`, lines 245–249)**:
if $\lvert\mathcal{B}\rvert \ge t$, then `attackGlobalPolyCase1` recovers $s'_{q+1}(x)$ and
`attackSecretCase1` recovers $s(x)$. -/
theorem theorem1_case_i (deal : YangDeal params) {B : Finset (Fin n)}
    (hB : params.cs.globalThreshold ≤ B.card) :
    params.attackGlobalPolyCase1 B (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.globalSecretPoly ∧
    params.attackSecretCase1 B (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.secret := by
  have hglob :
      params.attackGlobalPolyCase1 B (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
        deal.globalSecretPoly := by
    rw [attackGlobalPolyCase1, reconstructGlobalSecretPoly_def]
    have hcongr :
        crtInterpolate B params.m
          (fun θ ↦ params.combinedResidue
            (extendSubsetShares B (fun η : B ↦ deal.privateShare η.1) θ)
            (deal.publicShare θ) θ) =
        crtInterpolate B params.m
          (fun θ ↦ params.combinedResidue (deal.privateShare θ) (deal.publicShare θ) θ) := by
      refine crtInterpolate_congr fun θ hθ ↦ ?_
      rw [extendSubsetShares_eq_of_mem _ hθ]
    rw [hcongr, ← reconstructGlobalSecretPoly_def]
    exact params.reconstructGlobalSecretPoly_eq deal hB
  refine ⟨hglob, ?_⟩
  rw [attackSecretCase1, hglob, (params.lemma3_iv deal).2]

/-- **Theorem 1 Case (ii) compartment polynomial recovery (lines 251–255)**:
recover $s'_u(x)$ via CRT over $\mathcal{B}^{(u)} = \mathcal{B} \cap \gamma_u$. -/
noncomputable def attackCompartmentPolyCase2 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) : K[X] :=
  params.reconstructCompartmentSecretPoly B u (extendSubsetShares B s_sub)

/-- **Theorem 1 Case (ii) leakage polynomial recovery (lines 255–258)**:
recover $g_u(x)$ via CRT over $\gamma_u \cup (\mathcal{B} \setminus \gamma_u)$ from
$\omega_\theta(x)$ on $\gamma_u$ and $c_\theta(x) - s'_u(x)$ on $\mathcal{B} \setminus \gamma_u$. -/
noncomputable def attackLeakagePolyCase2 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  let s_u := params.attackCompartmentPolyCase2 B u s_sub
  let s_ext := extendSubsetShares B s_sub
  crtInterpolate (params.cs.compartment u ∪ (B \ params.cs.compartment u)) params.m
    (fun θ ↦
      if θ ∈ params.cs.compartment u then ω θ
      else params.combinedResidue (s_ext θ) (ω θ) θ - s_u)

/-- **Theorem 1 Case (ii) global secret polynomial recovery (line 258)**:
recover $s'_{q+1}(x) = s'_u(x) + g_u(x)$. -/
noncomputable def attackGlobalPolyCase2 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.attackCompartmentPolyCase2 B u s_sub + params.attackLeakagePolyCase2 B u s_sub ω

/-- **Theorem 1 Case (ii) secret recovery**:
recover $s(x)$ from `attackGlobalPolyCase2` and $\omega$ via Lemma 3(iv). -/
noncomputable def attackSecretCase2 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.secretFromGlobalPoly ω (params.attackGlobalPolyCase2 B u s_sub ω)

/-- **Theorem 1, Case (ii) (`\label{Th: attack}`, lines 251–258)**:
if $\lvert\mathcal{B} \cap \gamma_u\rvert \ge t_u$ and
$\lvert\mathcal{B} \setminus \gamma_u\rvert + n_u \ge t$ for some $u \in [q]$, then
`attackCompartmentPolyCase2` recovers $s'_u(x)$, `attackLeakagePolyCase2` recovers $g_u(x)$,
`attackGlobalPolyCase2` recovers $s'_{q+1}(x)$, and `attackSecretCase2` recovers $s(x)$. -/
theorem theorem1_case_ii (deal : YangDeal params) {B : Finset (Fin n)} {u : Fin q}
    (hBu : params.cs.compartmentThreshold u ≤ (B ∩ params.cs.compartment u).card)
    (hBdiff : params.cs.globalThreshold ≤
      (B \ params.cs.compartment u).card + params.cs.compartmentSize u) :
    params.attackCompartmentPolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) =
      deal.compartmentSecretPoly u ∧
    params.attackLeakagePolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.leakagePoly u ∧
    params.attackGlobalPolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.globalSecretPoly ∧
    params.attackSecretCase2 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.secret := by
  have hsu :
      params.attackCompartmentPolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) =
        deal.compartmentSecretPoly u := by
    rw [attackCompartmentPolyCase2, reconstructCompartmentSecretPoly_def]
    have hcongr :
        crtInterpolate (B ∩ params.cs.compartment u) params.m
          (extendSubsetShares B (fun η : B ↦ deal.privateShare η.1)) =
        crtInterpolate (B ∩ params.cs.compartment u) params.m deal.privateShare := by
      refine crtInterpolate_congr fun θ hθ ↦ ?_
      exact extendSubsetShares_eq_of_mem _ (mem_inter.mp hθ).1
    rw [hcongr, ← reconstructCompartmentSecretPoly_def]
    exact params.reconstructCompartmentSecretPoly_eq deal hBu
  have hgu :
      params.attackLeakagePolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
        deal.leakagePoly u := by
    symm
    dsimp [attackLeakagePolyCase2]
    rw [hsu]
    let U := params.cs.compartment u ∪ (B \ params.cs.compartment u)
    have hU_card : params.cs.globalThreshold ≤ U.card := by
      have hdisj : Disjoint (params.cs.compartment u) (B \ params.cs.compartment u) :=
        disjoint_sdiff
      rw [card_union_of_disjoint hdisj, ← params.cs.compartmentSize_eq_card u, add_comm]
      exact hBdiff
    have hdeg :
        (deal.leakagePoly u).degree < (crtModulusProd U params.m).degree := by
      rw [← subsetModulus_def, params.degree_subsetModulus]
      exact (params.lemma3_i_degree deal u).trans_le
        (WithBot.coe_le_coe.mpr (params.lemma2_ii hU_card))
    refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on U) hdeg fun θ hθ ↦ ?_
    by_cases hθu : θ ∈ params.cs.compartment u
    · simp only [hθu, ↓reduceIte]
      exact (params.lemma3_i deal u).2 θ hθu
    · simp only [hθu, ↓reduceIte]
      have hθdiff : θ ∈ B \ params.cs.compartment u := by
        rcases mem_union.mp hθ with h1 | h2
        · exact False.elim (hθu h1)
        · exact h2
      have hθB : θ ∈ B := (mem_sdiff.mp hθdiff).1
      rw [extendSubsetShares_eq_of_mem _ hθB]
      have hc := params.lemma3_ii deal θ
      have hsub :
          (params.combinedResidue (deal.privateShare θ) (deal.publicShare θ) θ -
            deal.compartmentSecretPoly u) % params.m θ =
          (deal.globalSecretPoly - deal.compartmentSecretPoly u) % params.m θ := by
        refine sub_mod_congr ?_ rfl
        rw [hc, mod_mod_self]
      rw [hsub, YangDeal.leakagePoly_def]
  have hglob :
      params.attackGlobalPolyCase2 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
        deal.globalSecretPoly := by
    rw [attackGlobalPolyCase2, hsu, hgu, YangDeal.leakagePoly_def, add_sub_cancel]
  refine ⟨hsu, hgu, hglob, ?_⟩
  rw [attackSecretCase2, hglob, (params.lemma3_iv deal).2]

/-- **Theorem 1 Case (iii) compartment polynomial recovery (lines 260–267)**:
recover $g_u(x)$ publicly from $\omega$, then recover $s'_u(x)$ via CRT over $\mathcal{B}$ from
$c_\theta(x) - g_u(x)$ ($\theta \in \mathcal{B}$). -/
noncomputable def attackCompartmentPolyCase3 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  let g_u := params.publicLeakageRecover u ω
  let s_ext := extendSubsetShares B s_sub
  crtInterpolate B params.m (fun θ ↦ params.combinedResidue (s_ext θ) (ω θ) θ - g_u)

/-- **Theorem 1 Case (iii) global secret polynomial recovery (line 267)**:
recover $s'_{q+1}(x) = s'_u(x) + g_u(x)$. -/
noncomputable def attackGlobalPolyCase3 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.attackCompartmentPolyCase3 B u s_sub ω + params.publicLeakageRecover u ω

/-- **Theorem 1 Case (iii) secret recovery**:
recover $s(x)$ from `attackGlobalPolyCase3` and $\omega$ via Lemma 3(iv). -/
noncomputable def attackSecretCase3 (B : Finset (Fin n)) (u : Fin q)
    (s_sub : ∀ _ : B, K[X]) (ω : Fin n → K[X]) : K[X] :=
  params.secretFromGlobalPoly ω (params.attackGlobalPolyCase3 B u s_sub ω)

/-- **Theorem 1, Case (iii) (`\label{Th: attack}`, lines 260–267)**:
if $n_u \ge t$ and $\lvert\mathcal{B}\rvert \ge t_u$ for some $u \in [q]$, then
`attackCompartmentPolyCase3` recovers $s'_u(x)$, `attackGlobalPolyCase3` recovers $s'_{q+1}(x)$,
and `attackSecretCase3` recovers $s(x)$. -/
theorem theorem1_case_iii (deal : YangDeal params) {B : Finset (Fin n)} {u : Fin q}
    (hnu : params.cs.globalThreshold ≤ params.cs.compartmentSize u)
    (hB : params.cs.compartmentThreshold u ≤ B.card) :
    params.attackCompartmentPolyCase3 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.compartmentSecretPoly u ∧
    params.attackGlobalPolyCase3 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.globalSecretPoly ∧
    params.attackSecretCase3 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
      deal.secret := by
  have hgu : params.publicLeakageRecover u deal.publicShare = deal.leakagePoly u :=
    params.lemma3_iii deal hnu
  have hsu :
      params.attackCompartmentPolyCase3 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
        deal.compartmentSecretPoly u := by
    symm
    dsimp [attackCompartmentPolyCase3]
    rw [hgu]
    have hdeg :
        (deal.compartmentSecretPoly u).degree < (crtModulusProd B params.m).degree := by
      rw [← subsetModulus_def, params.degree_subsetModulus]
      exact (params.lemma2_i_compartment deal u).trans_le
        (WithBot.coe_le_coe.mpr (params.lemma2_ii hB))
    refine eq_crtInterpolate_of_degree_lt (params.pairwise_coprime_on B) hdeg fun θ hθ ↦ ?_
    rw [extendSubsetShares_eq_of_mem _ hθ]
    have hc := params.lemma3_ii deal θ
    have hsub :
        (params.combinedResidue (deal.privateShare θ) (deal.publicShare θ) θ -
          deal.leakagePoly u) % params.m θ =
        (deal.globalSecretPoly - deal.leakagePoly u) % params.m θ := by
      refine sub_mod_congr ?_ rfl
      rw [hc, mod_mod_self]
    rw [hsub, YangDeal.leakagePoly_def, sub_sub_cancel]
  have hglob :
      params.attackGlobalPolyCase3 B u (fun θ : B ↦ deal.privateShare θ.1) deal.publicShare =
        deal.globalSecretPoly := by
    rw [attackGlobalPolyCase3, hsu, hgu, YangDeal.leakagePoly_def, add_sub_cancel]
  refine ⟨hsu, hglob, ?_⟩
  rw [attackSecretCase3, hglob, (params.lemma3_iv deal).2]

/-- The disjunction of the three conditions of Theorem 1 (`\label{Th: attack}`, lines 235–238)
for a subset $\mathcal{B} \subseteq [n]$:
(i) $\lvert\mathcal{B}\rvert \ge t$; or
(ii) $\exists u \in [q]$, $\lvert\mathcal{B} \cap \gamma_u\rvert \ge t_u$ and
$\lvert\mathcal{B} \setminus \gamma_u\rvert + n_u \ge t$; or
(iii) $\exists u \in [q]$, $n_u \ge t$ and $\lvert\mathcal{B}\rvert \ge t_u$. -/
@[expose] def AttackCondition (B : Finset (Fin n)) : Prop :=
  params.cs.globalThreshold ≤ B.card ∨
    (∃ u : Fin q,
      params.cs.compartmentThreshold u ≤ (B ∩ params.cs.compartment u).card ∧
        params.cs.globalThreshold ≤
          (B \ params.cs.compartment u).card + params.cs.compartmentSize u) ∨
    (∃ u : Fin q,
      params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
        params.cs.compartmentThreshold u ≤ B.card)

/-- Definitional unfolding of `YangParameters.AttackCondition`. -/
theorem attackCondition_def (B : Finset (Fin n)) :
    params.AttackCondition B =
      (params.cs.globalThreshold ≤ B.card ∨
        (∃ u : Fin q,
          params.cs.compartmentThreshold u ≤ (B ∩ params.cs.compartment u).card ∧
            params.cs.globalThreshold ≤
              (B \ params.cs.compartment u).card + params.cs.compartmentSize u) ∨
        (∃ u : Fin q,
          params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
            params.cs.compartmentThreshold u ≤ B.card)) := rfl

/-- Equivalence characterization of `YangParameters.AttackCondition`. -/
@[simp, grind =]
theorem attackCondition_iff (B : Finset (Fin n)) :
    params.AttackCondition B ↔
      params.cs.globalThreshold ≤ B.card ∨
        (∃ u : Fin q,
          params.cs.compartmentThreshold u ≤ (B ∩ params.cs.compartment u).card ∧
            params.cs.globalThreshold ≤
              (B \ params.cs.compartment u).card + params.cs.compartmentSize u) ∨
        (∃ u : Fin q,
          params.cs.globalThreshold ≤ params.cs.compartmentSize u ∧
            params.cs.compartmentThreshold u ≤ B.card) := Iff.rfl

/-- Any subset $\mathcal{B} \subseteq [n]$ satisfying `params.AttackCondition B` is nonempty. -/
theorem nonempty_of_attackCondition {B : Finset (Fin n)} (hcond : params.AttackCondition B) :
    B.Nonempty := by
  have hq : 0 < q := by
    have := params.two_le_q
    omega
  let u₀ : Fin q := ⟨0, hq⟩
  rw [← card_pos]
  rcases hcond with h1 | ⟨u, h2, _⟩ | ⟨u, _, h3⟩
  · exact (params.cs.compartmentThreshold_pos u₀).trans_le
      ((params.cs.compartmentThreshold_le_globalThreshold u₀).trans h1)
  · exact (params.cs.compartmentThreshold_pos u).trans_le
      (h2.trans (card_le_card inter_subset_left))
  · exact (params.cs.compartmentThreshold_pos u).trans_le h3

/-- **Theorem 1 (`\label{Th: attack}`, lines 232–240)**:
In the scheme of Yang et al., if a subset $\mathcal{B} \subseteq [n]$ satisfies any of the three
conditions (i), (ii), or (iii) (`params.AttackCondition B`), then the participants in
$\mathcal{B}$ can reconstruct the secret $s(x)$ from their private shares and the public board. -/
theorem theorem1_attack {B : Finset (Fin n)} (hcond : params.AttackCondition B) :
    params.CanReconstructWithPublicBoard B := by
  rcases hcond with h1 | ⟨u, h2a, h2b⟩ | ⟨u, h3a, h3b⟩
  · exact ⟨fun s_sub ω ↦ params.attackSecretCase1 B s_sub ω,
      fun deal ↦ (params.theorem1_case_i deal h1).2⟩
  · exact ⟨fun s_sub ω ↦ params.attackSecretCase2 B u s_sub ω,
      fun deal ↦ (params.theorem1_case_ii deal h2a h2b).2.2.2⟩
  · exact ⟨fun s_sub ω ↦ params.attackSecretCase3 B u s_sub ω,
      fun deal ↦ (params.theorem1_case_iii deal h3a h3b).2.2⟩

/-- **Theorem 1 (`\label{Th: attack}`) for `yangSecretSharingScheme`**:
over a finite field `K`, if $\mathcal{B} \subseteq [n]$ satisfies `params.AttackCondition B`,
then `params.yangSecretSharingScheme.CanReconstruct B` holds. -/
theorem theorem1_canReconstruct [Fintype K] {B : Finset (Fin n)}
    (hcond : params.AttackCondition B) :
    params.yangSecretSharingScheme.CanReconstruct B :=
  params.canReconstruct_yangSecretSharingScheme_of_nonempty
    (params.nonempty_of_attackCondition hcond) (params.theorem1_attack hcond)

/-- **Theorem 1, authorized subsets satisfy conditions (i) and (ii) (`\label{Th: attack}`,
lines 239 & 269–271)**:
every $\mathcal{B} \in \Gamma_L$ satisfies condition (i) ($\lvert\mathcal{B}\rvert \ge t$) and
condition (ii) for every $u \in [q]$ ($\lvert\mathcal{B}^{(u)}\rvert \ge t_u$ and
$\lvert\mathcal{B} \setminus \gamma_u\rvert + n_u \ge t$). -/
theorem theorem1_authorized_satisfies_i_and_ii {B : Finset (Fin n)}
    (hB : B ∈ params.cs.toAccessStructure) :
    params.cs.globalThreshold ≤ B.card ∧
      ∀ u : Fin q,
        params.cs.compartmentThreshold u ≤ (B ∩ params.cs.compartment u).card ∧
          params.cs.globalThreshold ≤
            (B \ params.cs.compartment u).card + params.cs.compartmentSize u := by
  rcases (CompartmentedAccessStructure.mem_toAccessStructure_iff params.cs).mp hB with
    ⟨hcomp, hglob⟩
  refine ⟨hglob, fun u ↦ ⟨hcomp u, ?_⟩⟩
  have hcard_split :
      (B ∩ params.cs.compartment u).card + (B \ params.cs.compartment u).card = B.card :=
    card_inter_add_card_sdiff B (params.cs.compartment u)
  have hle_nu : (B ∩ params.cs.compartment u).card ≤ params.cs.compartmentSize u := by
    rw [params.cs.compartmentSize_eq_card u]
    exact card_le_card inter_subset_right
  omega

/-- Public-board secret formula when every compartment satisfies $n_u \ge t$ and
$(q + 1 : K) = 0$: $(- \sum_{u=1}^q g_u^{\mathrm{pub}}(x)) \bmod m_0(x)$ recovers $s(x)$ without
any private shares. -/
@[expose] noncomputable def publicBoardSecretOfAllLeakages (ω : Fin n → K[X]) : K[X] :=
  (-∑ u : Fin q, params.publicLeakageRecover u ω) % params.m₀

/-- Definitional unfolding of `YangParameters.publicBoardSecretOfAllLeakages`. -/
theorem publicBoardSecretOfAllLeakages_def (ω : Fin n → K[X]) :
    params.publicBoardSecretOfAllLeakages ω =
      (-∑ u : Fin q, params.publicLeakageRecover u ω) % params.m₀ := rfl

/-- **Empty-coalition public-board recovery when $\forall u,\, n_u \ge t$ and $(q + 1 : K) = 0$**:
when every compartment size meets the global threshold and $\mathrm{char}(K) \mid (q + 1)$, the
public board $\omega$ alone uniquely determines $s(x)$ (`CanReconstructWithPublicBoard ∅`), even
though `yangSecretSharingScheme.CanReconstruct ∅` always fails. -/
theorem canReconstructWithPublicBoard_empty_of_all_ge
    (hchar : ((q + 1 : ℕ) : K) = 0)
    (hall : ∀ u : Fin q, params.cs.globalThreshold ≤ params.cs.compartmentSize u) :
    params.CanReconstructWithPublicBoard ∅ := by
  refine ⟨fun _ ω ↦ params.publicBoardSecretOfAllLeakages ω, fun deal ↦ ?_⟩
  dsimp only
  rw [publicBoardSecretOfAllLeakages_def]
  have hsum_leak :
      ∑ u : Fin q, params.publicLeakageRecover u deal.publicShare =
        ∑ u : Fin q, (deal.globalSecretPoly - deal.compartmentSecretPoly u) := by
    refine sum_congr rfl fun u _ ↦ ?_
    rw [params.lemma3_iii deal (hall u), YangDeal.leakagePoly_def]
  have hsum_sub :
      -∑ u : Fin q, (deal.globalSecretPoly - deal.compartmentSecretPoly u) =
        ∑ u : Fin q, deal.compartmentSecretPoly u + deal.globalSecretPoly := by
    rw [sum_sub_distrib, neg_sub, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq1 : ((q : K[X]) + 1) * deal.globalSecretPoly = 0 := by
      have hC : ((q : K[X]) + 1) = C ((q + 1 : ℕ) : K) := by
        rw [map_natCast, Nat.cast_succ]
      rw [hC, hchar, map_zero, zero_mul]
    calc
      ∑ u : Fin q, deal.compartmentSecretPoly u - (q : K[X]) * deal.globalSecretPoly
        = ∑ u : Fin q, deal.compartmentSecretPoly u - (q : K[X]) * deal.globalSecretPoly +
            ((q : K[X]) + 1) * deal.globalSecretPoly := by rw [hq1, add_zero]
      _ = ∑ u : Fin q, deal.compartmentSecretPoly u + deal.globalSecretPoly := by ring
  rw [hsum_leak, hsum_sub, params.lemma2_v deal]

end YangParameters

end Papers.arxiv_2610_06312
