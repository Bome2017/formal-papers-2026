module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hall.Deficiency

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bipartite Matching Deficiency and Augmenting-Path Reachability (`arXiv:2608.06073`)

Formalization of bipartite matching cardinality, Ore's deficiency identity
$\mathrm{def}(G) = |Q| - \nu(G)$, and augmenting-path reachability chains used in the
capacity-two Hall assignment lemma from Section 2
of Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.bipartiteNbrs`, `Papers.arxiv_2608_06073.bipartiteNbrs_def`,
  `Papers.arxiv_2608_06073.mem_bipartiteNbrs`,
  `Papers.arxiv_2608_06073.mem_biUnion_bipartiteNbrs`: neighborhood of a vertex in a bipartite
  relation `E : P → Q → Prop`.
- `Papers.arxiv_2608_06073.bipartiteMatchingNum`,
  `Papers.arxiv_2608_06073.bipartiteMatchingNum_def`,
  `Papers.arxiv_2608_06073.card_le_bipartiteMatchingNum`,
  `Papers.arxiv_2608_06073.exists_partialInjective_card_eq_bipartiteMatchingNum`,
  `Papers.arxiv_2608_06073.bipartiteMatchingNum_le_iff`: maximum matching number `ν(G)`.
- `Papers.arxiv_2608_06073.card_sub_bipartiteMatchingNum_eq_hallDeficiency`,
  `Papers.arxiv_2608_06073.bipartiteMatchingNum_add_hallDeficiency`,
  `Papers.arxiv_2608_06073.exists_hallDeficiency_witness`: Ore's deficiency identity
  `|Q| - ν(G) = def(G)` and attaining subset `Y ⊆ Q`.
- `Papers.arxiv_2608_06073.augReachQ`, `Papers.arxiv_2608_06073.augReachP`,
  `Papers.arxiv_2608_06073.exists_augReachQ_stable`,
  `Papers.arxiv_2608_06073.exists_augReachP_notMem`,
  `Papers.arxiv_2608_06073.exists_chain_of_augReachP`: alternating reachability layer sets and
  minimal augmenting chain extraction.

## Source correspondence

- `final3__2_.tex` (, lines 100–130):
  - Bipartite neighborhood `Γ_G(Y)` (`lines 100–103`): `bipartiteNbrs`.
  - Ore's deficiency identity `def(G) = |Q| - ν(G) = max_{Y ⊆ Q} (|Y| - |Γ(Y)|)`
    (`lines 103–108`): `bipartiteMatchingNum`, `card_sub_bipartiteMatchingNum_eq_hallDeficiency`,
    `bipartiteMatchingNum_add_hallDeficiency`, `exists_hallDeficiency_witness`.
  - Augmenting-path layer extraction for  (`lines 123–129`):
    `augReachQ`, `augReachP`, `exists_chain_of_augReachP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

open Finset

section Neighborhood

/-- The neighborhood in `P` of a vertex `q : Q` with respect to the bipartite adjacency
relation `E : P → Q → Prop`. -/
noncomputable def bipartiteNbrs {P Q : Type*} [Fintype P] (E : P → Q → Prop) (q : Q) : Finset P :=
  @Finset.filter P (fun p ↦ E p q) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `bipartiteNbrs`. -/
theorem bipartiteNbrs_def {P Q : Type*} [Fintype P] (E : P → Q → Prop) (q : Q) :
    bipartiteNbrs E q =
      @Finset.filter P (fun p ↦ E p q) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `bipartiteNbrs E q` is adjacency to `q` under `E`. -/
@[simp]
theorem mem_bipartiteNbrs {P Q : Type*} [Fintype P] (E : P → Q → Prop) (q : Q) (p : P) :
    p ∈ bipartiteNbrs E q ↔ E p q := by
  classical
  simp [bipartiteNbrs_def]

/-- Membership in the union of `bipartiteNbrs E` over `Y : Finset Q` holds precisely
for vertices in `P` adjacent under `E` to some `q ∈ Y`. -/
theorem mem_biUnion_bipartiteNbrs {P Q : Type*} [Fintype P] [DecidableEq P]
    (E : P → Q → Prop) (Y : Finset Q) (p : P) :
    p ∈ Y.biUnion (bipartiteNbrs E) ↔ ∃ q ∈ Y, E p q := by
  simp

end Neighborhood

section MatchingDeficiency

/-- The maximum cardinality `#D` of a partial injective matching `f : D → P` satisfying
`∀ q : D, E (f q) q`. -/
noncomputable def bipartiteMatchingNum {P Q : Type*} [Fintype P] [Fintype Q]
    (E : P → Q → Prop) : ℕ :=
  (@Finset.filter (Finset Q)
    (fun D ↦ ∃ f : D → P, Function.Injective f ∧ ∀ q : D, f q ∈ bipartiteNbrs E q)
    (Classical.decPred _) (Finset.univ : Finset Q).powerset).sup Finset.card

/-- Definitional characterization of `bipartiteMatchingNum`. -/
theorem bipartiteMatchingNum_def {P Q : Type*} [Fintype P] [Fintype Q] (E : P → Q → Prop) :
    bipartiteMatchingNum E =
      (@Finset.filter (Finset Q)
        (fun D ↦ ∃ f : D → P, Function.Injective f ∧ ∀ q : D, E (f q) q)
        (Classical.decPred _) (Finset.univ : Finset Q).powerset).sup Finset.card := by
  classical
  refine congrArg (Finset.sup · Finset.card) ?_
  ext D
  simp

/-- Every partial injective matching along `E` has domain size at most
`bipartiteMatchingNum E`. -/
theorem card_le_bipartiteMatchingNum {P Q : Type*} [Fintype P] [Fintype Q]
    (E : P → Q → Prop) {D : Finset Q} (f : D → P) (hf : Function.Injective f)
    (hE : ∀ q : D, E (f q) q) :
    #D ≤ bipartiteMatchingNum E := by
  classical
  rw [bipartiteMatchingNum_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ D), ⟨f, hf, hE⟩⟩)

/-- There exists a partial injective matching along `E` attaining `bipartiteMatchingNum E`. -/
theorem exists_partialInjective_card_eq_bipartiteMatchingNum {P Q : Type*} [Fintype P] [Fintype Q]
    (E : P → Q → Prop) :
    ∃ (D : Finset Q) (f : D → P), Function.Injective f ∧ (∀ q : D, E (f q) q) ∧
      #D = bipartiteMatchingNum E := by
  classical
  let valid : Finset (Finset Q) := @Finset.filter (Finset Q)
    (fun D ↦ ∃ f : D → P, Function.Injective f ∧ ∀ q : D, E (f q) q)
    (Classical.decPred _) (Finset.univ : Finset Q).powerset
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨fun q ↦ (Finset.notMem_empty q.1 q.2).elim,
      fun q ↦ (Finset.notMem_empty q.1 q.2).elim,
      fun q ↦ (Finset.notMem_empty q.1 q.2).elim⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_mem_eq_sup valid hne Finset.card
  obtain ⟨f, hf, hE⟩ := (Finset.mem_filter.mp hD).2
  exact ⟨D, f, hf, hE, by rw [bipartiteMatchingNum_def]; exact hmax.symm⟩

/-- The maximum matching cardinality is at most `k` exactly when every partial injective
matching along `E` has domain size at most `k`. -/
theorem bipartiteMatchingNum_le_iff {P Q : Type*} [Fintype P] [Fintype Q]
    (E : P → Q → Prop) (k : ℕ) :
    bipartiteMatchingNum E ≤ k ↔
      ∀ (D : Finset Q) (f : D → P), Function.Injective f → (∀ q : D, E (f q) q) → #D ≤ k := by
  classical
  rw [bipartiteMatchingNum_def, Finset.sup_le_iff]
  constructor
  · intro h D f hf hE
    exact h D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ D), ⟨f, hf, hE⟩⟩)
  · intro h D hD
    obtain ⟨f, hf, hE⟩ := (Finset.mem_filter.mp hD).2
    exact h D f hf hE

/-- Ore's deficiency identity in subtraction form: `|Q| - ν(E) = def(bipartiteNbrs E)`. -/
theorem card_sub_bipartiteMatchingNum_eq_hallDeficiency {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] (E : P → Q → Prop) :
    Fintype.card Q - bipartiteMatchingNum E = Finset.hallDeficiency (bipartiteNbrs E) := by
  obtain ⟨D, _, f, hf, hft, _, hD⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion (bipartiteNbrs E)
  have hle₁ : Fintype.card Q - Finset.hallDeficiency (bipartiteNbrs E) ≤
      bipartiteMatchingNum E := by
    rw [← hD]
    exact card_le_bipartiteMatchingNum E f hf fun q ↦ (mem_bipartiteNbrs E q.1 (f q)).mp (hft q)
  obtain ⟨D', f', hf', hE', hD'⟩ := exists_partialInjective_card_eq_bipartiteMatchingNum E
  have hle₂ : bipartiteMatchingNum E ≤
      Fintype.card Q - Finset.hallDeficiency (bipartiteNbrs E) := by
    rw [← hD']
    exact Finset.card_le_card_sub_hallDeficiency_of_partialInjective (bipartiteNbrs E) D' f' hf'
      fun q ↦ (mem_bipartiteNbrs E q.1 (f' q)).mpr (hE' q)
  have hbd : Finset.hallDeficiency (bipartiteNbrs E) ≤ Fintype.card Q :=
    Finset.hallDeficiency_le_card (bipartiteNbrs E)
  omega

/-- Ore's deficiency identity in additive form: `ν(E) + def(bipartiteNbrs E) = |Q|`. -/
theorem bipartiteMatchingNum_add_hallDeficiency {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] (E : P → Q → Prop) :
    bipartiteMatchingNum E + Finset.hallDeficiency (bipartiteNbrs E) = Fintype.card Q := by
  have hsub := card_sub_bipartiteMatchingNum_eq_hallDeficiency E
  have hbd : Finset.hallDeficiency (bipartiteNbrs E) ≤ Fintype.card Q :=
    Finset.hallDeficiency_le_card (bipartiteNbrs E)
  have hle : bipartiteMatchingNum E ≤ Fintype.card Q :=
    (bipartiteMatchingNum_le_iff E _).mpr fun D _ _ _ ↦ Finset.card_le_univ D
  omega

/-- Some subset `Y ⊆ Q` attains `Finset.hallDeficiency (bipartiteNbrs E)`. -/
theorem exists_hallDeficiency_witness {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] (E : P → Q → Prop) :
    ∃ Y : Finset Q, Y.card - (Y.biUnion (bipartiteNbrs E)).card =
      Finset.hallDeficiency (bipartiteNbrs E) :=
  Finset.exists_card_sub_card_biUnion_eq_hallDeficiency (bipartiteNbrs E)

end MatchingDeficiency

section AugmentingLayers

/-- `Q`-side alternating reachability set at depth `n`, starting from `D \ D_M` and alternating
along `g : D → P` and `m : S → Q`. -/
noncomputable def augReachQ {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) : ℕ → Finset Q
  | 0 => D \ D_M
  | n + 1 =>
    let qSet := augReachQ D_M D S m g n
    let pSet := (qSet ∩ D).attach.image fun q ↦ g ⟨q.1, (Finset.mem_inter.mp q.2).2⟩
    qSet ∪ (pSet ∩ S).attach.image fun p ↦ m ⟨p.1, (Finset.mem_inter.mp p.2).2⟩

/-- `P`-side alternating reachability set at depth `n` along `g : D → P`. -/
noncomputable def augReachP {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) (n : ℕ) : Finset P :=
  (augReachQ D_M D S m g n ∩ D).attach.image fun q ↦ g ⟨q.1, (Finset.mem_inter.mp q.2).2⟩

/-- Membership characterization for `augReachP`. -/
theorem mem_augReachP_iff {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) (n : ℕ) (pk : P) :
    pk ∈ augReachP D_M D S m g n ↔
      ∃ (q : Q) (hq : q ∈ D), q ∈ augReachQ D_M D S m g n ∧ g ⟨q, hq⟩ = pk := by
  simp only [augReachP, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_inter]
  constructor
  · rintro ⟨q, ⟨hqA, hqD⟩, hgp⟩
    exact ⟨q, hqD, hqA, hgp⟩
  · rintro ⟨q, hqD, hqA, hgp⟩
    exact ⟨q, ⟨hqA, hqD⟩, hgp⟩

/-- One-step recurrence for `augReachQ`. -/
theorem augReachQ_succ {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) (n : ℕ) (q : Q) :
    q ∈ augReachQ D_M D S m g (n + 1) ↔
      q ∈ augReachQ D_M D S m g n ∨
        ∃ (p : P) (hp : p ∈ S), p ∈ augReachP D_M D S m g n ∧ m ⟨p, hp⟩ = q := by
  simp only [augReachQ, augReachP, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_inter]
  constructor
  · rintro (hq | ⟨p, ⟨hpB, hpS⟩, hmq⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨p, hpS, hpB, hmq⟩
  · rintro (hq | ⟨p, hpS, hpB, hmq⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨p, ⟨hpB, hpS⟩, hmq⟩

/-- Monotonicity of `augReachQ` in the depth parameter. -/
theorem augReachQ_mono {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) {i j : ℕ} (hij : i ≤ j) :
    augReachQ D_M D S m g i ⊆ augReachQ D_M D S m g j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro q hq
    exact (augReachQ_succ D_M D S m g _ q).mpr (Or.inl (ih hq))

/-- The alternating reachability sets stabilize within `Fintype.card Q` steps. -/
theorem exists_augReachQ_stable {P Q : Type*} [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) :
    ∃ n ≤ Fintype.card Q,
      augReachQ D_M D S m g (n + 1) = augReachQ D_M D S m g n := by
  by_contra hnone
  push Not at hnone
  have hgrow : ∀ k ≤ Fintype.card Q + 1, k ≤ (augReachQ D_M D S m g k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_le : k ≤ Fintype.card Q := Nat.succ_le_succ_iff.mp hk
      have ih' := ih (Nat.le_succ_of_le hk_le)
      have hsub : augReachQ D_M D S m g k ⊆ augReachQ D_M D S m g (k + 1) :=
        augReachQ_mono D_M D S m g (Nat.le_succ k)
      have hne : augReachQ D_M D S m g k ≠ augReachQ D_M D S m g (k + 1) :=
        (hnone k hk_le).symm
      have hlt : (augReachQ D_M D S m g k).card < (augReachQ D_M D S m g (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega
  have htoo : Fintype.card Q + 1 ≤ (augReachQ D_M D S m g (Fintype.card Q + 1)).card :=
    hgrow (Fintype.card Q + 1) le_rfl
  have hle : (augReachQ D_M D S m g (Fintype.card Q + 1)).card ≤ Fintype.card Q :=
    Finset.card_le_univ _
  omega

/-- Once `augReachQ` stabilizes under `#D_M < #D`, some reachable `pk ∈ augReachP` lies outside `S`.
-/
theorem exists_augReachP_notMem {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P)
    (hm_inj : Function.Injective m) (hm_mem : ∀ p : S, m p ∈ D_M)
    (hg_inj : Function.Injective g) (hcard : #D_M < #D)
    (n : ℕ) (hstab : augReachQ D_M D S m g (n + 1) = augReachQ D_M D S m g n) :
    ∃ pk ∈ augReachP D_M D S m g n, pk ∉ S := by
  let A := augReachQ D_M D S m g n
  let B := augReachP D_M D S m g n
  by_cases hsub : B ⊆ S
  · exfalso
    have hA_D : #(A ∩ D) = #B := by
      have hinj : Function.Injective
          (fun q : {x : Q // x ∈ A ∩ D} ↦ g ⟨q.1, (Finset.mem_inter.mp q.2).2⟩) := by
        intro q₁ q₂ hq
        exact Subtype.ext (congrArg (Subtype.val : D → Q) (hg_inj hq))
      calc
        #(A ∩ D) = #(A ∩ D).attach := (Finset.card_attach).symm
        _ = ((A ∩ D).attach.image
            (fun q : {x : Q // x ∈ A ∩ D} ↦ g ⟨q.1, (Finset.mem_inter.mp q.2).2⟩)).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ = #B := rfl
    have hB_AM : #(B ∩ S) ≤ #(A ∩ D_M) := by
      have hinj : Function.Injective
          (fun p : {x : P // x ∈ B ∩ S} ↦ m ⟨p.1, (Finset.mem_inter.mp p.2).2⟩) := by
        intro p₁ p₂ hp
        exact Subtype.ext (congrArg (Subtype.val : S → P) (hm_inj hp))
      have him : (B ∩ S).attach.image
          (fun p : {x : P // x ∈ B ∩ S} ↦ m ⟨p.1, (Finset.mem_inter.mp p.2).2⟩) ⊆ A ∩ D_M := by
        intro q hq
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_inter.mpr ⟨?_, hm_mem _⟩
        change m ⟨p.1, (Finset.mem_inter.mp p.2).2⟩ ∈ augReachQ D_M D S m g n
        rw [← hstab]
        exact (augReachQ_succ D_M D S m g n _).mpr
          (Or.inr ⟨p.1, (Finset.mem_inter.mp p.2).2, (Finset.mem_inter.mp p.2).1, rfl⟩)
      calc
        #(B ∩ S) = #(B ∩ S).attach := (Finset.card_attach).symm
        _ = ((B ∩ S).attach.image
            (fun p : {x : P // x ∈ B ∩ S} ↦ m ⟨p.1, (Finset.mem_inter.mp p.2).2⟩)).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ #(A ∩ D_M) := Finset.card_le_card him
    have hBS : B ∩ S = B := Finset.inter_eq_left.mpr hsub
    have hAD_le : #(A ∩ D) ≤ #(A ∩ D_M) := by
      rw [hA_D, ← hBS]
      exact hB_AM
    have hzero : D \ D_M ⊆ A := augReachQ_mono D_M D S m g (Nat.zero_le n)
    have hsplitAD : #(A ∩ D) = #(D \ D_M) + #(A ∩ D ∩ D_M) := by
      have h1 := (Finset.card_sdiff_add_card_inter (A ∩ D) D_M).symm
      have hsdiff : (A ∩ D) \ D_M = D \ D_M := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        refine ⟨fun ⟨⟨_, hqD⟩, hqM⟩ ↦ ⟨hqD, hqM⟩, fun ⟨hqD, hqM⟩ ↦ ?_⟩
        exact ⟨⟨hzero (Finset.mem_sdiff.mpr ⟨hqD, hqM⟩), hqD⟩, hqM⟩
      rw [hsdiff] at h1
      exact h1
    have hsplitAM : #(A ∩ D_M) = #((A ∩ D_M) \ D) + #(A ∩ D ∩ D_M) := by
      have h1 := (Finset.card_sdiff_add_card_inter (A ∩ D_M) D).symm
      have hinter : (A ∩ D_M) ∩ D = A ∩ D ∩ D_M := by
        ext q
        simp [and_comm]
      rw [hinter] at h1
      exact h1
    have hsdiff_sub : (A ∩ D_M) \ D ⊆ D_M \ D := by
      intro q hq
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hq ⊢
      exact ⟨hq.1.2, hq.2⟩
    have hle_diff : #(D \ D_M) ≤ #(D_M \ D) := by
      have hle1 := Finset.card_le_card hsdiff_sub
      omega
    have hD_split := (Finset.card_sdiff_add_card_inter D D_M).symm
    have hDM_split := (Finset.card_sdiff_add_card_inter D_M D).symm
    have hcard_inter : #(D ∩ D_M) = #(D_M ∩ D) := by rw [Finset.inter_comm]
    omega
  · rw [Finset.not_subset] at hsub
    obtain ⟨pk, hpkB, hpkS⟩ := hsub
    exact ⟨pk, hpkB, hpkS⟩

/-- Extract a minimal alternating chain terminating at a first-visit vertex `pk ∈ augReachP`. -/
theorem exists_chain_of_augReachP {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (D_M D : Finset Q) (S : Finset P) (m : S → Q) (g : D → P) :
    ∀ (k : ℕ) (pk : P),
      pk ∈ augReachP D_M D S m g k →
      (∀ j < k, pk ∉ augReachP D_M D S m g j) →
      ∃ (q : Fin (k + 1) → Q) (p : Fin (k + 1) → P),
        q 0 ∈ D \ D_M ∧
        (∀ i : Fin (k + 1), ∃ hq : q i ∈ D, g ⟨q i, hq⟩ = p i) ∧
        (∀ i : Fin k, ∃ hp : p i.castSucc ∈ S, q i.succ = m ⟨p i.castSucc, hp⟩) ∧
        p ⟨k, Nat.lt_succ_self k⟩ = pk ∧
        (∀ i : Fin (k + 1),
          q i ∈ augReachQ D_M D S m g i.1 ∧ ∀ j < i.1, q i ∉ augReachQ D_M D S m g j) ∧
        (∀ i : Fin (k + 1),
          p i ∈ augReachP D_M D S m g i.1 ∧ ∀ j < i.1, p i ∉ augReachP D_M D S m g j) := by
  intro k
  induction k with
  | zero =>
    intro pk hpk _
    obtain ⟨q₀, hq₀D, hq₀A, hgq₀⟩ := (mem_augReachP_iff D_M D S m g 0 pk).mp hpk
    refine ⟨fun _ ↦ q₀, fun _ ↦ pk, hq₀A, fun _ ↦ ⟨hq₀D, hgq₀⟩, fun i ↦ Fin.elim0 i, rfl, ?_, ?_⟩
    · intro i
      exact ⟨by simpa using hq₀A, fun j hj ↦ by simp at hj⟩
    · intro i
      exact ⟨by simpa using hpk, fun j hj ↦ by simp at hj⟩
  | succ k ih =>
    intro pk hpk hmin
    obtain ⟨qk, hqkD, hqkA, hgqk⟩ := (mem_augReachP_iff D_M D S m g (k + 1) pk).mp hpk
    have hqk_not_lt : ∀ j < k + 1, qk ∉ augReachQ D_M D S m g j := by
      intro j hj hqj
      exact hmin j hj ((mem_augReachP_iff D_M D S m g j pk).mpr ⟨qk, hqkD, hqj, hgqk⟩)
    have hqk_not_k : qk ∉ augReachQ D_M D S m g k := hqk_not_lt k (Nat.lt_succ_self k)
    rcases (augReachQ_succ D_M D S m g k qk).mp hqkA with hqk_prev | ⟨pk', hpk'S, hpk'B, hmpk'⟩
    · exact absurd hqk_prev hqk_not_k
    · have hpk'_not_lt : ∀ j < k, pk' ∉ augReachP D_M D S m g j := by
        intro j hj hpk'j
        have hqk_j1 : qk ∈ augReachQ D_M D S m g (j + 1) :=
          (augReachQ_succ D_M D S m g j qk).mpr (Or.inr ⟨pk', hpk'S, hpk'j, hmpk'⟩)
        exact hqk_not_k (augReachQ_mono D_M D S m g hj hqk_j1)
      obtain ⟨q, p, hq0, hqg, hpm, hplast, hqreach, hpreach⟩ := ih pk' hpk'B hpk'_not_lt
      let q' : Fin (k + 2) → Q := fun i ↦ if h : i.val < k + 1 then q ⟨i.val, h⟩ else qk
      let p' : Fin (k + 2) → P := fun i ↦ if h : i.val < k + 1 then p ⟨i.val, h⟩ else pk
      have hq'_lt : ∀ (i : Fin (k + 2)) (hi : i.val < k + 1), q' i = q ⟨i.val, hi⟩ := by
        intro i hi
        simp [q', hi]
      have hp'_lt : ∀ (i : Fin (k + 2)) (hi : i.val < k + 1), p' i = p ⟨i.val, hi⟩ := by
        intro i hi
        simp [p', hi]
      have hq'_last : q' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = qk := by simp [q']
      have hp'_last : p' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = pk := by simp [p']
      refine ⟨q', p', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hq'_lt 0 (Nat.zero_lt_succ k)]
        exact hq0
      · intro i
        by_cases hi : i.val < k + 1
        · rw [hq'_lt i hi, hp'_lt i hi]
          exact hqg ⟨i.val, hi⟩
        · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hq'_last, hp'_last]
          exact ⟨hqkD, hgqk⟩
      · intro i
        by_cases hi : i.val < k
        · have hi1 : i.castSucc.val < k + 1 := Nat.lt_succ_of_lt hi
          have hi2 : i.succ.val < k + 1 := Nat.succ_lt_succ hi
          rw [hp'_lt i.castSucc hi1, hq'_lt i.succ hi2]
          exact hpm ⟨i.val, hi⟩
        · have hi_eq : i.val = k := by omega
          have hi1 : i.castSucc.val < k + 1 := by simp [hi_eq]
          have hp_eq : p' i.castSucc = pk' := by
            rw [hp'_lt i.castSucc hi1]
            have hidx : (⟨i.castSucc.val, hi1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (by simp [hi_eq])
            rw [hidx, hplast]
          have hq_eq : q' i.succ = qk := by
            have hidx : i.succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp [hi_eq])
            rw [hidx, hq'_last]
          refine ⟨hp_eq ▸ hpk'S, ?_⟩
          rw [hq_eq]
          have hsub_eq : (⟨p' i.castSucc, hp_eq ▸ hpk'S⟩ : S) = ⟨pk', hpk'S⟩ :=
            Subtype.ext hp_eq
          rw [hsub_eq, hmpk']
      · exact hp'_last
      · intro i
        by_cases hi : i.val < k + 1
        · rw [hq'_lt i hi]
          exact hqreach ⟨i.val, hi⟩
        · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hq'_last]
          exact ⟨hqkA, hqk_not_lt⟩
      · intro i
        by_cases hi : i.val < k + 1
        · rw [hp'_lt i hi]
          exact hpreach ⟨i.val, hi⟩
        · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hp'_last]
          exact ⟨hpk, hmin⟩

end AugmentingLayers

end Papers.arxiv_2608_06073
