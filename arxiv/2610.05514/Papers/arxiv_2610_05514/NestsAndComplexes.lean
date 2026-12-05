module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05514.BruckCorrespondence

import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Relation

/-!
# Nests of Reguli, Connectedness, Hemi- and Bruck Replaceability, and Replaceable Complexes

Formalization of Sections 4 and 5 (nests of reguli in a regular spread of $\mathrm{PG}(3, q)$ and
double-cover circle nests in $M(q)$, Bruen's lower bound $t \ge (q + 3)/2$, connected nests and
non-existence of proper sub-nests, hemi-replaceability vs. Bruck replaceability, the DTS type
$(d, t, s)$ and nest fingerprint invariant, and replaceable complexes) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.IsNest`, `Papers.arxiv_2610_05514.IsTNest`,
  `Papers.arxiv_2610_05514.IsRegulusNest`: double-cover $t$-nests of circles in $M(q)$ and of
  reguli in $\mathcal{S} \subseteq \mathrm{PG}(3, q)$, with Bruen's size bound
  `IsTNest.two_mul_ge` ($q + 3 \le 2 t$).
* `Papers.arxiv_2610_05514.IsConnectedNest`, `isConnectedNest_iff_no_proper_subnest`:
  equivalence between connectedness of a nonempty nest and having no nonempty proper sub-nest
  (Section 4).
* `Papers.arxiv_2610_05514.IsHemiReplaceableNest`, `IsBruckReplaceableNest`,
  `IsBruckReplaceableNest.isHemiReplaceableNest`: hemi-replaceability and Bruck replaceability via
  $\Psi^2$-orbits in opposite reguli, proving every Bruck-replaceable nest is hemi-replaceable for
  odd $q$ (Section 4).
* `Papers.arxiv_2610_05514.dtsType`, `circleStatistic`, `nestFingerprint`,
  `nestFingerprint_image_aut`: the DTS type $(d, t, s)$ and automorphism-invariant nest
  fingerprint (Section 4).
* `Papers.arxiv_2610_05514.ReplaceableComponent`, `IsReplaceableComplex`,
  `IsReplaceableComplex.isSpread_replace`: replaceable complexes of pairwise point-disjoint
  reguli and hemi-replaceable nests and their spread-replacement theorem (Section 5).
-/

@[expose] public section

open scoped OnePoint

namespace Papers.arxiv_2610_05514

section NestDefinitions

variable {K : Type*} [Field K]

/-- Two distinct circles in $M(q)$ intersect in at most $2$ points (Möbius plane axiom). -/
lemma miquelianCircle_inter_ncard_le_two [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (C D : CircleGeometry.MiquelianCircle σ) (hne : C ≠ D) :
    (C.1 ∩ D.1).ncard ≤ 2 := by
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  by_contra! hgt
  obtain ⟨p₁, hp₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (C.1 ∩ D.1).ncard ≠ 0)
  have h1 : ((C.1 ∩ D.1) \ {p₁}).ncard = (C.1 ∩ D.1).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hp₁
  obtain ⟨p₂, hp₂, hp21⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : ((C.1 ∩ D.1) \ {p₁}).ncard ≠ 0)
  have h2 : (((C.1 ∩ D.1) \ {p₁}) \ {p₂}).ncard = ((C.1 ∩ D.1) \ {p₁}).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem ⟨hp₂, hp21⟩
  obtain ⟨p₃, ⟨hp₃, hp31⟩, hp32⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : (((C.1 ∩ D.1) \ {p₁}) \ {p₂}).ncard ≠ 0)
  exact hne ((CircleGeometry.isMobiusPlane_miquelianPlane hσ).1.eq_of_three_mem_circleSet
    (Ne.symm hp21) (Ne.symm hp31) (Ne.symm hp32) hp₁.1 hp₂.1 hp₃.1 hp₁.2 hp₂.2 hp₃.2)

/-- Point set covered by a collection $N$ of circles in `CircleGeometry.MiquelianCircle σ`. -/
def nestPoints (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ)) : Set (OnePoint K) :=
  ⋃ C ∈ N, C.1

lemma nestPoints_def (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ)) :
    nestPoints σ N = ⋃ C ∈ N, C.1 := rfl

@[simp, grind =] lemma mem_nestPoints_iff (σ : K ≃+* K)
    (N : Set (CircleGeometry.MiquelianCircle σ)) (z : OnePoint K) :
    z ∈ nestPoints σ N ↔ ∃ C ∈ N, z ∈ C.1 := by
  simp only [nestPoints, Set.mem_iUnion, exists_prop]

/-- A *nest* in $M(q)$ is a set $N$ of circles such that every point of $M(q)$ lies in either
$0$ or $2$ circles of $N$ (a double cover, Sections 2 and 4). -/
def IsNest (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ)) : Prop :=
  ∀ z : OnePoint K,
    { C ∈ N | z ∈ C.1 }.ncard = 0 ∨ { C ∈ N | z ∈ C.1 }.ncard = 2

/-- A *$t$-nest* in $M(q)$ is a nest $N$ consisting of $t$ circles. -/
def IsTNest (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ)) (t : ℕ) : Prop :=
  IsNest σ N ∧ N.ncard = t

/-- A *$t$-nest of reguli* in the regular spread $\mathcal{S} = \mathrm{desarguesianSpread}\,\sigma$
of $\mathrm{PG}(3, q)$: a set $\mathcal{R}$ of $t$ reguli contained in $\mathcal{S}$ such that
every line of $\mathcal{S}$ lies in either $0$ or $2$ reguli of $\mathcal{R}$ (Section 2). -/
def IsRegulusNest (σ : K ≃+* K)
    (Rset : Set (Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)))) (t : ℕ) : Prop :=
  (∀ R ∈ Rset, R ⊆ desarguesianSpread σ ∧ Projectivization.IsRegulus 2 R) ∧
  Rset.ncard = t ∧
  ∀ U ∈ desarguesianSpread σ, { R ∈ Rset | U ∈ R }.ncard = 0 ∨ { R ∈ Rset | U ∈ R }.ncard = 2

/-- Under Bruck's isomorphism $\upsilon : \mathbf{J}(k) \mapsto k$, a set $N$ of circles in
$M(q)$ forms a $t$-nest if and only if $\{\mathbf{J}'' C : C \in N\}$ forms a $t$-nest of reguli
in $\mathcal{S}$ (Section 2). -/
theorem isRegulusNest_image_jLine_iff [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (N : Set (CircleGeometry.MiquelianCircle σ)) (t : ℕ) :
    IsRegulusNest σ ((fun C : CircleGeometry.MiquelianCircle σ ↦ jLine σ '' C.1) '' N) t ↔
      IsTNest σ N t := by
  let emb : CircleGeometry.MiquelianCircle σ →
      Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :=
    fun C ↦ jLine σ '' C.1
  have hemb_inj : Function.Injective emb := by
    intro C₁ C₂ h
    apply Subtype.ext
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hj : jLine σ z ∈ emb C₂ := h ▸ ⟨z, hz, rfl⟩
      rcases hj with ⟨w, hw, hzw⟩
      rwa [← jLine_injective σ hzw]
    · have hj : jLine σ z ∈ emb C₁ := h.symm ▸ ⟨z, hz, rfl⟩
      rcases hj with ⟨w, hw, hzw⟩
      rwa [← jLine_injective σ hzw]
  have hcover_eq : ∀ z : OnePoint K,
      { R ∈ emb '' N | jLine σ z ∈ R } = emb '' { C ∈ N | z ∈ C.1 } := by
    intro z
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_image, emb]
    constructor
    · rintro ⟨⟨C, hCN, rfl⟩, ⟨w, hwC, hzw⟩⟩
      cases jLine_injective σ hzw
      exact ⟨C, ⟨hCN, hwC⟩, rfl⟩
    · rintro ⟨C, ⟨hCN, hzC⟩, rfl⟩
      exact ⟨⟨C, hCN, rfl⟩, ⟨z, hzC, rfl⟩⟩
  constructor
  · rintro ⟨-, hcard, hcov⟩
    refine ⟨fun z ↦ ?_, ?_⟩
    · have h := hcov (jLine σ z) ⟨z, rfl⟩
      rw [hcover_eq z, Set.ncard_image_of_injective _ hemb_inj] at h
      exact h
    · rwa [Set.ncard_image_of_injective _ hemb_inj] at hcard
  · rintro ⟨hcov, hcard⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨C, -, rfl⟩
      exact ⟨Set.image_subset_range _ _, (jLine_image_isRegulus_iff hσ C.1).mpr C.2⟩
    · rwa [Set.ncard_image_of_injective _ hemb_inj]
    · rintro _ ⟨z, rfl⟩
      rw [hcover_eq z, Set.ncard_image_of_injective _ hemb_inj]
      exact hcov z

/-- Double-counting on a $t$-nest $N$ in $M(q)$: twice the number of covered points equals
$t (q + 1)$ (Section 4). -/
theorem IsTNest.two_mul_ncard_nestPoints [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {N : Set (CircleGeometry.MiquelianCircle σ)} {t : ℕ} (hN : IsTNest σ N t) :
    2 * (nestPoints σ N).ncard = t * (Nat.card (CircleGeometry.miquelianSubfield σ) + 1) := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  have _ : Fintype (OnePoint K) := Fintype.ofFinite _
  let Nfin : Finset (CircleGeometry.MiquelianCircle σ) := N.toFinset
  let Pfin : Finset (OnePoint K) := (nestPoints σ N).toFinset
  have hNcard : Nfin.card = t := by
    rw [← Set.ncard_coe_finset]
    simpa [Nfin] using hN.2
  have hPcard : Pfin.card = (nestPoints σ N).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Pfin]
  have hsum_left : ∑ z ∈ Pfin, (Nfin.filter fun C ↦ z ∈ C.1).card = 2 * Pfin.card := by
    have h2 : ∀ z ∈ Pfin, (Nfin.filter fun C ↦ z ∈ C.1).card = 2 := by
      intro z hz
      rw [Set.mem_toFinset, mem_nestPoints_iff] at hz
      obtain ⟨C₀, hC₀N, hzC₀⟩ := hz
      have hset : ((Nfin.filter fun C ↦ z ∈ C.1 : Finset _) : Set _) = { C ∈ N | z ∈ C.1 } := by
        ext C; simp [Nfin]
      have hcard_eq : (Nfin.filter fun C ↦ z ∈ C.1).card = { C ∈ N | z ∈ C.1 }.ncard := by
        rw [← Set.ncard_coe_finset, hset]
      rw [hcard_eq]
      rcases hN.1 z with h0 | h2
      · exfalso
        have hne_s : ({ C ∈ N | z ∈ C.1 } : Set _).Nonempty := ⟨C₀, hC₀N, hzC₀⟩
        have hne_pos := hne_s.ncard_pos
        omega
      · exact h2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_right : ∑ C ∈ Nfin, (Pfin.filter fun z ↦ z ∈ C.1).card =
      Nfin.card * (Nat.card (CircleGeometry.miquelianSubfield σ) + 1) := by
    have hcirc : ∀ C ∈ Nfin, (Pfin.filter fun z ↦ z ∈ C.1).card =
        Nat.card (CircleGeometry.miquelianSubfield σ) + 1 := by
      intro C hC
      rw [Set.mem_toFinset] at hC
      have hset : ((Pfin.filter fun z ↦ z ∈ C.1 : Finset _) : Set _) = C.1 := by
        ext z
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Pfin, Set.mem_toFinset, mem_nestPoints_iff]
        exact ⟨fun h ↦ h.2, fun hz ↦ ⟨⟨C, hC, hz⟩, hz⟩⟩
      have hcard_eq : (Pfin.filter fun z ↦ z ∈ C.1).card = C.1.ncard := by
        rw [← Set.ncard_coe_finset, hset]
      rw [hcard_eq, ← Nat.card_coe_set_eq]
      exact (CircleGeometry.hasOrder_miquelianPlane hσ).1 C
    rw [Finset.sum_congr rfl hcirc, Finset.sum_const, smul_eq_mul]
  have hswap : ∑ z ∈ Pfin, (Nfin.filter fun C ↦ z ∈ C.1).card =
      ∑ C ∈ Nfin, (Pfin.filter fun z ↦ z ∈ C.1).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← hPcard, ← hNcard, ← hsum_left, hswap, hsum_right]

/-- **Bruen's lower bound on nest size (Section 4)**: every nonempty $t$-nest in $M(q)$ satisfies
$t \ge \frac{q + 3}{2}$, i.e., $q + 3 \le 2 t$. -/
theorem IsTNest.two_mul_ge [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {N : Set (CircleGeometry.MiquelianCircle σ)} {t : ℕ}
    (hN : IsTNest σ N t) (hne : N.Nonempty) :
    Nat.card (CircleGeometry.miquelianSubfield σ) + 3 ≤ 2 * t := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  have _ : Fintype (OnePoint K) := Fintype.ofFinite _
  obtain ⟨C₀, hC₀N⟩ := hne
  let q := Nat.card (CircleGeometry.miquelianSubfield σ)
  have hC₀_card : C₀.1.ncard = q + 1 := by
    rw [← Nat.card_coe_set_eq]
    exact (CircleGeometry.hasOrder_miquelianPlane hσ).1 C₀
  have hsub : C₀.1 ⊆ ⋃ D ∈ (N \ {C₀}), (C₀.1 ∩ D.1) := by
    intro z hzC₀
    have hcov2 : { C ∈ N | z ∈ C.1 }.ncard = 2 := by
      rcases hN.1 z with h0 | h2
      · exfalso
        have hne_s : ({ C ∈ N | z ∈ C.1 } : Set _).Nonempty := ⟨C₀, hC₀N, hzC₀⟩
        have hne_pos := hne_s.ncard_pos
        omega
      · exact h2
    have hex_other : ∃ D ∈ N, D ≠ C₀ ∧ z ∈ D.1 := by
      by_contra! hall
      have hsub1 : { C ∈ N | z ∈ C.1 } ⊆ {C₀} := by
        rintro D ⟨hDN, hzD⟩
        by_contra hneD
        exact hall D hDN hneD hzD
      have hle1 : { C ∈ N | z ∈ C.1 }.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub1).trans (by simp)
      omega
    obtain ⟨D, hDN, hneD, hzD⟩ := hex_other
    exact Set.mem_iUnion₂.mpr ⟨D, ⟨hDN, hneD⟩, hzC₀, hzD⟩
  have hunion_le : (⋃ D ∈ (N \ {C₀}), (C₀.1 ∩ D.1)).ncard ≤ (N \ {C₀}).ncard * 2 := by
    let F_rem : Finset (CircleGeometry.MiquelianCircle σ) := (N \ {C₀}).toFinset
    have hF_card : F_rem.card = (N \ {C₀}).ncard := by
      rw [← Set.ncard_coe_finset]; simp [F_rem]
    have hfin_eq : (⋃ D ∈ (N \ {C₀}), (C₀.1 ∩ D.1)) =
        (F_rem.biUnion fun D ↦ (C₀.1 ∩ D.1).toFinset : Set (OnePoint K)) := by
      ext z; simp [F_rem]
    rw [hfin_eq, Set.ncard_coe_finset, ← hF_card]
    calc (F_rem.biUnion fun D ↦ (C₀.1 ∩ D.1).toFinset).card
      _ ≤ ∑ D ∈ F_rem, ((C₀.1 ∩ D.1).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ F_rem, 2 := by
          refine Finset.sum_le_sum fun D hD ↦ ?_
          rw [Set.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hD
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
          exact miquelianCircle_inter_ncard_le_two hσ C₀ D (Ne.symm hD.2)
      _ = F_rem.card * 2 := by simp
  have hrem_card : (N \ {C₀}).ncard = t - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hC₀N), Set.ncard_singleton, hN.2]
  have ht_pos : 1 ≤ t := by
    have hne_N : N.Nonempty := ⟨C₀, hC₀N⟩
    have hne_pos := hne_N.ncard_pos
    rw [hN.2] at hne_pos
    omega
  have hle : q + 1 ≤ (t - 1) * 2 := by
    calc q + 1 = C₀.1.ncard := hC₀_card.symm
      _ ≤ (⋃ D ∈ (N \ {C₀}), (C₀.1 ∩ D.1)).ncard := Set.ncard_le_ncard hsub
      _ ≤ (N \ {C₀}).ncard * 2 := hunion_le
      _ = (t - 1) * 2 := by rw [hrem_card]
  omega

end NestDefinitions

/-! ### Connected Nests (Section 4) -/

section ConnectedNests

variable {K : Type*} [Field K]

/-- Adjacency relation on circles inside $N$: $A$ and $B$ belong to $N$ and share at least one
point ($A \cap B \neq \emptyset$). -/
def NestAdj (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ))
    (A B : CircleGeometry.MiquelianCircle σ) : Prop :=
  A ∈ N ∧ B ∈ N ∧ (A.1 ∩ B.1).Nonempty

/-- A nest $N$ is *connected* if $N$ is nonempty and any two circles $C, D \in N$ can be joined by a
chain $C = C_1, C_2, \ldots, C_n = D$ in $N$ with $C_i \cap C_{i+1} \neq \emptyset$
(Section 4). -/
def IsConnectedNest (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ)) : Prop :=
  IsNest σ N ∧ N.Nonempty ∧ ∀ C ∈ N, ∀ D ∈ N, Relation.ReflTransGen (NestAdj σ N) C D

/-- **Section 4 characterization of connected nests**: a nonempty nest $N$ is connected if and
only if no nonempty proper subset $N' \subset N$ is itself a nest. -/
theorem isConnectedNest_iff_no_proper_subnest [Finite K] (σ : K ≃+* K)
    {N : Set (CircleGeometry.MiquelianCircle σ)} (hN : IsNest σ N) (hne : N.Nonempty) :
    IsConnectedNest σ N ↔
      ¬ ∃ N' : Set (CircleGeometry.MiquelianCircle σ), N'.Nonempty ∧ N' ⊂ N ∧ IsNest σ N' := by
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  constructor
  · rintro ⟨-, -, hconn⟩ ⟨N', ⟨C₀, hC₀N'⟩, hsub_ssub, hN'⟩
    have hsub : N' ⊆ N := hsub_ssub.1
    obtain ⟨D, hDN, hDnN'⟩ := Set.exists_of_ssubset hsub_ssub
    have hstep : ∀ {A B : CircleGeometry.MiquelianCircle σ},
        NestAdj σ N A B → A ∈ N' → B ∈ N' := by
      rintro A B ⟨hAN, hBN, z, hzA, hzB⟩ hAN'
      have hcov_sub : { X ∈ N' | z ∈ X.1 } ⊆ { X ∈ N | z ∈ X.1 } :=
        fun X ⟨hXN', hzX⟩ ↦ ⟨hsub hXN', hzX⟩
      have hcov2_N' : { X ∈ N' | z ∈ X.1 }.ncard = 2 := by
        rcases hN' z with h0 | h2
        · exfalso
          have hne_z : ({ X ∈ N' | z ∈ X.1 } : Set _).Nonempty := ⟨A, hAN', hzA⟩
          have hne_pos := hne_z.ncard_pos
          omega
        · exact h2
      have hcov2_N : { X ∈ N | z ∈ X.1 }.ncard = 2 := by
        rcases hN z with h0 | h2
        · exfalso
          have hne_z : ({ X ∈ N | z ∈ X.1 } : Set _).Nonempty := ⟨A, hAN, hzA⟩
          have hne_pos := hne_z.ncard_pos
          omega
        · exact h2
      have heq_cov : { X ∈ N' | z ∈ X.1 } = { X ∈ N | z ∈ X.1 } :=
        Set.eq_of_subset_of_ncard_le hcov_sub (by omega)
      have hB_mem : B ∈ { X ∈ N | z ∈ X.1 } := ⟨hBN, hzB⟩
      rw [← heq_cov] at hB_mem
      exact hB_mem.1
    have hchain : ∀ {A B : CircleGeometry.MiquelianCircle σ},
        Relation.ReflTransGen (NestAdj σ N) A B → A ∈ N' → B ∈ N' := by
      intro A B hrt
      induction hrt with
      | refl => exact id
      | tail _ hadj ih => intro hA; exact hstep hadj (ih hA)
    exact hDnN' (hchain (hconn C₀ (hsub hC₀N') D hDN) hC₀N')
  · intro hno_sub
    refine ⟨hN, hne, ?_⟩
    intro C₀ hC₀N D hDN
    by_contra hnot_reach
    let N' : Set (CircleGeometry.MiquelianCircle σ) :=
      { X ∈ N | Relation.ReflTransGen (NestAdj σ N) C₀ X }
    apply hno_sub
    refine ⟨N', ⟨C₀, hC₀N, Relation.ReflTransGen.refl⟩, ⟨fun _ h ↦ h.1, ?_⟩, ?_⟩
    · intro hN_sub
      exact hnot_reach (hN_sub hDN).2
    · intro z
      by_cases hex : ∃ A ∈ N', z ∈ A.1
      · obtain ⟨A, ⟨hAN, hreachA⟩, hzA⟩ := hex
        have heq_cov : { X ∈ N' | z ∈ X.1 } = { X ∈ N | z ∈ X.1 } := by
          ext X
          refine ⟨fun ⟨hXN', hzX⟩ ↦ ⟨hXN'.1, hzX⟩, fun ⟨hXN, hzX⟩ ↦ ⟨⟨hXN, ?_⟩, hzX⟩⟩
          exact hreachA.tail ⟨hAN, hXN, z, hzA, hzX⟩
        rw [heq_cov]
        rcases hN z with h0 | h2
        · exfalso
          have hne_z : ({ X ∈ N | z ∈ X.1 } : Set _).Nonempty := ⟨A, hAN, hzA⟩
          have hne_pos := hne_z.ncard_pos
          omega
        · exact Or.inr h2
      · push Not at hex
        have hemp : { X ∈ N' | z ∈ X.1 } = ∅ := by
          ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact hex X
        left; rw [hemp, Set.ncard_empty]

end ConnectedNests

/-! ### Hemi-Replaceable and Bruck-Replaceable Nests (Section 4) -/

section Replaceability

variable {K : Type*} [Field K]

/-- A nest $N$ in $M(q)$ is *hemi-replaceable* if for every circle $C \in N$ there exists a set
$T(C)$ of $\frac{q + 1}{2}$ lines in the opposite regulus to $\mathbf{J}'' C$ such that replacing
$\bigcup_{C \in N} \mathbf{J}'' C$ in the regular spread $\mathcal{S}$ by
$\bigcup_{C \in N} T(C)$ produces a spread of $\mathrm{PG}(3, q)$ (Section 4). -/
def IsHemiReplaceableNest (σ : K ≃+* K)
    (N : Set (CircleGeometry.MiquelianCircle σ)) : Prop :=
  IsNest σ N ∧
    ∃ T : CircleGeometry.MiquelianCircle σ →
        Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)),
      (∀ C ∈ N, T C ⊆ Projectivization.oppositeRegulus (jLine σ '' C.1) ∧
        (T C).ncard = (Nat.card (CircleGeometry.miquelianSubfield σ) + 1) / 2) ∧
      Projectivization.IsSpread 2
        ((desarguesianSpread σ \ (⋃ C ∈ N, jLine σ '' C.1)) ∪ (⋃ C ∈ N, T C))

/-- Orbit of an opposite-regulus line $L$ under $\Psi^2$, the square of the Bruck kernel map
$\Psi(x, y) = (\omega x, \omega y)$ (Section 4). -/
def bruckHalfRegulus (σ : K ≃+* K) (ω : Kˣ)
    (L : Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :
    Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :=
  { M | ∃ j : ℕ, M = L.map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) }

lemma bruckHalfRegulus_def (σ : K ≃+* K) (ω : Kˣ)
    (L : Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :
    bruckHalfRegulus σ ω L =
      { M | ∃ j : ℕ, M = L.map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) } := rfl

/-- A nest $N$ in $M(q)$ is *Bruck replaceable* if there exists a primitive element $\omega$ of
$K = \mathbb{F}_{q^2}$ and a choice of line $L(C)$ in the opposite regulus to $\mathbf{J}'' C$
for each $C \in N$ such that replacing $\bigcup_{C \in N} \mathbf{J}'' C$ in $\mathcal{S}$ by the
$\Psi^2$-orbits $\bigcup_{C \in N} \mathrm{Orb}_{\Psi^2}(L(C))$ yields a spread of
$\mathrm{PG}(3, q)$ (Section 4). -/
def IsBruckReplaceableNest (σ : K ≃+* K)
    (N : Set (CircleGeometry.MiquelianCircle σ)) : Prop :=
  IsNest σ N ∧
    ∃ (ω : Kˣ) (_ : IsPrimitiveRoot ω (Nat.card K - 1))
      (L : CircleGeometry.MiquelianCircle σ →
        Submodule (CircleGeometry.miquelianSubfield σ) (K × K)),
      (∀ C ∈ N, L C ∈ Projectivization.oppositeRegulus (jLine σ '' C.1)) ∧
      Projectivization.IsSpread 2
        ((desarguesianSpread σ \ (⋃ C ∈ N, jLine σ '' C.1)) ∪
          (⋃ C ∈ N, bruckHalfRegulus σ ω (L C)))

/-- **Section 4**: Every Bruck-replaceable nest in $M(q)$ ($q$ odd) is hemi-replaceable. -/
theorem IsBruckReplaceableNest.isHemiReplaceableNest [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {N : Set (CircleGeometry.MiquelianCircle σ)}
    (hN : IsBruckReplaceableNest σ N) :
    IsHemiReplaceableNest σ N := by
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have hq_odd : Odd q := by
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hodd)
  have hq1_even : Even (q + 1) := hq_odd.add_one
  let m := (q + 1) / 2
  have hm2 : 2 * m = q + 1 := Nat.two_mul_div_two_of_even hq1_even
  obtain ⟨hNest, ω, hω, L, hL_opp, hspread⟩ := hN
  have hmap_add : ∀ (W : Submodule F (K × K)) (a b : ℕ),
      W.map ((bruckKernelMap σ ω ^ (a + b)).toLinearMap) =
        (W.map ((bruckKernelMap σ ω ^ b).toLinearMap)).map
          ((bruckKernelMap σ ω ^ a).toLinearMap) := by
    intro W a b
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, pow_add, mul_apply_eq_comp]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(bruckKernelMap σ ω ^ b) u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
  refine ⟨hNest, fun C ↦ bruckHalfRegulus σ ω (L C), fun C hC ↦ ⟨?_, ?_⟩, hspread⟩
  · rintro _ ⟨j, rfl⟩
    rw [Projectivization.mem_oppositeRegulus_iff]
    refine ⟨(bruckKernelMap σ ω ^ (2 * j)).finrank_map_eq (L C) ▸ (hL_opp C hC).1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hdisj
    have hLz := (hL_opp C hC).2 (jLine σ z) ⟨z, hz, rfl⟩
    apply hLz
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvL hvz
    have hv_img : (bruckKernelMap σ ω ^ (2 * j)) v ∈
        (L C).map (bruckKernelMap σ ω ^ (2 * j)).toLinearMap := ⟨v, hvL, rfl⟩
    have hz_img : (bruckKernelMap σ ω ^ (2 * j)) v ∈ jLine σ z := by
      have hpow_jLine : ∀ k : ℕ,
          (jLine σ z).map ((bruckKernelMap σ ω ^ k).toLinearMap) = jLine σ z := by
        intro k
        induction k with
        | zero => simp
        | succ n ih =>
          rw [hmap_add _ n 1, pow_one, bruckKernelMap_preserves_jLine, ih]
      rw [← hpow_jLine (2 * j)]
      exact ⟨v, hvz, rfl⟩
    exact (bruckKernelMap σ ω ^ (2 * j)).injective (by
      rw [map_zero]; exact hdisj _ hv_img hz_img)
  · -- The map `j : Fin m ↦ (L C).map (Ψ^(2*j))` is a bijection onto `bruckHalfRegulus σ ω (L C)`.
    let f : Fin m → Submodule F (K × K) :=
      fun j ↦ (L C).map ((bruckKernelMap σ ω ^ (2 * j.1)).toLinearMap)
    have hf_inj : Function.Injective f := by
      intro i j hij
      wlog hle : i.1 ≤ j.1 generalizing i j
      · exact (this hij.symm (not_le.mp hle).le).symm
      have hdiff_map : (L C).map ((bruckKernelMap σ ω ^ (2 * (j.1 - i.1))).toLinearMap) = L C := by
        dsimp only [f] at hij
        have hdecomp : 2 * j.1 = 2 * i.1 + 2 * (j.1 - i.1) := by omega
        rw [hdecomp, hmap_add] at hij
        ext v
        refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have h_in : (bruckKernelMap σ ω ^ (2 * i.1)) v ∈
              (L C).map ((bruckKernelMap σ ω ^ (2 * i.1)).toLinearMap) :=
            hij ▸ (⟨v, hv, rfl⟩ : (bruckKernelMap σ ω ^ (2 * i.1)) v ∈
              ((L C).map ((bruckKernelMap σ ω ^ (2 * (j.1 - i.1))).toLinearMap)).map
                ((bruckKernelMap σ ω ^ (2 * i.1)).toLinearMap))
          rcases h_in with ⟨u, hu, hu_eq⟩
          rwa [← (bruckKernelMap σ ω ^ (2 * i.1)).injective hu_eq]
        · have h_in : (bruckKernelMap σ ω ^ (2 * i.1)) v ∈
              ((L C).map ((bruckKernelMap σ ω ^ (2 * (j.1 - i.1))).toLinearMap)).map
                ((bruckKernelMap σ ω ^ (2 * i.1)).toLinearMap) :=
            hij.symm ▸ (⟨v, hv, rfl⟩ : (bruckKernelMap σ ω ^ (2 * i.1)) v ∈
              (L C).map ((bruckKernelMap σ ω ^ (2 * i.1)).toLinearMap))
          rcases h_in with ⟨u, hu, hu_eq⟩
          rwa [← (bruckKernelMap σ ω ^ (2 * i.1)).injective hu_eq]
      rw [bruckKernelMap_regular_on_oppositeRegulus hσ hω (Set.image_subset_range _ _)
        ((jLine_image_isRegulus_iff hσ C.1).mpr C.2) (hL_opp C hC)] at hdiff_map
      have hdvd : m ∣ (j.1 - i.1) := by
        rw [← hm2] at hdiff_map
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiff_map
      have hlt : j.1 - i.1 < m := Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2
      have hzero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    have hrange : Set.range f = bruckHalfRegulus σ ω (L C) := by
      ext M
      simp only [Set.mem_range, bruckHalfRegulus, f]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, hj.symm⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      have hm_pos : 0 < m := by omega
      refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, ?_⟩
      dsimp only
      rw [hk]
      have hmod : 2 * k = 2 * (k % m) + 2 * (m * (k / m)) := by
        have := Nat.div_add_mod k m; omega
      rw [hmod, hmap_add]
      have hper : (L C).map ((bruckKernelMap σ ω ^ (2 * (m * (k / m)))).toLinearMap) = L C := by
        rw [bruckKernelMap_regular_on_oppositeRegulus hσ hω (Set.image_subset_range _ _)
          ((jLine_image_isRegulus_iff hσ C.1).mpr C.2) (hL_opp C hC)]
        exact ⟨k / m, by rw [← hm2]; ring⟩
      rw [hper]
    dsimp only
    rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

end Replaceability

/-! ### DTS Type $(d, t, s)$ and Nest Fingerprint Invariant (Section 4) -/

section Fingerprint

variable {K : Type*} [Field K]

/-- For a circle $C \in N$, its *DTS type* $(d, t, s)$ counts the circles in $N \setminus \{C\}$
that are disjoint from ($|C \cap D| = 0$), tangent to ($|C \cap D| = 1$), or secant to
($|C \cap D| = 2$) $C$ (Section 4). -/
noncomputable def dtsType (σ : K ≃+* K) (N : Set (CircleGeometry.MiquelianCircle σ))
    (C : CircleGeometry.MiquelianCircle σ) : ℕ × ℕ × ℕ :=
  ({ D ∈ N \ {C} | (C.1 ∩ D.1).ncard = 0 }.ncard,
   { D ∈ N \ {C} | (C.1 ∩ D.1).ncard = 1 }.ncard,
   { D ∈ N \ {C} | (C.1 ∩ D.1).ncard = 2 }.ncard)

/-- Per-circle statistic of a circle $C \in N$: the triple of multisets of DTS types of circles in
$N \setminus \{C\}$ that are disjoint from, tangent to, or secant to $C$ (Section 4). -/
noncomputable def circleStatistic [Finite K] (σ : K ≃+* K)
    (N : Set (CircleGeometry.MiquelianCircle σ)) (C : CircleGeometry.MiquelianCircle σ) :
    Multiset (ℕ × ℕ × ℕ) × Multiset (ℕ × ℕ × ℕ) × Multiset (ℕ × ℕ × ℕ) := by
  classical
  let _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  let _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  let _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  let rem : Finset (CircleGeometry.MiquelianCircle σ) := (N \ {C}).toFinset
  exact
    ((rem.filter fun D ↦ (C.1 ∩ D.1).ncard = 0).val.map (dtsType σ N),
     (rem.filter fun D ↦ (C.1 ∩ D.1).ncard = 1).val.map (dtsType σ N),
     (rem.filter fun D ↦ (C.1 ∩ D.1).ncard = 2).val.map (dtsType σ N))

/-- The *nest fingerprint* of a nest $N$ in $M(q)$: the multiset of `circleStatistic` values over
all circles $C \in N$ (Section 4). -/
noncomputable def nestFingerprint [Finite K] (σ : K ≃+* K)
    (N : Set (CircleGeometry.MiquelianCircle σ)) :
    Multiset (Multiset (ℕ × ℕ × ℕ) × Multiset (ℕ × ℕ × ℕ) × Multiset (ℕ × ℕ × ℕ)) := by
  classical
  let _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  let _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  let _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  exact N.toFinset.val.map (circleStatistic σ N)

/-- Every automorphism $\gamma \in \mathrm{Aut}(M(q))$ preserves the nest fingerprint
(Section 4). -/
theorem nestFingerprint_image_aut [Finite K] (σ : K ≃+* K)
    (γ : (CircleGeometry.miquelianPlane σ).autSubgroup)
    (N : Set (CircleGeometry.MiquelianCircle σ)) :
    nestFingerprint σ (γ.1.circleEquiv '' N) = nestFingerprint σ N := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have hinter_card : ∀ C D : CircleGeometry.MiquelianCircle σ,
      ((γ.1.circleEquiv C).1 ∩ (γ.1.circleEquiv D).1).ncard = (C.1 ∩ D.1).ncard := by
    intro C D
    have h := γ.2.card_circleSet_inter C D
    change Nat.card ↑((γ.1.circleEquiv C).1 ∩ (γ.1.circleEquiv D).1) =
      Nat.card ↑(C.1 ∩ D.1) at h
    simpa [Nat.card_coe_set_eq] using h
  have hdts_eq : ∀ C : CircleGeometry.MiquelianCircle σ,
      dtsType σ (γ.1.circleEquiv '' N) (γ.1.circleEquiv C) = dtsType σ N C := by
    intro C
    have himg_k : ∀ k : ℕ,
        { D' ∈ (γ.1.circleEquiv '' N) \ {γ.1.circleEquiv C} |
          ((γ.1.circleEquiv C).1 ∩ D'.1).ncard = k } =
        γ.1.circleEquiv '' { D ∈ N \ {C} | (C.1 ∩ D.1).ncard = k } := by
      intro k
      ext D'
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨⟨D, hDN, rfl⟩, hne⟩, hk⟩
        refine ⟨D, ⟨⟨hDN, fun h ↦ hne (congrArg _ h)⟩, ?_⟩, rfl⟩
        rwa [hinter_card] at hk
      · rintro ⟨D, ⟨⟨hDN, hne⟩, hk⟩, rfl⟩
        refine ⟨⟨⟨D, hDN, rfl⟩, fun h ↦ hne (γ.1.circleEquiv.injective h)⟩, ?_⟩
        rwa [hinter_card]
    simp only [dtsType, himg_k, Set.ncard_image_of_injective _ γ.1.circleEquiv.injective]
  have hstat_eq : ∀ C : CircleGeometry.MiquelianCircle σ,
      circleStatistic σ (γ.1.circleEquiv '' N) (γ.1.circleEquiv C) = circleStatistic σ N C := by
    intro C
    have hfilt : ∀ {inst1 : Fintype ↑((γ.1.circleEquiv '' N) \ {γ.1.circleEquiv C})}
        {inst2 : Fintype ↑(N \ {C})} (k : ℕ),
        ((@Set.toFinset _ ((γ.1.circleEquiv '' N) \ {γ.1.circleEquiv C}) inst1).filter
          fun D' ↦ ((γ.1.circleEquiv C).1 ∩ D'.1).ncard = k).val.map
            (dtsType σ (γ.1.circleEquiv '' N)) =
        ((@Set.toFinset _ (N \ {C}) inst2).filter
          fun D ↦ (C.1 ∩ D.1).ncard = k).val.map (dtsType σ N) := by
      intro inst1 inst2 k
      have hrem : @Set.toFinset _ ((γ.1.circleEquiv '' N) \ {γ.1.circleEquiv C}) inst1 =
          (@Set.toFinset _ (N \ {C}) inst2).map γ.1.circleEquiv.toEmbedding := by
        ext D'
        simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff,
          Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨D, hDN, rfl⟩, hne⟩
          exact ⟨D, ⟨hDN, fun h ↦ hne (congrArg _ h)⟩, rfl⟩
        · rintro ⟨D, ⟨hDN, hne⟩, rfl⟩
          exact ⟨⟨D, hDN, rfl⟩, fun h ↦ hne (γ.1.circleEquiv.injective h)⟩
      rw [hrem, Finset.filter_map, Finset.map_val, Multiset.map_map]
      have hfc : Finset.filter
            ((fun D' ↦ ((γ.1.circleEquiv C).1 ∩ D'.1).ncard = k) ∘
              ⇑γ.1.circleEquiv.toEmbedding)
            (@Set.toFinset _ (N \ {C}) inst2) =
          Finset.filter (fun D ↦ (C.1 ∩ D.1).ncard = k) (@Set.toFinset _ (N \ {C}) inst2) :=
        Finset.filter_congr fun D _ ↦ by simp only [Function.comp_apply,
          Equiv.coe_toEmbedding, hinter_card]
      rw [hfc]
      exact Multiset.map_congr rfl fun D _ ↦ hdts_eq D
    dsimp only [circleStatistic]
    exact Prod.ext (hfilt 0) (Prod.ext (hfilt 1) (hfilt 2))
  have hNimg : ∀ {inst1 : Fintype ↑(γ.1.circleEquiv '' N)} {inst2 : Fintype ↑N},
      @Set.toFinset _ (γ.1.circleEquiv '' N) inst1 =
        (@Set.toFinset _ N inst2).map γ.1.circleEquiv.toEmbedding := by
    intro inst1 inst2
    ext D'
    simp only [Set.mem_toFinset, Set.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  dsimp only [nestFingerprint]
  rw [hNimg, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun C _ ↦ hstat_eq C

end Fingerprint

/-! ### Replaceable Complexes (Section 5) -/

section ReplaceableComplexes

variable {K : Type*} [Field K]

/-- A replaceable component inside a regular spread $\mathcal{S}$: either a single circle (regulus)
or a hemi-replaceable nest of circles (Section 5). -/
inductive ReplaceableComponent [Finite K] (σ : K ≃+* K) where
  | regulus (C : CircleGeometry.MiquelianCircle σ)
  | nest (N : Set (CircleGeometry.MiquelianCircle σ)) (hN : IsHemiReplaceableNest σ N)

/-- The set of circles in $M(q)$ (corresponding to reguli in $\mathcal{S}$) covered by a
`ReplaceableComponent`. -/
def ReplaceableComponent.circles [Finite K] {σ : K ≃+* K} :
    ReplaceableComponent σ → Set (CircleGeometry.MiquelianCircle σ)
  | .regulus C => {C}
  | .nest N _ => N

lemma ReplaceableComponent.circles_def [Finite K] {σ : K ≃+* K}
    (A : ReplaceableComponent σ) :
    A.circles = match A with | .regulus C => {C} | .nest N _ => N := by
  cases A <;> rfl

/-- The set of points in $M(q)$ (corresponding to lines in $\mathcal{S}$) covered by a
`ReplaceableComponent`. -/
def ReplaceableComponent.points [Finite K] {σ : K ≃+* K}
    (A : ReplaceableComponent σ) : Set (OnePoint K) :=
  nestPoints σ A.circles

lemma ReplaceableComponent.points_def [Finite K] {σ : K ≃+* K}
    (A : ReplaceableComponent σ) :
    A.points = nestPoints σ A.circles := rfl

/-- A *replaceable complex* is a set $\mathcal{K}$ of replaceable components (reguli and/or
hemi-replaceable nests) whose covered line sets in $\mathcal{S}$ (equivalently covered point sets
in $M(q)$) are pairwise disjoint (Section 5). -/
def IsReplaceableComplex [Finite K] (σ : K ≃+* K)
    (Kset : Set (ReplaceableComponent σ)) : Prop :=
  Kset.Pairwise fun A B ↦ Disjoint A.points B.points

/-- Each replaceable component $A$ admits a replacement line set $R'(A)$ that is a partial spread
covering the exact same vector union as the reguli in $A$. -/
theorem ReplaceableComponent.exists_replacement [Finite K]
    {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (A : ReplaceableComponent σ) :
    ∃ T_A : Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)),
      Projectivization.IsPartialSpread 2 T_A ∧
      (⋃ L ∈ T_A, (L : Set (K × K))) =
        ⋃ C ∈ A.circles, ⋃ U ∈ (jLine σ '' C.1), (U : Set (K × K)) := by
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : FiniteDimensional F K := hσ.finiteDimensional
  have hV : Module.finrank F (K × K) = 4 := by
    rw [Module.finrank_prod, hσ.finrank_eq_two]
  cases A with
  | regulus C =>
    have hR : Projectivization.IsRegulus 2 (jLine σ '' C.1) :=
      (jLine_image_isRegulus_iff hσ C.1).mpr C.2
    refine ⟨Projectivization.oppositeRegulus (jLine σ '' C.1),
      (Projectivization.isRegulus_oppositeRegulus hR).1, ?_⟩
    ext v
    simpa [ReplaceableComponent.circles] using
      Set.ext_iff.mp (Projectivization.biUnion_oppositeRegulus_eq hR) v
  | nest N hN =>
    obtain ⟨-, T, hT_opp, hspread⟩ := hN
    let T_N := ⋃ C ∈ N, T C
    let R_N := ⋃ C ∈ N, jLine σ '' C.1
    have hS := isSpread_desarguesianSpread hσ
    have hsub_S : R_N ⊆ desarguesianSpread σ := by
      rintro _ h
      rcases Set.mem_iUnion₂.mp h with ⟨C, -, hw⟩
      rcases hw with ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩
    refine ⟨T_N, ?_, ?_⟩
    · refine ⟨fun L hL ↦ ?_, fun L₁ hL₁ L₂ hL₂ hne ↦ ?_⟩
      · exact hspread.1.1 L (Or.inr hL)
      · exact hspread.1.2 (Or.inr hL₁) (Or.inr hL₂) hne
    · ext v
      by_cases hv0 : v = 0
      · subst hv0
        simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.zero_mem, exists_prop]
        constructor
        · rintro ⟨L, hL, -⟩
          rcases Set.mem_iUnion₂.mp hL with ⟨C, hCN, hLC⟩
          have hR : Projectivization.IsRegulus 2 (jLine σ '' C.1) :=
            (jLine_image_isRegulus_iff hσ C.1).mpr C.2
          obtain ⟨U, hUC, -⟩ := Projectivization.exists_three_mem_of_isRegulus hR
          exact ⟨C, hCN, U, hUC, trivial⟩
        · rintro ⟨C, hCN, -⟩
          rcases Set.eq_empty_or_nonempty (T C) with hemp | ⟨L, hLC⟩
          · exfalso
            have hq2 := hσ.two_le_natCard_miquelianSubfield
            have hcard := (hT_opp C hCN).2
            rw [hemp, Set.ncard_empty] at hcard
            omega
          · exact ⟨L, Set.mem_iUnion₂.mpr ⟨C, hCN, hLC⟩, trivial⟩
      · have hS_cov := hS.2 v hv0
        have hT_cov := hspread.2 v hv0
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe,
          exists_prop] at hS_cov hT_cov ⊢
        constructor
        · rintro ⟨L, hLT, hvL⟩
          obtain ⟨U, hUS, hvU⟩ := hS_cov
          by_cases hUR : U ∈ R_N
          · rcases Set.mem_iUnion₂.mp hUR with ⟨C, hCN, hUC⟩
            exact ⟨C, hCN, U, hUC, hvU⟩
          · exfalso
            have hne_UL : U ≠ L := by
              rintro rfl
              rcases Set.mem_iUnion₂.mp hLT with ⟨C, hCN, hLC⟩
              have hR : Projectivization.IsRegulus 2 (jLine σ '' C.1) :=
                (jLine_image_isRegulus_iff hσ C.1).mpr C.2
              obtain ⟨W, hWC, -⟩ := Projectivization.exists_three_mem_of_isRegulus hR
              have hWS : W ∈ desarguesianSpread σ := by
                rcases hWC with ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
              have hUW : U ≠ W := fun h ↦
                hUR (h ▸ Set.mem_iUnion₂.mpr ⟨C, hCN, hWC⟩)
              exact ((hT_opp C hCN).1 hLC).2 W hWC (hS.1.2 hUS hWS hUW)
            exact hv0 (Submodule.disjoint_def.mp
              (hspread.1.2 (Or.inl ⟨hUS, hUR⟩) (Or.inr hLT) hne_UL) v hvU hvL)
        · rintro ⟨C, hCN, U, hUC, hvU⟩
          have hUR : U ∈ R_N := Set.mem_iUnion₂.mpr ⟨C, hCN, hUC⟩
          rcases hT_cov with ⟨W, ⟨hWS, hWnR⟩ | hWT, hvW⟩
          · exfalso
            have hUW : U = W := by
              by_contra hne
              exact hv0 (Submodule.disjoint_def.mp (hS.1.2 (hsub_S hUR) hWS hne) v hvU hvW)
            subst hUW
            rcases Set.mem_iUnion₂.mp hUR with ⟨C', hC'N, hUC'⟩
            exact hWnR ⟨C', hC'N, hUC'⟩
          · rcases hWT with ⟨C', hC'N, hWC'⟩
            exact ⟨W, Set.mem_iUnion₂.mpr ⟨C', hC'N, hWC'⟩, hvW⟩

/-- **Spread-replacement theorem for replaceable complexes (Section 5)**: replacing every
component of a replaceable complex $\mathcal{K}$ inside the regular spread $\mathcal{S}$ yields a
spread of $\mathrm{PG}(3, q)$. -/
theorem IsReplaceableComplex.isSpread_replace [Finite K]
    {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {Kset : Set (ReplaceableComponent σ)} (hK : IsReplaceableComplex σ Kset) :
    ∃ T : ReplaceableComponent σ →
        Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)),
      (∀ A ∈ Kset, Projectivization.IsPartialSpread 2 (T A) ∧
        (⋃ L ∈ T A, (L : Set (K × K))) =
          ⋃ C ∈ A.circles, ⋃ U ∈ (jLine σ '' C.1), (U : Set (K × K))) ∧
      Projectivization.IsSpread 2
        ((desarguesianSpread σ \
            (⋃ A ∈ Kset, ⋃ C ∈ A.circles, jLine σ '' C.1)) ∪
          (⋃ A ∈ Kset, T A)) := by
  classical
  choose T hT_ps hT_cov using fun A : ReplaceableComponent σ ↦ A.exists_replacement hσ
  refine ⟨T, fun A _ ↦ ⟨hT_ps A, hT_cov A⟩, ?_⟩
  let S := desarguesianSpread σ
  have hS := isSpread_desarguesianSpread hσ
  let Rem := ⋃ A ∈ Kset, ⋃ C ∈ A.circles, jLine σ '' C.1
  let Rep := ⋃ A ∈ Kset, T A
  have hRem_sub : Rem ⊆ S := by
    rintro _ h
    rcases Set.mem_iUnion₂.mp h with ⟨A, -, hw⟩
    rcases Set.mem_iUnion₂.mp hw with ⟨C, -, hw₂⟩
    rcases hw₂ with ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  have hRep_ps : Projectivization.IsPartialSpread 2 Rep := by
    refine ⟨fun L hL ↦ ?_, fun L₁ hL₁ L₂ hL₂ hne ↦ ?_⟩
    · rcases Set.mem_iUnion₂.mp hL with ⟨A, -, hLA⟩
      exact (hT_ps A).1 L hLA
    · rcases Set.mem_iUnion₂.mp hL₁ with ⟨A₁, hA₁K, hL₁A₁⟩
      rcases Set.mem_iUnion₂.mp hL₂ with ⟨A₂, hA₂K, hL₂A₂⟩
      by_cases hA : A₁ = A₂
      · subst hA
        exact (hT_ps A₁).2 hL₁A₁ hL₂A₂ hne
      · rw [Submodule.disjoint_def]
        intro v hv₁ hv₂
        by_contra hv0
        have hv_cov₁ : v ∈ ⋃ C ∈ A₁.circles, ⋃ U ∈ (jLine σ '' C.1), (U : Set (K × K)) :=
          (hT_cov A₁) ▸ Set.mem_iUnion₂.mpr ⟨L₁, hL₁A₁, hv₁⟩
        have hv_cov₂ : v ∈ ⋃ C ∈ A₂.circles, ⋃ U ∈ (jLine σ '' C.1), (U : Set (K × K)) :=
          (hT_cov A₂) ▸ Set.mem_iUnion₂.mpr ⟨L₂, hL₂A₂, hv₂⟩
        rcases Set.mem_iUnion₂.mp hv_cov₁ with ⟨C₁, hC₁A₁, hw₁⟩
        rcases Set.mem_iUnion₂.mp hw₁ with ⟨U₁, ⟨z₁, hz₁, rfl⟩, hvU₁⟩
        rcases Set.mem_iUnion₂.mp hv_cov₂ with ⟨C₂, hC₂A₂, hw₂⟩
        rcases Set.mem_iUnion₂.mp hw₂ with ⟨U₂, ⟨z₂, hz₂, rfl⟩, hvU₂⟩
        have hz_eq : z₁ = z₂ := by
          by_contra hzne
          exact hv0 (Submodule.disjoint_def.mp (disjoint_jLine σ hzne) v hvU₁ hvU₂)
        subst hz_eq
        exact Set.disjoint_left.mp (hK hA₁K hA₂K hA)
          (Set.mem_iUnion₂.mpr ⟨C₁, hC₁A₁, hz₁⟩) (Set.mem_iUnion₂.mpr ⟨C₂, hC₂A₂, hz₂⟩)
  refine ⟨⟨fun U hU ↦ ?_, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩, fun v hv0 ↦ ?_⟩
  · rcases hU with ⟨hUS, -⟩ | hURep
    · exact hS.1.1 U hUS
    · exact hRep_ps.1 U hURep
  · rcases hU₁ with ⟨hU₁S, hU₁nR⟩ | hU₁Rep <;> rcases hU₂ with ⟨hU₂S, hU₂nR⟩ | hU₂Rep
    · exact hS.1.2 hU₁S hU₂S hne
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      by_contra hv0
      rcases Set.mem_iUnion₂.mp hU₂Rep with ⟨A, hAK, hU₂A⟩
      have hv_cov : v ∈ ⋃ C ∈ A.circles, ⋃ W ∈ (jLine σ '' C.1), (W : Set (K × K)) :=
        (hT_cov A) ▸ Set.mem_iUnion₂.mpr ⟨U₂, hU₂A, hv₂⟩
      rcases Set.mem_iUnion₂.mp hv_cov with ⟨C, hCA, hw⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨W, hWC, hvW⟩
      have hWS : W ∈ S := by rcases hWC with ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
      have hUW : U₁ = W := by
        by_contra hUWne
        exact hv0 (Submodule.disjoint_def.mp (hS.1.2 hU₁S hWS hUWne) v hv₁ hvW)
      exact hU₁nR (hUW ▸ Set.mem_iUnion₂.mpr ⟨A, hAK, Set.mem_iUnion₂.mpr ⟨C, hCA, hWC⟩⟩)
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      by_contra hv0
      rcases Set.mem_iUnion₂.mp hU₁Rep with ⟨A, hAK, hU₁A⟩
      have hv_cov : v ∈ ⋃ C ∈ A.circles, ⋃ W ∈ (jLine σ '' C.1), (W : Set (K × K)) :=
        (hT_cov A) ▸ Set.mem_iUnion₂.mpr ⟨U₁, hU₁A, hv₁⟩
      rcases Set.mem_iUnion₂.mp hv_cov with ⟨C, hCA, hw⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨W, hWC, hvW⟩
      have hWS : W ∈ S := by rcases hWC with ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
      have hUW : U₂ = W := by
        by_contra hUWne
        exact hv0 (Submodule.disjoint_def.mp (hS.1.2 hU₂S hWS hUWne) v hv₂ hvW)
      exact hU₂nR (hUW ▸ Set.mem_iUnion₂.mpr ⟨A, hAK, Set.mem_iUnion₂.mpr ⟨C, hCA, hWC⟩⟩)
    · exact hRep_ps.2 hU₁Rep hU₂Rep hne
  · obtain ⟨U, hUS, hvU⟩ := hS.2 v hv0
    by_cases hURem : U ∈ Rem
    · rcases Set.mem_iUnion₂.mp hURem with ⟨A, hAK, hw⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨C, hCA, hw₂⟩
      rcases hw₂ with ⟨z', hz'C, rfl⟩
      have hv_rep : v ∈ ⋃ L ∈ T A, (L : Set (K × K)) :=
        (hT_cov A).symm ▸ Set.mem_iUnion₂.mpr ⟨C, hCA,
          Set.mem_iUnion₂.mpr ⟨jLine σ z', ⟨z', hz'C, rfl⟩, hvU⟩⟩
      rcases Set.mem_iUnion₂.mp hv_rep with ⟨L, hLA, hvL⟩
      exact ⟨L, Or.inr (Set.mem_iUnion₂.mpr ⟨A, hAK, hLA⟩), hvL⟩
    · exact ⟨U, Or.inl ⟨hUS, hURem⟩, hvU⟩

end ReplaceableComplexes

end Papers.arxiv_2610_05514
