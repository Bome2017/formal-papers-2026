module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.Defs
public import Mathlib.Data.ENat.Lattice

/-!
# Universal Zero-Sum Invariant and Minimal Davenport Sets

Formalizes the universal zero-sum invariant $\mathsf{d}_{\Omega}(G) \in \mathbb{N}_\infty$,
minimal representing sets with respect to a target threshold $t > 0$, the bridge
$\mathsf{d}_{\mathcal{A}(G)}(G) = \mathrm{D}(G)$, the isolating-sequence characterization of
minimality of $\mathcal{A}(G)$, and isomorphism invariance. All declarations live strictly inside
`Papers.arxiv_2607_02132`.

## Main declarations

* **Universal zero-sum invariant $\mathsf{d}_{\Omega}(G)$**: `universalZeroSumInvariant`,
  `universalZeroSumInvariant_def`, `one_le_universalZeroSumInvariant`,
  `universalZeroSumInvariant_pos`, `exists_le_mem_of_card_le`,
  `exists_le_mem_of_universalZeroSumInvariant_le`, `universalZeroSumInvariant_le_natCast_iff`,
  `lt_universalZeroSumInvariant_iff`, `lt_universalZeroSumInvariant_iff_of_zero_not_mem`,
  `universalZeroSumInvariant_eq_natCast_iff`, `universalZeroSumInvariant_eq_top_iff`,
  `universalZeroSumInvariant_anti`, `universalZeroSumInvariant_congr`,
  `enat_eq_natCast_of_le_of_pred_lt`.
* **Minimal zero-sum sets and Davenport bridge**: `IsMinimalZeroSumSetFor`,
  `isMinimalZeroSumSetFor_def`, `isMinimalZeroSumSetFor_iff`,
  `isMinimalZeroSumSetFor_iff_forall_diff_singleton`, `IsMinimalDavenportSet`,
  `isMinimalDavenportSet_def`, `isMinimalDavenportSet_iff`,
  `universalZeroSumInvariant_minimalZeroSumSequences`,
  `isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton`,
  `isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating`,
  `card_le_davenportConstant_of_mem_minimalZeroSumSequences`,
  `IsMinimalZeroSum.card_le_davenportConstant`, `image_map_minimalZeroSumSequences`,
  `isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv`.

## Source correspondence

Sections 1--2 of `UniversalZeroSumInvariantII.tex`
(`arXiv:2607.02132v1`):
* Section 1, `\label{definition domenga}` — `universalZeroSumInvariant`,
  `universalZeroSumInvariant_minimalZeroSumSequences`.
* Section 1, `\label{question}` and Section 2, `\label{Definition minimal set}` —
  `IsMinimalZeroSumSetFor`, `IsMinimalDavenportSet`,
  `isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton`,
  `isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating`.
* Section 2, `\label{remark}` — `universalZeroSumInvariant_anti`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

/-! ### 1. Universal zero-sum invariant $\mathsf{d}_{\Omega}(G)$ and minimal sets -/

section UniversalZeroSumInvariant

/-- Helper characterizing equality `x = (n : ℕ∞)` from `x ≤ n` and `n - 1 < x`. -/
theorem enat_eq_natCast_of_le_of_pred_lt {x : ℕ∞} {n : ℕ}
    (hle : x ≤ (n : ℕ∞)) (hlt : ((n - 1 : ℕ) : ℕ∞) < x) : x = (n : ℕ∞) := by
  revert hle hlt
  refine ENat.recTopCoe (fun hle _ ↦ absurd (top_le_iff.mp hle) (ENat.natCast_ne_top n))
    (fun m hle hlt ↦ ?_) x
  have hm1 : m ≤ n := Nat.cast_le.mp hle
  have hm2 : n - 1 < m := Nat.cast_lt.mp hlt
  exact congrArg Nat.cast (by omega : m = n)

/-- The *universal zero-sum invariant* $\mathsf{d}_{\Omega}(G) \in \mathbb{N}_\infty$: the least
positive integer $\ell \ge 1$ such that every multiset over $G$ of cardinality $\ell$ contains a
submultiset belonging to $\Omega$ (equal to $\top$ when no such positive integer exists). -/
noncomputable def universalZeroSumInvariant (G : Type*) (Ω : Set (Multiset G)) : ℕ∞ :=
  sInf {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
    ∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω}

theorem universalZeroSumInvariant_def (G : Type*) (Ω : Set (Multiset G)) :
    universalZeroSumInvariant G Ω =
      sInf {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        ∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω} := by rfl

/-- Lower bound $1 \le \mathsf{d}_{\Omega}(G)$ for every $\Omega \subseteq \mathcal{F}(G)$. -/
theorem one_le_universalZeroSumInvariant (G : Type*) (Ω : Set (Multiset G)) :
    1 ≤ universalZeroSumInvariant G Ω := by
  rw [universalZeroSumInvariant_def]
  exact le_sInf fun _ ⟨_, hn, heq, _⟩ ↦ heq ▸ Nat.one_le_cast.mpr hn

/-- Strict positivity $0 < \mathsf{d}_{\Omega}(G)$ in $\mathbb{N}_\infty$. -/
theorem universalZeroSumInvariant_pos (G : Type*) (Ω : Set (Multiset G)) :
    0 < universalZeroSumInvariant G Ω :=
  zero_lt_one.trans_le (one_le_universalZeroSumInvariant G Ω)

/-- Upward persistence by length: if every multiset of cardinality $n$ contains a submultiset in
$\Omega$, then so does every multiset of cardinality $m \ge n$. -/
theorem exists_le_mem_of_card_le {G : Type*} {Ω : Set (Multiset G)}
    {n m : ℕ} (hn : ∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω) (hnm : n ≤ m)
    {T : Multiset G} (hT : T.card = m) : ∃ U ≤ T, U ∈ Ω := by
  obtain ⟨S, hST, hScard⟩ := exists_le_card_eq (hT ▸ hnm)
  obtain ⟨U, hUS, hUΩ⟩ := hn S hScard
  exact ⟨U, hUS.trans hST, hUΩ⟩

/-- Every multiset of cardinality $m \ge \mathsf{d}_{\Omega}(G)$ contains a submultiset in
$\Omega$. -/
theorem exists_le_mem_of_universalZeroSumInvariant_le {G : Type*}
    {Ω : Set (Multiset G)} {m : ℕ} (hm : universalZeroSumInvariant G Ω ≤ (m : ℕ∞))
    {T : Multiset G} (hT : T.card = m) : ∃ U ≤ T, U ∈ Ω := by
  have hex : ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ ∀ S : Multiset G, S.card = n → ∃ U ≤ S, U ∈ Ω := by
    by_contra! hno
    have hgt : ((m + 1 : ℕ) : ℕ∞) ≤ universalZeroSumInvariant G Ω := by
      rw [universalZeroSumInvariant_def]
      refine le_sInf fun _ ⟨n, hn0, heq, hnΩ⟩ ↦ heq ▸ Nat.cast_le.mpr ?_
      by_contra! hle
      obtain ⟨S, hScard, hS⟩ := hno n hn0 (by omega)
      obtain ⟨U, hUS, hUΩ⟩ := hnΩ S hScard
      exact hS U hUS hUΩ
    have hbad : m + 1 ≤ m := Nat.cast_le.mp (hgt.trans hm)
    omega
  obtain ⟨n, _, hnm, hnΩ⟩ := hex
  exact exists_le_mem_of_card_le hnΩ hnm hT

/-- For $n > 0$, $\mathsf{d}_{\Omega}(G) \le n$ if and only if every multiset over $G$ of
cardinality $n$ contains a submultiset in $\Omega$. -/
theorem universalZeroSumInvariant_le_natCast_iff {G : Type*}
    {Ω : Set (Multiset G)} {n : ℕ} (hn : 0 < n) :
    universalZeroSumInvariant G Ω ≤ (n : ℕ∞) ↔
      ∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω := by
  refine ⟨fun h _ hT ↦ exists_le_mem_of_universalZeroSumInvariant_le h hT, fun h ↦ ?_⟩
  rw [universalZeroSumInvariant_def]
  exact sInf_le ⟨n, hn, rfl, h⟩

/-- For $n > 0$, $n < \mathsf{d}_{\Omega}(G)$ if and only if there exists a multiset of cardinality
$n$ avoiding $\Omega$ on all submultisets. -/
theorem lt_universalZeroSumInvariant_iff {G : Type*}
    {Ω : Set (Multiset G)} {n : ℕ} (hn : 0 < n) :
    (n : ℕ∞) < universalZeroSumInvariant G Ω ↔
      ∃ T : Multiset G, T.card = n ∧ ∀ U ≤ T, U ∉ Ω := by
  rw [← not_le, universalZeroSumInvariant_le_natCast_iff hn]; push Not; rfl

/-- When $0 \notin \Omega$, $n < \mathsf{d}_{\Omega}(G)$ is equivalent for every $n \in \mathbb{N}$
to the existence of a multiset of cardinality $n$ avoiding $\Omega$ on all submultisets. -/
theorem lt_universalZeroSumInvariant_iff_of_zero_not_mem {G : Type*}
    {Ω : Set (Multiset G)} (h0 : (0 : Multiset G) ∉ Ω) {n : ℕ} :
    (n : ℕ∞) < universalZeroSumInvariant G Ω ↔
      ∃ T : Multiset G, T.card = n ∧ ∀ U ≤ T, U ∉ Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, universalZeroSumInvariant_pos G Ω, true_iff]
    exact ⟨0, Multiset.card_zero, fun U hU ↦ (nonpos_iff_eq_zero.mp hU).symm ▸ h0⟩
  · exact lt_universalZeroSumInvariant_iff hn

/-- Exact finite-value characterization of $\mathsf{d}_{\Omega}(G) = n$. -/
theorem universalZeroSumInvariant_eq_natCast_iff {G : Type*}
    {Ω : Set (Multiset G)} {n : ℕ} :
    universalZeroSumInvariant G Ω = (n : ℕ∞) ↔
      0 < n ∧ (∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω) ∧
        (1 < n → ∃ T : Multiset G, T.card = n - 1 ∧ ∀ U ≤ T, U ∉ Ω) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn0, hup, hlow⟩ ↦ ?_⟩
  · have hn0 : 0 < n := Nat.one_le_cast.mp (heq ▸ one_le_universalZeroSumInvariant G Ω)
    refine ⟨hn0, (universalZeroSumInvariant_le_natCast_iff hn0).mp heq.le, fun hn1 ↦ ?_⟩
    have hlt : ((n - 1 : ℕ) : ℕ∞) < universalZeroSumInvariant G Ω :=
      heq ▸ Nat.cast_lt.mpr (by omega)
    exact (lt_universalZeroSumInvariant_iff (by omega)).mp hlt
  · have hle := (universalZeroSumInvariant_le_natCast_iff hn0).mpr hup
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn0) with rfl | hn1
    · exact le_antisymm hle (one_le_universalZeroSumInvariant G Ω)
    · exact enat_eq_natCast_of_le_of_pred_lt hle
        ((lt_universalZeroSumInvariant_iff (by omega)).mpr (hlow hn1))

/-- Infinite-value characterization: $\mathsf{d}_{\Omega}(G) = \top$ if and only if for every
$n > 0$ there exists a multiset of cardinality $n$ with no submultiset in $\Omega$. -/
theorem universalZeroSumInvariant_eq_top_iff {G : Type*}
    {Ω : Set (Multiset G)} :
    universalZeroSumInvariant G Ω = ⊤ ↔
      ∀ n : ℕ, 0 < n → ∃ T : Multiset G, T.card = n ∧ ∀ U ≤ T, U ∉ Ω := by
  rw [ENat.eq_top_iff_forall_gt]
  refine ⟨fun h n hn ↦ (lt_universalZeroSumInvariant_iff hn).mp (h n), fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact universalZeroSumInvariant_pos G Ω
  · exact (lt_universalZeroSumInvariant_iff hn).mpr (h n hn)

/-- Antitonicity of the universal zero-sum invariant: if $\Omega_1 \subseteq \Omega_2$, then
$\mathsf{d}_{\Omega_2}(G) \le \mathsf{d}_{\Omega_1}(G)$. -/
theorem universalZeroSumInvariant_anti {G : Type*}
    {Ω₁ Ω₂ : Set (Multiset G)} (h : Ω₁ ⊆ Ω₂) :
    universalZeroSumInvariant G Ω₂ ≤ universalZeroSumInvariant G Ω₁ := by
  rw [universalZeroSumInvariant_def, universalZeroSumInvariant_def]
  exact sInf_le_sInf fun _ ⟨n, hn, heq, hnΩ₁⟩ ↦
    ⟨n, hn, heq, fun T hT ↦ let ⟨U, hUT, hU⟩ := hnΩ₁ T hT; ⟨U, hUT, h hU⟩⟩

/-- Isomorphism invariance of $\mathsf{d}_{\Omega}(G)$ along an additive equivalence
$e : G \simeq_+ H$. -/
theorem universalZeroSumInvariant_congr {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) (Ω : Set (Multiset G)) :
    universalZeroSumInvariant H (Multiset.map e '' Ω) = universalZeroSumInvariant G Ω := by
  have hset :
      {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        ∀ T : Multiset H, T.card = n → ∃ U ≤ T, U ∈ Multiset.map e '' Ω} =
      {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        ∀ T : Multiset G, T.card = n → ∃ U ≤ T, U ∈ Ω} := by
    ext ℓ
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hH T hT ↦ ?_,
      fun hG T hT ↦ ?_⟩
    · obtain ⟨V, hVle, W, hWΩ, rfl⟩ := hH (T.map e) (by simp [hT])
      exact ⟨W, (Multiset.map_le_map_iff e.injective).mp hVle, hWΩ⟩
    · obtain ⟨U, hUle, hUΩ⟩ := hG (T.map e.symm) (by simp [hT])
      have hmap := Multiset.map_le_map (f := e) hUle
      rw [Multiset.map_map, e.self_comp_symm, Multiset.map_id] at hmap
      exact ⟨U.map e, hmap, U, hUΩ, rfl⟩
  rw [universalZeroSumInvariant_def, universalZeroSumInvariant_def, hset]

/-- A subset $\Omega \subseteq \mathcal{B}(G)$ is *minimal with respect to $t > 0$* if every
element of $\Omega$ is zero-sum, $\mathsf{d}_{\Omega}(G) = t$, and every proper subset
$\Omega' \subsetneq \Omega$ satisfies $\mathsf{d}_{\Omega'}(G) \neq t$. -/
def IsMinimalZeroSumSetFor (G : Type*) [AddCommMonoid G] (t : ℕ)
    (Ω : Set (Multiset G)) : Prop :=
  (∀ W ∈ Ω, IsZeroSum W) ∧ 0 < t ∧ universalZeroSumInvariant G Ω = (t : ℕ∞) ∧
    ∀ Ω' ⊂ Ω, universalZeroSumInvariant G Ω' ≠ (t : ℕ∞)

theorem isMinimalZeroSumSetFor_def (G : Type*) [AddCommMonoid G] (t : ℕ)
    (Ω : Set (Multiset G)) :
    IsMinimalZeroSumSetFor G t Ω =
      ((∀ W ∈ Ω, IsZeroSum W) ∧ 0 < t ∧ universalZeroSumInvariant G Ω = (t : ℕ∞) ∧
        ∀ Ω' ⊂ Ω, universalZeroSumInvariant G Ω' ≠ (t : ℕ∞)) := by rfl

@[grind =]
theorem isMinimalZeroSumSetFor_iff {G : Type*} [AddCommMonoid G] {t : ℕ}
    {Ω : Set (Multiset G)} :
    IsMinimalZeroSumSetFor G t Ω ↔
      (∀ W ∈ Ω, IsZeroSum W) ∧ 0 < t ∧ universalZeroSumInvariant G Ω = (t : ℕ∞) ∧
        ∀ Ω' ⊂ Ω, universalZeroSumInvariant G Ω' ≠ (t : ℕ∞) := by rfl

/-- Single-element removal criterion: assuming $\Omega \subseteq \mathcal{B}(G)$, $t > 0$, and
$\mathsf{d}_{\Omega}(G) = t$, $\Omega$ is minimal with respect to $t$ if and only if removing any
single sequence $W \in \Omega$ changes the invariant from $t$. -/
theorem isMinimalZeroSumSetFor_iff_forall_diff_singleton {G : Type*} [AddCommMonoid G]
    {t : ℕ} {Ω : Set (Multiset G)} (hzero : ∀ W ∈ Ω, IsZeroSum W) (ht : 0 < t)
    (hd : universalZeroSumInvariant G Ω = (t : ℕ∞)) :
    IsMinimalZeroSumSetFor G t Ω ↔
      ∀ W ∈ Ω, universalZeroSumInvariant G (Ω \ {W}) ≠ (t : ℕ∞) := by
  rw [isMinimalZeroSumSetFor_iff]
  refine ⟨fun h W hW ↦ h.2.2.2 (Ω \ {W}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub hW).2 rfl⟩,
    fun h ↦ ⟨hzero, ht, hd, fun Ω' hΩ' heq ↦ ?_⟩⟩
  obtain ⟨W, hWΩ, hWnot⟩ := Set.exists_of_ssubset hΩ'
  have hsub₁ : Ω' ⊆ Ω \ {W} := fun U hU ↦ ⟨hΩ'.1 hU, fun hUW ↦ hWnot (hUW ▸ hU)⟩
  have hle₁ : (t : ℕ∞) ≤ universalZeroSumInvariant G (Ω \ {W}) :=
    hd ▸ universalZeroSumInvariant_anti Set.sdiff_subset
  have hle₂ : universalZeroSumInvariant G (Ω \ {W}) ≤ (t : ℕ∞) :=
    heq ▸ universalZeroSumInvariant_anti hsub₁
  exact h W hWΩ (le_antisymm hle₂ hle₁)

end UniversalZeroSumInvariant

/-! ### 2. Bridge to Davenport's constant and minimal Davenport sets -/

section MinimalDavenportDef

/-- A subset $\Omega \subseteq \mathcal{B}(G)$ of an additive abelian group $G$ is a *minimal set
with respect to Davenport's constant* if it is minimal with respect to $\mathrm{D}(G)$. -/
def IsMinimalDavenportSet (G : Type*) [AddCommGroup G]
    (Ω : Set (Multiset G)) : Prop :=
  IsMinimalZeroSumSetFor G (davenportConstant G) Ω

theorem isMinimalDavenportSet_def (G : Type*) [AddCommGroup G]
    (Ω : Set (Multiset G)) :
    IsMinimalDavenportSet G Ω = IsMinimalZeroSumSetFor G (davenportConstant G) Ω := by rfl

@[grind =]
theorem isMinimalDavenportSet_iff {G : Type*} [AddCommGroup G]
    {Ω : Set (Multiset G)} :
    IsMinimalDavenportSet G Ω ↔
      (∀ W ∈ Ω, IsZeroSum W) ∧ 0 < davenportConstant G ∧
        universalZeroSumInvariant G Ω = (davenportConstant G : ℕ∞) ∧
        ∀ Ω' ⊂ Ω, universalZeroSumInvariant G Ω' ≠ (davenportConstant G : ℕ∞) := by
  rfl

end MinimalDavenportDef

section FiniteDavenportBridge

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- For every finite additive abelian group $G$, the universal zero-sum invariant with respect to
minimal zero-sum sequences $\mathcal{A}(G)$ equals Davenport's constant $\mathrm{D}(G)$. -/
theorem universalZeroSumInvariant_minimalZeroSumSequences :
    universalZeroSumInvariant G (minimalZeroSumSequences G) =
      (davenportConstant G : ℕ∞) := by
  rw [universalZeroSumInvariant_eq_natCast_iff]
  refine ⟨davenportConstant_pos G, fun T hT ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_ofFn_eq_of_card_eq hT
    have hnot : ¬ IsZeroSumFreeSeq (ofFn g) := by
      rw [isZeroSumFreeSeq_ofFn_iff]
      exact not_isZeroSumFree_of_davenportConstant_le le_rfl g
    obtain ⟨U, hU, hUmin⟩ := not_isZeroSumFreeSeq_iff_exists_minimalZeroSum.mp hnot
    exact ⟨U, hU, mem_minimalZeroSumSequences.mpr hUmin⟩
  · obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one G
    refine ⟨ofFn g, card_ofFn g, fun U hU hUmin ↦ ?_⟩
    exact not_isZeroSumFreeSeq_iff_exists_minimalZeroSum.mpr
      ⟨U, hU, mem_minimalZeroSumSequences.mp hUmin⟩
      (isZeroSumFreeSeq_ofFn_iff.mpr hg)

/-- Single-atom removal criterion for $\mathcal{A}(G)$: $\mathcal{A}(G)$ is minimal with respect
to $\mathrm{D}(G)$ if and only if $\mathsf{d}_{\mathcal{A}(G) \setminus \{W\}}(G) \neq
\mathrm{D}(G)$ for every $W \in \mathcal{A}(G)$. -/
theorem isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔
      ∀ W ∈ minimalZeroSumSequences G,
        universalZeroSumInvariant G (minimalZeroSumSequences G \ {W}) ≠
          (davenportConstant G : ℕ∞) := by
  rw [isMinimalDavenportSet_def]
  exact isMinimalZeroSumSetFor_iff_forall_diff_singleton
    (fun _ hW ↦ (mem_minimalZeroSumSequences.mp hW).isZeroSum)
    (davenportConstant_pos G)
    (universalZeroSumInvariant_minimalZeroSumSequences G)

/-- Isolating-sequence characterization: $\mathcal{A}(G)$ is minimal with respect to
$\mathrm{D}(G)$ if and only if every atom $W \in \mathcal{A}(G)$ is the unique minimal zero-sum
submultiset of some multiset $T$ of cardinality $\mathrm{D}(G)$ containing $W$. -/
theorem isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔
      ∀ W ∈ minimalZeroSumSequences G,
        ∃ T : Multiset G, T.card = davenportConstant G ∧ W ≤ T ∧
          ∀ U ≤ T, U ∈ minimalZeroSumSequences G → U = W := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton]
  refine forall₂_congr fun W _ ↦ ?_
  have hge : (davenportConstant G : ℕ∞) ≤
      universalZeroSumInvariant G (minimalZeroSumSequences G \ {W}) := by
    rw [← universalZeroSumInvariant_minimalZeroSumSequences G]
    exact universalZeroSumInvariant_anti Set.sdiff_subset
  have hne_iff_lt :
      universalZeroSumInvariant G (minimalZeroSumSequences G \ {W}) ≠
        (davenportConstant G : ℕ∞) ↔
      (davenportConstant G : ℕ∞) <
        universalZeroSumInvariant G (minimalZeroSumSequences G \ {W}) :=
    ⟨fun hne ↦ lt_of_le_of_ne hge hne.symm, fun hlt ↦ hlt.ne'⟩
  rw [hne_iff_lt, lt_universalZeroSumInvariant_iff (davenportConstant_pos G)]
  refine ⟨fun ⟨T, hTcard, hTavoid⟩ ↦ ?_, fun ⟨T, hTcard, _, hTuniq⟩ ↦ ⟨T, hTcard, ?_⟩⟩
  · have hWonly : ∀ U ≤ T, U ∈ minimalZeroSumSequences G → U = W :=
      fun U hUT hUmin ↦ by_contra fun hUW ↦ hTavoid U hUT ⟨hUmin, hUW⟩
    obtain ⟨U₀, hU₀T, hU₀min⟩ := exists_le_mem_of_universalZeroSumInvariant_le
      (universalZeroSumInvariant_minimalZeroSumSequences G).le hTcard
    exact ⟨T, hTcard, hWonly U₀ hU₀T hU₀min ▸ hU₀T, hWonly⟩
  · exact fun U hUT ⟨hUmin, hUW⟩ ↦ hUW (hTuniq U hUT hUmin)

variable {G}

/-- Every minimal zero-sum sequence over a finite additive abelian group $G$ has cardinality at
most $\mathrm{D}(G)$. -/
theorem card_le_davenportConstant_of_mem_minimalZeroSumSequences
    {W : Multiset G} (hW : W ∈ minimalZeroSumSequences G) :
    W.card ≤ davenportConstant G := by
  rw [mem_minimalZeroSumSequences] at hW
  by_contra! hlt
  obtain ⟨S, hSW, hScard⟩ := exists_le_card_eq hlt.le
  obtain ⟨U, hUS, hUmin⟩ := exists_le_mem_of_universalZeroSumInvariant_le
    (universalZeroSumInvariant_minimalZeroSumSequences G).le hScard
  rw [mem_minimalZeroSumSequences] at hUmin
  have hUW : U = W := hW.eq_of_le (hUS.trans hSW) hUmin.ne_zero hUmin.sum_eq_zero
  have hcard_le : W.card ≤ davenportConstant G := by
    rw [← hUW, ← hScard]; exact Multiset.card_le_card hUS
  omega

/-- Dot-notation form of `card_le_davenportConstant_of_mem_minimalZeroSumSequences`. -/
theorem IsMinimalZeroSum.card_le_davenportConstant {W : Multiset G} (hW : IsMinimalZeroSum W) :
    W.card ≤ davenportConstant G :=
  card_le_davenportConstant_of_mem_minimalZeroSumSequences (mem_minimalZeroSumSequences.mpr hW)

end FiniteDavenportBridge

section EquivalenceInvariance

/-- Image of $\mathcal{A}(G)$ under `Multiset.map e` along an additive equivalence
$e : G \simeq_+ H$ equals $\mathcal{A}(H)$. -/
theorem image_map_minimalZeroSumSequences {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) :
    Multiset.map e '' minimalZeroSumSequences G = minimalZeroSumSequences H := by
  ext W
  simp only [Set.mem_image, mem_minimalZeroSumSequences]
  refine ⟨fun ⟨U, hU, hUW⟩ ↦ hUW ▸ by simpa using hU,
    fun hW ↦ ⟨W.map e.symm, by simpa using hW, ?_⟩⟩
  rw [Multiset.map_map, e.self_comp_symm, Multiset.map_id]

private theorem isMinimalDavenportSet_minimalZeroSumSequences_of_addEquiv {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] (f : A ≃+ B)
    (hA : IsMinimalDavenportSet A (minimalZeroSumSequences A)) :
    IsMinimalDavenportSet B (minimalZeroSumSequences B) := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton] at hA ⊢
  intro W hW
  have himg : Multiset.map f '' (minimalZeroSumSequences A \ {W.map f.symm}) =
      minimalZeroSumSequences B \ {W} := by
    rw [Set.image_sdiff (Multiset.map_injective f.injective), image_map_minimalZeroSumSequences,
      Set.image_singleton, Multiset.map_map, f.self_comp_symm, Multiset.map_id]
  rw [← himg, universalZeroSumInvariant_congr f, ← davenportConstant_congr f]
  exact hA (W.map f.symm) (by simpa using hW)

/-- Isomorphism invariance of whether $\mathcal{A}(G)$ is a minimal set representing Davenport's
constant. -/
theorem isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H] (e : G ≃+ H) :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔
      IsMinimalDavenportSet H (minimalZeroSumSequences H) :=
  ⟨isMinimalDavenportSet_minimalZeroSumSequences_of_addEquiv e,
    isMinimalDavenportSet_minimalZeroSumSequences_of_addEquiv e.symm⟩

end EquivalenceInvariance

end Papers.arxiv_2607_02132
