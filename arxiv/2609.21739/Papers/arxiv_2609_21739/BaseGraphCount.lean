module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21739.BaseGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Clique Count Evaluation for Base Graphs

This module evaluates the exact number of cliques $\gamma(H_x)$ in the base graph $H_x$ on
$m + 2\ell$ vertices constructed in `BaseGraph.lean`, completing Section 3 of
*Range of Clique Counts in Graphs* by Neve, Pokrovskiy, and Shapiro (`arXiv:2609.21739`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_21739.commonCoreNeighbors`: the set $N^*(\mathbf{v}_S) \subseteq M_0$ of
  common core neighbors of a satellite transversal indexed by $S \subseteq \mathrm{Fin}\,\ell$ and
  $\mathbf{v}_S : S \to \mathrm{Fin}\,2$.
* `Papers.arxiv_2609_21739.restrictionCount`: the restricted active-vector count
  $\sigma_x(\mathbf{v}_S) = |\{\mathbf{u} \in D_x : \mathbf{u}|_S = \mathbf{v}_S\}|$.
* `Papers.arxiv_2609_21739.card_commonCoreNeighbors`: exact formula
  $|N^*(\mathbf{v}_S)| = a + \sum_{r \notin S} (2^\ell + 2^{r+1}) + \sigma_x(\mathbf{v}_S) +
  \sum_{r \in S} (\mathbf{v}_S)_r 2^r$ for every nonempty $S \subseteq \mathrm{Fin}\,\ell$.
* `Papers.arxiv_2609_21739.baseGraphConst`, `Papers.arxiv_2609_21739.baseGraphCarry`,
  `Papers.arxiv_2609_21739.cliqueCount_baseGraph`,
  `Papers.arxiv_2609_21739.exists_baseGraph_family`: the exact base-graph clique count
  $\gamma(H_x) = C_{a,\ell,m} + 2^a (x - 1) + 2^{a + 2^\ell + 1} f_{\ell,m}(x)$ for
  $x \in [1, 2^{2^\ell}]$.

## Source correspondence

* Section 3 (Constructing the Base Graphs, lines 134–143 and 309–341): Lemma 3.1 (`q2`),
  binary sum identity (1), transversal clique decomposition (2), common core neighborhood size
  formula, carry term $f_{\ell,m}(x)$ in (3), and full-transversal sum (4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21739

open scoped Finset

/-! ### 1. Transversal Decomposition of Cliques in `baseGraph` -/

private def coreFinset (m ℓ : ℕ) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ coreCliqueSet m ℓ)

private lemma mem_coreFinset_iff {m ℓ : ℕ} {u : Fin (m + 2 * ℓ)} :
    u ∈ coreFinset m ℓ ↔ u ∈ coreCliqueSet m ℓ := by
  simp [coreFinset]

private lemma card_coreFinset (m ℓ : ℕ) : #(coreFinset m ℓ) = m := by
  rw [coreFinset, ← Fintype.card_subtype, card_coreCliqueSet]

/-- The finite set $N^*(\mathbf{v}_S) \subseteq M_0$ of common core neighbors in `baseGraph` of
the satellite transversal $\{s_r((\mathbf{v}_S)_r) : r \in S\}$. -/
noncomputable def commonCoreNeighbors {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (S : Finset (Fin ℓ)) (vS : S → Fin 2) : Finset (Fin (m + 2 * ℓ)) := by
  classical
  exact (coreFinset m ℓ).filter fun u ↦ ∀ r : S, satelliteCoreAdjPred haℓm x r.1 (vS r) u

lemma mem_commonCoreNeighbors_iff {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} {vS : S → Fin 2} {u : Fin (m + 2 * ℓ)} :
    u ∈ commonCoreNeighbors haℓm x S vS ↔
      u ∈ coreCliqueSet m ℓ ∧ ∀ r : S, satelliteCoreAdjPred haℓm x r.1 (vS r) u := by
  classical
  simp [commonCoreNeighbors, mem_coreFinset_iff]

@[simp]
theorem card_commonCoreNeighbors_empty {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (vS : (∅ : Finset (Fin ℓ)) → Fin 2) :
    #(commonCoreNeighbors haℓm x ∅ vS) = m := by
  have heq : commonCoreNeighbors haℓm x ∅ vS = coreFinset m ℓ := by
    ext u
    rw [mem_commonCoreNeighbors_iff, mem_coreFinset_iff]
    simp
  rw [heq, card_coreFinset]

private noncomputable def cliqueToTransversal {a ℓ m : ℕ}
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (C : {C : Finset (Fin (m + 2 * ℓ)) //
      (baseGraph a ℓ m haℓm x).IsClique (C : Set (Fin (m + 2 * ℓ)))}) :
    Σ (S : Finset (Fin ℓ)) (vS : S → Fin 2), (commonCoreNeighbors haℓm x S vS).powerset :=
  let S : Finset (Fin ℓ) := Finset.univ.filter fun r : Fin ℓ ↦
    ∃ k : Fin 2, satelliteVertex m ℓ r k ∈ C.1
  let vS : S → Fin 2 := fun r ↦ if satelliteVertex m ℓ r.1 0 ∈ C.1 then 0 else 1
  let U : Finset (Fin (m + 2 * ℓ)) := C.1.filter (· ∈ coreCliqueSet m ℓ)
  have hvS_mem : ∀ r : S, satelliteVertex m ℓ r.1 (vS r) ∈ C.1 := by
    intro r
    dsimp only [vS]
    split_ifs with h0
    · exact h0
    · have hex : ∃ k : Fin 2, satelliteVertex m ℓ r.1 k ∈ C.1 :=
        (Finset.mem_filter.mp r.2).2
      obtain ⟨⟨_ | _ | _, hk⟩, hmem⟩ := hex
      · exact False.elim (h0 hmem)
      · exact hmem
      · omega
  have hU_mem : U ∈ (commonCoreNeighbors haℓm x S vS).powerset := by
    rw [Finset.mem_powerset]
    intro u hu
    obtain ⟨huC, huCore⟩ := Finset.mem_filter.mp hu
    rw [mem_commonCoreNeighbors_iff]
    refine ⟨huCore, fun r ↦ ?_⟩
    have hsC := hvS_mem r
    have hne : satelliteVertex m ℓ r.1 (vS r) ≠ u := fun hEq ↦
      satelliteVertex_notMem_coreCliqueSet m ℓ r.1 (vS r) (hEq ▸ huCore)
    have hadj := C.2 (Finset.mem_coe.mpr hsC) (Finset.mem_coe.mpr huC) hne
    exact (baseGraph_adj_satellite_of_mem_core_iff haℓm x r.1 (vS r) huCore).mp hadj
  ⟨S, vS, ⟨U, hU_mem⟩⟩

private def transversalToClique {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (p : Σ (S : Finset (Fin ℓ)) (vS : S → Fin 2), (commonCoreNeighbors haℓm x S vS).powerset) :
    {C : Finset (Fin (m + 2 * ℓ)) //
      (baseGraph a ℓ m haℓm x).IsClique (C : Set (Fin (m + 2 * ℓ)))} := by
  rcases p with ⟨S, vS, ⟨U, hU⟩⟩
  rw [Finset.mem_powerset] at hU
  let sat : Finset (Fin (m + 2 * ℓ)) := S.attach.image fun r : S ↦ satelliteVertex m ℓ r.1 (vS r)
  refine ⟨U ∪ sat, ?_⟩
  rw [Finset.coe_union, SimpleGraph.isClique_iff]
  intro u hu w hw hne
  simp only [Set.mem_union, Finset.mem_coe, sat, Finset.mem_image, Finset.mem_attach,
    true_and] at hu hw
  rcases hu with huU | ⟨r₁, rfl⟩ <;> rcases hw with hwU | ⟨r₂, rfl⟩
  · have huCore := (mem_commonCoreNeighbors_iff.mp (hU huU)).1
    have hwCore := (mem_commonCoreNeighbors_iff.mp (hU hwU)).1
    exact (baseGraph_adj_core_core haℓm x huCore hwCore).mpr hne
  · obtain ⟨huCore, huPred⟩ := mem_commonCoreNeighbors_iff.mp (hU huU)
    exact ((baseGraph_adj_satellite_of_mem_core_iff haℓm x r₂.1 (vS r₂) huCore).mpr
      (huPred r₂)).symm
  · obtain ⟨hwCore, hwPred⟩ := mem_commonCoreNeighbors_iff.mp (hU hwU)
    exact (baseGraph_adj_satellite_of_mem_core_iff haℓm x r₁.1 (vS r₁) hwCore).mpr (hwPred r₁)
  · have hr_ne : r₁.1 ≠ r₂.1 := fun hEq ↦ by
      have hr : r₁ = r₂ := Subtype.ext hEq
      subst hr
      exact hne rfl
    exact (baseGraph_adj_satellite_satellite haℓm x r₁.1 r₂.1 (vS r₁) (vS r₂)).mpr hr_ne

private lemma sigma_transversal_ext {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S₁ S₂ : Finset (Fin ℓ)} (hS : S₁ = S₂)
    {v₁ : S₁ → Fin 2} {v₂ : S₂ → Fin 2} (hv : ∀ r : S₁, v₁ r = v₂ ⟨r.1, hS ▸ r.2⟩)
    {U₁ : (commonCoreNeighbors haℓm x S₁ v₁).powerset}
    {U₂ : (commonCoreNeighbors haℓm x S₂ v₂).powerset} (hU : U₁.1 = U₂.1) :
    (⟨S₁, v₁, U₁⟩ : Σ (S : Finset (Fin ℓ)) (vS : S → Fin 2),
      (commonCoreNeighbors haℓm x S vS).powerset) = ⟨S₂, v₂, U₂⟩ := by
  subst hS
  have hv' : v₁ = v₂ := funext hv
  subst hv'
  obtain rfl := Subtype.ext hU
  rfl

private noncomputable def cliqueEquivTransversal {a ℓ m : ℕ}
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ) :
    {C : Finset (Fin (m + 2 * ℓ)) //
      (baseGraph a ℓ m haℓm x).IsClique (C : Set (Fin (m + 2 * ℓ)))} ≃
      Σ (S : Finset (Fin ℓ)) (vS : S → Fin 2), (commonCoreNeighbors haℓm x S vS).powerset where
  toFun := cliqueToTransversal haℓm x
  invFun := transversalToClique haℓm x
  left_inv C := by
    apply Subtype.ext
    ext u
    dsimp only [transversalToClique, cliqueToTransversal]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
    refine ⟨?_, ?_⟩
    · rintro (⟨huC, _⟩ | ⟨r, rfl⟩)
      · exact huC
      · split_ifs with h0
        · exact h0
        · obtain ⟨⟨_ | _ | _, hk⟩, hmem⟩ := (Finset.mem_filter.mp r.2).2
          · exact False.elim (h0 hmem)
          · exact hmem
          · omega
    · intro huC
      rcases mem_coreCliqueSet_or_eq_satelliteVertex u with huCore | ⟨r, k, rfl⟩
      · exact Or.inl ⟨huC, huCore⟩
      · have hr : r ∈ Finset.univ.filter fun r' : Fin ℓ ↦
            ∃ k' : Fin 2, satelliteVertex m ℓ r' k' ∈ C.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨k, huC⟩⟩
        refine Or.inr ⟨⟨r, hr⟩, ?_⟩
        dsimp only
        split_ifs with h0
        · rcases k with ⟨_ | _ | _, hk⟩
          · rfl
          · have hne : satelliteVertex m ℓ r 0 ≠ satelliteVertex m ℓ r 1 := fun hEq ↦ by
              have h01 := (satelliteVertex_eq_iff.mp hEq).2
              exact absurd (congrArg Fin.val h01) (by decide)
            have hadj := C.2 (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr huC) hne
            exact False.elim
              ((baseGraph_adj_satellite_satellite haℓm x r r 0 1).mp hadj rfl)
          · omega
        · rcases k with ⟨_ | _ | _, hk⟩
          · exact False.elim (h0 huC)
          · rfl
          · omega
  right_inv := by
    rintro ⟨S, vS, ⟨U, hU⟩⟩
    rw [Finset.mem_powerset] at hU
    dsimp only [cliqueToTransversal, transversalToClique]
    let C₀ := U ∪ S.attach.image fun r' : S ↦ satelliteVertex m ℓ r'.1 (vS r')
    let S' := Finset.univ.filter fun r : Fin ℓ ↦
      ∃ k : Fin 2, satelliteVertex m ℓ r k ∈ C₀
    have hS_eq : S' = S := by
      ext r
      simp only [S', C₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_attach]
      refine ⟨?_, fun hr ↦ ⟨vS ⟨r, hr⟩, Or.inr ⟨⟨r, hr⟩, rfl⟩⟩⟩
      rintro ⟨k, hmem | ⟨r', hEq⟩⟩
      · exact False.elim
          (satelliteVertex_notMem_coreCliqueSet m ℓ r k
            (mem_commonCoreNeighbors_iff.mp (hU hmem)).1)
      · obtain ⟨rfl, _⟩ := satelliteVertex_eq_iff.mp hEq
        exact r'.2
    have hv_eq : ∀ r : S',
        (if satelliteVertex m ℓ r.1 0 ∈ C₀ then (0 : Fin 2) else 1) = vS ⟨r.1, hS_eq ▸ r.2⟩ := by
      intro r
      have hrS : r.1 ∈ S := hS_eq ▸ r.2
      split_ifs with h0
      · simp only [C₀, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and] at h0
        rcases h0 with hU0 | ⟨r', hEq⟩
        · exact False.elim (satelliteVertex_notMem_coreCliqueSet m ℓ r.1 0
            (mem_commonCoreNeighbors_iff.mp (hU hU0)).1)
        · obtain ⟨hr_eq, hk_eq⟩ := satelliteVertex_eq_iff.mp hEq
          have hr' : r' = ⟨r.1, hrS⟩ := Subtype.ext hr_eq
          subst hr'
          exact hk_eq.symm
      · simp only [C₀, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          not_or] at h0
        rcases hval : vS ⟨r.1, hrS⟩ with ⟨_ | _ | _, hk⟩
        · exact False.elim (h0.2 ⟨⟨r.1, hrS⟩, by rw [hval]; rfl⟩)
        · rfl
        · omega
    have hU_eq : C₀.filter (· ∈ coreCliqueSet m ℓ) = U := by
      ext u
      simp only [C₀, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and]
      refine ⟨?_, fun hu ↦ ⟨Or.inl hu, (mem_commonCoreNeighbors_iff.mp (hU hu)).1⟩⟩
      rintro ⟨hu | ⟨r', rfl⟩, huCore⟩
      · exact hu
      · exact False.elim (satelliteVertex_notMem_coreCliqueSet m ℓ r'.1 (vS r') huCore)
    exact sigma_transversal_ext hS_eq hv_eq hU_eq

/-- **Transversal Decomposition of `cliqueCount (baseGraph ...)`**:
$\gamma(H_x) = 2^m + \sum_{\emptyset \ne S \subseteq \mathrm{Fin}\,\ell}
\sum_{\mathbf{v}_S : S \to \mathrm{Fin}\,2} 2^{|N^*(\mathbf{v}_S)|}$. -/
theorem cliqueCount_baseGraph_eq_sum_transversals {a ℓ m : ℕ}
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ) :
    cliqueCount (baseGraph a ℓ m haℓm x) =
      2 ^ m + ∑ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))).erase ∅,
        ∑ vS : S → Fin 2, 2 ^ #(commonCoreNeighbors haℓm x S vS) := by
  classical
  rw [cliqueCount_eq_card_filter, ← Fintype.card_subtype,
    Fintype.card_congr (cliqueEquivTransversal haℓm x), Fintype.card_sigma]
  have hterm : ∀ S : Finset (Fin ℓ),
      Fintype.card (Σ vS : S → Fin 2, (commonCoreNeighbors haℓm x S vS).powerset) =
        ∑ vS : S → Fin 2, 2 ^ #(commonCoreNeighbors haℓm x S vS) := by
    intro S
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun vS _ ↦ ?_
    rw [Fintype.card_coe, Finset.card_powerset]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin ℓ)))]
  congr 1
  simp

/-! ### 2. Exact Cardinality of Common Core Neighbors $N^*(\mathbf{v}_S)$ -/

/-- The restricted active-vector count
$\sigma_x(\mathbf{v}_S) = |\{\mathbf{u} \in D_x : \mathbf{u}|_S = \mathbf{v}_S\}|$. -/
def restrictionCount (ℓ x : ℕ) (S : Finset (Fin ℓ)) (vS : S → Fin 2) : ℕ :=
  #((activeVectors ℓ x).filter fun u : Fin ℓ → Fin 2 ↦ ∀ r : S, u r.1 = vS r)

lemma restrictionCount_def (ℓ x : ℕ) (S : Finset (Fin ℓ)) (vS : S → Fin 2) :
    restrictionCount ℓ x S vS =
      #((activeVectors ℓ x).filter fun u : Fin ℓ → Fin 2 ↦ ∀ r : S, u r.1 = vS r) := by rfl

@[simp]
theorem restrictionCount_univ (ℓ x : ℕ) (v : ↥(Finset.univ : Finset (Fin ℓ)) → Fin 2) :
    restrictionCount ℓ x Finset.univ v =
      if (fun p : Fin ℓ ↦ v ⟨p, Finset.mem_univ p⟩) ∈ activeVectors ℓ x then 1 else 0 := by
  let w : Fin ℓ → Fin 2 := fun p ↦ v ⟨p, Finset.mem_univ p⟩
  have hfilt : ((activeVectors ℓ x).filter fun u : Fin ℓ → Fin 2 ↦
      ∀ r : ↥(Finset.univ : Finset (Fin ℓ)), u r.1 = v r) =
      if w ∈ activeVectors ℓ x then {w} else ∅ := by
    ext u
    simp only [Finset.mem_filter]
    split_ifs with hw
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨_, hall⟩ ↦ funext fun p ↦ hall ⟨p, Finset.mem_univ p⟩, ?_⟩
      rintro rfl
      exact ⟨hw, fun r ↦ rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hu hall
      have huw : u = w := funext fun p ↦ hall ⟨p, Finset.mem_univ p⟩
      exact hw (huw ▸ hu)
  rw [restrictionCount_def, hfilt]
  split_ifs <;> simp

private def finPartASet (a ℓ m : ℕ) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ partA a ℓ m)

private def finPartBSet (a ℓ m : ℕ) (r : Fin ℓ) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ partB a ℓ m r)

private def finPartBHalfSet (a ℓ m : ℕ) (r : Fin ℓ) (k : Fin 2) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ partBHalf a ℓ m r k)

private def finPartDSet (a ℓ m : ℕ) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ partD a ℓ m)

private def finPartESet (a ℓ m : ℕ) (r : Fin ℓ) : Finset (Fin (m + 2 * ℓ)) :=
  Finset.univ.filter (· ∈ partE a ℓ m r)

private lemma card_finPartASet {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    #(finPartASet a ℓ m) = a := by
  rw [finPartASet, ← Fintype.card_subtype, card_partA haℓm]

private lemma card_finPartBSet {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) :
    #(finPartBSet a ℓ m r) = 2 ^ (r.1 + 1) := by
  rw [finPartBSet, ← Fintype.card_subtype, card_partB haℓm r]

private lemma card_finPartBHalfSet {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m)
    (r : Fin ℓ) (k : Fin 2) :
    #(finPartBHalfSet a ℓ m r k) = 2 ^ r.1 := by
  rw [finPartBHalfSet, ← Fintype.card_subtype, card_partBHalf haℓm r k]

private lemma card_finPartESet {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) :
    #(finPartESet a ℓ m r) = 2 ^ ℓ := by
  rw [finPartESet, ← Fintype.card_subtype, card_partE haℓm r]

private lemma commonCoreNeighbors_subset_blocks {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m}
    {x : ℕ} {S : Finset (Fin ℓ)} (hS : S.Nonempty) (vS : S → Fin 2) :
    commonCoreNeighbors haℓm x S vS ⊆
      finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪
        finPartDSet a ℓ m ∪ Finset.univ.biUnion (finPartESet a ℓ m) := by
  intro u hu
  obtain ⟨r₀, hr₀⟩ := hS
  have hpred := satelliteCoreAdjPred_iff.mp
    ((mem_commonCoreNeighbors_iff.mp hu).2 ⟨r₀, hr₀⟩)
  simp only [finPartASet, finPartBSet, finPartDSet, finPartESet, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hpred with hA | ⟨p, _, hB⟩ | ⟨_, hBh⟩ | ⟨p, _, hE⟩ | ⟨v, rfl, _, _⟩
  · exact Or.inl (Or.inl (Or.inl hA))
  · exact Or.inl (Or.inl (Or.inr ⟨p, hB⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨r₀, partBHalf_subset_partB a ℓ m r₀ 0 hBh⟩))
  · exact Or.inr ⟨p, hE⟩
  · exact Or.inl (Or.inr (partDEquiv haℓm v).2)

private lemma inter_finPartASet {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (vS : S → Fin 2) :
    commonCoreNeighbors haℓm x S vS ∩ finPartASet a ℓ m = finPartASet a ℓ m := by
  ext u
  simp only [Finset.mem_inter, mem_commonCoreNeighbors_iff, finPartASet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun hA ↦ ⟨⟨partA_subset_coreCliqueSet a ℓ m hA, fun _ ↦ ?_⟩, hA⟩⟩
  exact satelliteCoreAdjPred_iff.mpr (Or.inl hA)

private lemma inter_finPartBSet_of_notMem {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (vS : S → Fin 2) {p : Fin ℓ} (hp : p ∉ S) :
    commonCoreNeighbors haℓm x S vS ∩ finPartBSet a ℓ m p = finPartBSet a ℓ m p := by
  ext u
  simp only [Finset.mem_inter, mem_commonCoreNeighbors_iff, finPartBSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun hB ↦ ⟨⟨partB_subset_coreCliqueSet a ℓ m p hB, fun r ↦ ?_⟩, hB⟩⟩
  have hpr : p ≠ r.1 := fun hEq ↦ hp (hEq ▸ r.2)
  exact satelliteCoreAdjPred_iff.mpr (Or.inr (Or.inl ⟨p, hpr, hB⟩))

private lemma inter_finPartBSet_of_mem {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (vS : S → Fin 2) {p : Fin ℓ} (hp : p ∈ S) :
    commonCoreNeighbors haℓm x S vS ∩ finPartBSet a ℓ m p =
      if vS ⟨p, hp⟩ = 1 then finPartBHalfSet a ℓ m p 0 else ∅ := by
  ext u
  rw [Finset.mem_inter, mem_commonCoreNeighbors_iff]
  split_ifs with hv1
  · simp only [finPartBSet, finPartBHalfSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hpred⟩, hB⟩
      rcases satelliteCoreAdjPred_iff.mp (hpred ⟨p, hp⟩) with
        hA | ⟨q, hqp, hBq⟩ | ⟨_, hBh⟩ | ⟨q, _, hEq⟩ | ⟨v, rfl, _, _⟩
      · exact False.elim (Set.disjoint_left.mp (disjoint_partA_partB a ℓ m p) hA hB)
      · exact False.elim (Set.disjoint_left.mp (pairwise_disjoint_partB a ℓ m hqp) hBq hB)
      · exact hBh
      · exact False.elim (Set.disjoint_left.mp (disjoint_partB_partE a ℓ m p q) hB hEq)
      · exact False.elim
          (Set.disjoint_left.mp (disjoint_partB_partD a ℓ m p) hB (partDEquiv haℓm v).2)
    · intro hBh
      have hB := partBHalf_subset_partB a ℓ m p 0 hBh
      refine ⟨⟨partB_subset_coreCliqueSet a ℓ m p hB, fun r ↦ ?_⟩, hB⟩
      by_cases hrp : r.1 = p
      · have hr : r = ⟨p, hp⟩ := Subtype.ext hrp
        subst hr
        exact satelliteCoreAdjPred_iff.mpr (Or.inr (Or.inr (Or.inl ⟨hv1, hBh⟩)))
      · exact satelliteCoreAdjPred_iff.mpr (Or.inr (Or.inl ⟨p, Ne.symm hrp, hB⟩))
  · simp only [finPartBSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨_, hpred⟩ hB
    rcases satelliteCoreAdjPred_iff.mp (hpred ⟨p, hp⟩) with
      hA | ⟨q, hqp, hBq⟩ | ⟨hk1, _⟩ | ⟨q, _, hEq⟩ | ⟨v, rfl, _, _⟩
    · exact Set.disjoint_left.mp (disjoint_partA_partB a ℓ m p) hA hB
    · exact Set.disjoint_left.mp (pairwise_disjoint_partB a ℓ m hqp) hBq hB
    · exact hv1 hk1
    · exact Set.disjoint_left.mp (disjoint_partB_partE a ℓ m p q) hB hEq
    · exact Set.disjoint_left.mp (disjoint_partB_partD a ℓ m p) hB (partDEquiv haℓm v).2

private lemma card_inter_finPartDSet {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (hS : S.Nonempty) (vS : S → Fin 2) :
    #(commonCoreNeighbors haℓm x S vS ∩ finPartDSet a ℓ m) = restrictionCount ℓ x S vS := by
  rw [restrictionCount_def]
  refine Finset.card_bij (fun u hu ↦ (partDEquiv haℓm).symm
      ⟨u, (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2⟩) ?_ ?_ ?_
  · intro u hu
    obtain ⟨huN, huD'⟩ := Finset.mem_inter.mp hu
    have huD : u ∈ partD a ℓ m := (Finset.mem_filter.mp huD').2
    set w := (partDEquiv haℓm).symm ⟨u, huD⟩
    have hw_val : (partDEquiv haℓm w).1 = u :=
      congrArg Subtype.val ((partDEquiv haℓm).apply_symm_apply ⟨u, huD⟩)
    rw [Finset.mem_filter, mem_activeVectors_iff]
    obtain ⟨r₀, hr₀⟩ := hS
    have hpred₀ := satelliteCoreAdjPred_iff.mp
      ((mem_commonCoreNeighbors_iff.mp huN).2 ⟨r₀, hr₀⟩)
    have hbit : Nat.testBit (x - 1) (psi w - 1) = true := by
      rcases hpred₀ with hA | ⟨p, _, hB⟩ | ⟨_, hBh⟩ | ⟨p, _, hE⟩ | ⟨v, hv_eq, _, hv_bit⟩
      · exact False.elim (Set.disjoint_left.mp (disjoint_partA_partD a ℓ m) hA huD)
      · exact False.elim (Set.disjoint_left.mp (disjoint_partB_partD a ℓ m p) hB huD)
      · exact False.elim (Set.disjoint_left.mp (disjoint_partB_partD a ℓ m r₀)
          (partBHalf_subset_partB a ℓ m r₀ 0 hBh) huD)
      · exact False.elim (Set.disjoint_left.mp (disjoint_partD_partE a ℓ m p) huD hE)
      · have hvw : v = w :=
          (partDEquiv haℓm).injective (Subtype.ext (hv_eq.symm.trans hw_val.symm))
        rwa [← hvw]
    refine ⟨hbit, fun r ↦ ?_⟩
    have hpred := satelliteCoreAdjPred_iff.mp ((mem_commonCoreNeighbors_iff.mp huN).2 r)
    rcases hpred with hA | ⟨p, _, hB⟩ | ⟨_, hBh⟩ | ⟨p, _, hE⟩ | ⟨v, hv_eq, hvr, _⟩
    · exact False.elim (Set.disjoint_left.mp (disjoint_partA_partD a ℓ m) hA huD)
    · exact False.elim (Set.disjoint_left.mp (disjoint_partB_partD a ℓ m p) hB huD)
    · exact False.elim (Set.disjoint_left.mp (disjoint_partB_partD a ℓ m r.1)
        (partBHalf_subset_partB a ℓ m r.1 0 hBh) huD)
    · exact False.elim (Set.disjoint_left.mp (disjoint_partD_partE a ℓ m p) huD hE)
    · have hvw : v = w :=
        (partDEquiv haℓm).injective (Subtype.ext (hv_eq.symm.trans hw_val.symm))
      rwa [← hvw]
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hsub := (partDEquiv haℓm).symm.injective hEq
    exact congrArg Subtype.val hsub
  · intro w hw
    rw [Finset.mem_filter, mem_activeVectors_iff] at hw
    let u := (partDEquiv haℓm w).1
    have huD : u ∈ partD a ℓ m := (partDEquiv haℓm w).2
    have huN : u ∈ commonCoreNeighbors haℓm x S vS := by
      rw [mem_commonCoreNeighbors_iff]
      refine ⟨partD_subset_coreCliqueSet a ℓ m huD, fun r ↦ ?_⟩
      exact satelliteCoreAdjPred_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, hw.2 r, hw.1⟩))))
    have hu_mem : u ∈ commonCoreNeighbors haℓm x S vS ∩ finPartDSet a ℓ m :=
      Finset.mem_inter.mpr ⟨huN, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huD⟩⟩
    refine ⟨u, hu_mem, ?_⟩
    exact (partDEquiv haℓm).symm_apply_apply w

private lemma inter_finPartESet_of_notMem {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (vS : S → Fin 2) {p : Fin ℓ} (hp : p ∉ S) :
    commonCoreNeighbors haℓm x S vS ∩ finPartESet a ℓ m p = finPartESet a ℓ m p := by
  ext u
  simp only [Finset.mem_inter, mem_commonCoreNeighbors_iff, finPartESet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun hE ↦ ⟨⟨partE_subset_coreCliqueSet a ℓ m p hE, fun r ↦ ?_⟩, hE⟩⟩
  have hpr : p ≠ r.1 := fun hEq ↦ hp (hEq ▸ r.2)
  exact satelliteCoreAdjPred_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hpr, hE⟩))))

private lemma inter_finPartESet_of_mem {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {S : Finset (Fin ℓ)} (vS : S → Fin 2) {p : Fin ℓ} (hp : p ∈ S) :
    commonCoreNeighbors haℓm x S vS ∩ finPartESet a ℓ m p = ∅ := by
  ext u
  simp only [Finset.mem_inter, mem_commonCoreNeighbors_iff, finPartESet, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨_, hpred⟩ hE
  rcases satelliteCoreAdjPred_iff.mp (hpred ⟨p, hp⟩) with
    hA | ⟨q, _, hB⟩ | ⟨_, hBh⟩ | ⟨q, hqp, hEq⟩ | ⟨v, rfl, _, _⟩
  · exact Set.disjoint_left.mp (disjoint_partA_partE a ℓ m p) hA hE
  · exact Set.disjoint_left.mp (disjoint_partB_partE a ℓ m q p) hB hE
  · exact Set.disjoint_left.mp (disjoint_partB_partE a ℓ m p p)
      (partBHalf_subset_partB a ℓ m p 0 hBh) hE
  · exact Set.disjoint_left.mp (pairwise_disjoint_partE a ℓ m hqp) hEq hE
  · exact Set.disjoint_left.mp (disjoint_partD_partE a ℓ m p) (partDEquiv haℓm v).2 hE

/-- **Exact Size of $N^*(\mathbf{v}_S)$**: for every nonempty $S \subseteq \mathrm{Fin}\,\ell$ and
every $\mathbf{v}_S : S \to \mathrm{Fin}\,2$,
$|N^*(\mathbf{v}_S)| = a + \sum_{r \notin S} (2^\ell + 2^{r+1}) + \sigma_x(\mathbf{v}_S) +
\sum_{r \in S} (\mathbf{v}_S)_r 2^r$. -/
theorem card_commonCoreNeighbors {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    {S : Finset (Fin ℓ)} (hS : S.Nonempty) (vS : S → Fin 2) :
    #(commonCoreNeighbors haℓm x S vS) =
      a + (∑ r ∈ Sᶜ, (2 ^ ℓ + 2 ^ (r.1 + 1))) + restrictionCount ℓ x S vS +
        ∑ r : S, (vS r).1 * 2 ^ r.1.1 := by
  let N := commonCoreNeighbors haℓm x S vS
  let U := finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪
    finPartDSet a ℓ m ∪ Finset.univ.biUnion (finPartESet a ℓ m)
  have hN_eq : N = N ∩ U :=
    (Finset.inter_eq_left.mpr (commonCoreNeighbors_subset_blocks hS vS)).symm
  have hdisj_AB : Disjoint (finPartASet a ℓ m) (Finset.univ.biUnion (finPartBSet a ℓ m)) := by
    rw [Finset.disjoint_biUnion_right]
    intro r _
    rw [Finset.disjoint_left]
    intro u ha hb
    exact Set.disjoint_left.mp (disjoint_partA_partB a ℓ m r)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hdisj_ABD : Disjoint
      (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m)) (finPartDSet a ℓ m) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u ha hd
      exact Set.disjoint_left.mp (disjoint_partA_partD a ℓ m)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hd).2
    · rw [Finset.disjoint_biUnion_left]
      intro r _
      rw [Finset.disjoint_left]
      intro u hb hd
      exact Set.disjoint_left.mp (disjoint_partB_partD a ℓ m r)
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hd).2
  have hdisj_ABDE : Disjoint
      (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪ finPartDSet a ℓ m)
      (Finset.univ.biUnion (finPartESet a ℓ m)) := by
    rw [Finset.disjoint_biUnion_right]
    intro p _
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro u ha he
      exact Set.disjoint_left.mp (disjoint_partA_partE a ℓ m p)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp he).2
    · rw [Finset.disjoint_biUnion_left]
      intro r _
      rw [Finset.disjoint_left]
      intro u hb he
      exact Set.disjoint_left.mp (disjoint_partB_partE a ℓ m r p)
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp he).2
    · rw [Finset.disjoint_left]
      intro u hd he
      exact Set.disjoint_left.mp (disjoint_partD_partE a ℓ m p)
        (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp he).2
  have hsplit_top : #N =
      #(N ∩ finPartASet a ℓ m) + #(N ∩ Finset.univ.biUnion (finPartBSet a ℓ m)) +
        #(N ∩ finPartDSet a ℓ m) + #(N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) := by
    have hd1 : Disjoint
        (N ∩ (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪ finPartDSet a ℓ m))
        (N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ABDE
    have hd2 : Disjoint
        (N ∩ (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m)))
        (N ∩ finPartDSet a ℓ m) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ABD
    have hd3 : Disjoint
        (N ∩ finPartASet a ℓ m)
        (N ∩ Finset.univ.biUnion (finPartBSet a ℓ m)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_AB
    calc
      #N = #(N ∩ U) := congrArg Finset.card hN_eq
      _ = #(N ∩ (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪
            finPartDSet a ℓ m) ∪ N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) := by
          dsimp only [U]
          rw [Finset.inter_union_distrib_left]
      _ = #(N ∩ (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m) ∪
            finPartDSet a ℓ m)) + #(N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) :=
          Finset.card_union_of_disjoint hd1
      _ = #(N ∩ (finPartASet a ℓ m ∪ Finset.univ.biUnion (finPartBSet a ℓ m))) +
            #(N ∩ finPartDSet a ℓ m) + #(N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) := by
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd2]
      _ = #(N ∩ finPartASet a ℓ m) + #(N ∩ Finset.univ.biUnion (finPartBSet a ℓ m)) +
            #(N ∩ finPartDSet a ℓ m) + #(N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) := by
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd3]
  have hB_card : #(N ∩ Finset.univ.biUnion (finPartBSet a ℓ m)) =
      (∑ r ∈ Sᶜ, 2 ^ (r.1 + 1)) + ∑ r : S, (vS r).1 * 2 ^ r.1.1 := by
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    · rw [← Finset.sum_add_sum_compl S]
      have hSc : ∑ r ∈ Sᶜ, #(N ∩ finPartBSet a ℓ m r) = ∑ r ∈ Sᶜ, 2 ^ (r.1 + 1) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [inter_finPartBSet_of_notMem vS (Finset.mem_compl.mp hr), card_finPartBSet haℓm r]
      have hS_sum : ∑ r ∈ S, #(N ∩ finPartBSet a ℓ m r) = ∑ r : S, (vS r).1 * 2 ^ r.1.1 := by
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [inter_finPartBSet_of_mem vS r.2]
        rcases vS r with ⟨_ | _ | _, hk⟩
        · simp
        · simp [card_finPartBHalfSet haℓm r.1 0]
        · omega
      rw [hSc, hS_sum, add_comm]
    · intro r₁ _ r₂ _ hne
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Set.disjoint_left.mp (pairwise_disjoint_partB a ℓ m hne)
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  have hE_card : #(N ∩ Finset.univ.biUnion (finPartESet a ℓ m)) = ∑ r ∈ Sᶜ, 2 ^ ℓ := by
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    · rw [← Finset.sum_add_sum_compl S]
      have hS_zero : ∑ r ∈ S, #(N ∩ finPartESet a ℓ m r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [inter_finPartESet_of_mem vS hr, Finset.card_empty]
      have hSc : ∑ r ∈ Sᶜ, #(N ∩ finPartESet a ℓ m r) = ∑ r ∈ Sᶜ, 2 ^ ℓ :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [inter_finPartESet_of_notMem vS (Finset.mem_compl.mp hr), card_finPartESet haℓm r]
      rw [hS_zero, zero_add, hSc]
    · intro r₁ _ r₂ _ hne
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Set.disjoint_left.mp (pairwise_disjoint_partE a ℓ m hne)
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  rw [hsplit_top, inter_finPartASet vS, card_finPartASet haℓm, hB_card,
    card_inter_finPartDSet hS vS, hE_card, Finset.sum_add_distrib]
  ring

/-! ### 3. Base-Graph Clique Count Formula (Lemma 3.1) -/

/-- Excess exponent above $a$ in $|N^*(\mathbf{v}_S)|$, independent of $a$ and $m$:
$\sum_{r \notin S} (2^\ell + 2^{r+1}) + \sigma_x(\mathbf{v}_S) +
\sum_{r \in S} (\mathbf{v}_S)_r 2^r$. -/
def properTransversalExp (ℓ x : ℕ) (S : Finset (Fin ℓ)) (vS : S → Fin 2) : ℕ :=
  (∑ r ∈ Sᶜ, (2 ^ ℓ + 2 ^ (r.1 + 1))) + restrictionCount ℓ x S vS +
    ∑ r : S, (vS r).1 * 2 ^ r.1.1

lemma card_commonCoreNeighbors_eq_add_properTransversalExp {a ℓ m : ℕ}
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ) {S : Finset (Fin ℓ)} (hS : S.Nonempty)
    (vS : S → Fin 2) :
    #(commonCoreNeighbors haℓm x S vS) = a + properTransversalExp ℓ x S vS := by
  rw [card_commonCoreNeighbors haℓm x hS vS, properTransversalExp]
  ring

/-- For every proper nonempty subset $S \subsetneq \mathrm{Fin}\,\ell$, the complement
$S^{\mathrm{c}}$ is nonempty, so `properTransversalExp ℓ x S vS ≥ 2 ^ ℓ + 1`. -/
theorem two_pow_add_one_le_properTransversalExp {ℓ x : ℕ} {S : Finset (Fin ℓ)}
    (hS_ne_univ : S ≠ Finset.univ) (vS : S → Fin 2) :
    2 ^ ℓ + 1 ≤ properTransversalExp ℓ x S vS := by
  have hSc : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hS_ne_univ
    ext r
    simp only [Finset.mem_univ, iff_true]
    by_contra hr
    have hmem : r ∈ Sᶜ := Finset.mem_compl.mpr hr
    rw [h0] at hmem
    exact Finset.notMem_empty r hmem
  obtain ⟨r₀, hr₀⟩ := hSc
  have hsingle : 2 ^ ℓ + 2 ^ (r₀.1 + 1) ≤ ∑ r ∈ Sᶜ, (2 ^ ℓ + 2 ^ (r.1 + 1)) :=
    Finset.single_le_sum (f := fun r : Fin ℓ ↦ 2 ^ ℓ + 2 ^ (r.1 + 1))
      (fun _ _ ↦ Nat.zero_le _) hr₀
  have hpow : 1 ≤ 2 ^ (r₀.1 + 1) := Nat.one_le_two_pow
  dsimp only [properTransversalExp]
  omega

/-- The constant $C_{a,\ell,m} = 2^m + 2^a \sum_{\mathbf{v} \in \{0,1\}^\ell}
2^{\sum_{p=0}^{\ell-1} v_p 2^p}$ in Lemma 3.1. -/
def baseGraphConst (a ℓ m : ℕ) : ℕ :=
  2 ^ m + 2 ^ a * ∑ v : Fin ℓ → Fin 2, 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1)

lemma baseGraphConst_def (a ℓ m : ℕ) :
    baseGraphConst a ℓ m =
      2 ^ m + 2 ^ a * ∑ v : Fin ℓ → Fin 2, 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1) := by rfl

/-- The carry function $f_{\ell,m}(x)$ in Lemma 3.1 summing
$2^{|N^*(\mathbf{v}_S)| - (a + 2^\ell + 1)}$ over all proper nonempty subsets
$\emptyset \ne S \subsetneq \mathrm{Fin}\,\ell$ and $\mathbf{v}_S : S \to \mathrm{Fin}\,2$. -/
def baseGraphCarry (ℓ x : ℕ) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S ↦ S ≠ ∅ ∧ S ≠ Finset.univ),
    ∑ vS : S → Fin 2, 2 ^ (properTransversalExp ℓ x S vS - (2 ^ ℓ + 1))

lemma baseGraphCarry_def (ℓ x : ℕ) :
    baseGraphCarry ℓ x =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S ↦ S ≠ ∅ ∧ S ≠ Finset.univ),
        ∑ vS : S → Fin 2, 2 ^ (properTransversalExp ℓ x S vS - (2 ^ ℓ + 1)) := by rfl

private lemma fullTransversal_sum {a ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) {x : ℕ} (hx : x ∈ Set.Icc 1 (2 ^ 2 ^ ℓ)) :
    (∑ v : ↥(Finset.univ : Finset (Fin ℓ)) → Fin 2,
      2 ^ #(commonCoreNeighbors haℓm x Finset.univ v)) =
      2 ^ a * (∑ v : Fin ℓ → Fin 2, 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1)) +
        2 ^ a * (x - 1) := by
  have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hcard : #(Finset.univ : Finset (Fin ℓ)) = 0 := by rw [h0, Finset.card_empty]
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let eqv : (↥(Finset.univ : Finset (Fin ℓ)) → Fin 2) ≃ (Fin ℓ → Fin 2) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin 2) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  rw [← Equiv.sum_comp eqv.symm]
  have hterm : ∀ v : Fin ℓ → Fin 2,
      2 ^ #(commonCoreNeighbors haℓm x Finset.univ (eqv.symm v)) =
        2 ^ a * 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1) +
          if v ∈ activeVectors ℓ x then 2 ^ a * 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1) else 0 := by
    intro v
    rw [card_commonCoreNeighbors haℓm x huniv_ne (eqv.symm v)]
    simp only [Finset.compl_univ, Finset.sum_empty, add_zero, restrictionCount_univ]
    have heqv_apply : ∀ p : Fin ℓ, eqv.symm v ⟨p, Finset.mem_univ p⟩ = v p := fun _ ↦ rfl
    simp_rw [heqv_apply]
    have hsum_univ : ∑ r : ↥(Finset.univ : Finset (Fin ℓ)), (v r.1).1 * 2 ^ r.1.1 =
        ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1 := by
      rw [← Finset.sum_coe_sort Finset.univ (fun p : Fin ℓ ↦ (v p).1 * 2 ^ p.1)]
    rw [hsum_univ]
    split_ifs with hv
    · have hexp : a + 1 + ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1 =
          a + (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1) + 1 := by ring
      rw [hexp, pow_succ, pow_add]
      ring
    · rw [add_zero, pow_add, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
    ← sub_one_eq_sum_activeVectors hx]

/-- **Base-Graph Clique Count Identity (Lemma 3.1)**: for all $a \in \mathbb{N}$ and positive
integers $\ell, m$ with $a + (\ell + 3) 2^\ell \le m$ and every $x \in [1, 2^{2^\ell}]$, the base
graph $H_x$ on $m + 2\ell$ vertices satisfies
$\gamma(H_x) = C_{a,\ell,m} + 2^a (x - 1) + 2^{a + 2^\ell + 1} f_{\ell,m}(x)$. -/
theorem cliqueCount_baseGraph {a ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) {x : ℕ}
    (hx : x ∈ Set.Icc 1 (2 ^ 2 ^ ℓ)) :
    cliqueCount (baseGraph a ℓ m haℓm x) =
      baseGraphConst a ℓ m + 2 ^ a * (x - 1) + 2 ^ (a + 2 ^ ℓ + 1) * baseGraphCarry ℓ x := by
  have huniv_ne_empty : (Finset.univ : Finset (Fin ℓ)) ≠ ∅ := by
    intro h0
    have hcard : #(Finset.univ : Finset (Fin ℓ)) = 0 := by rw [h0, Finset.card_empty]
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [cliqueCount_baseGraph_eq_sum_transversals haℓm x]
  have huniv_mem : (Finset.univ : Finset (Fin ℓ)) ∈
      (Finset.univ : Finset (Finset (Fin ℓ))).erase ∅ :=
    Finset.mem_erase.mpr ⟨huniv_ne_empty, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ huniv_mem, fullTransversal_sum hℓ haℓm hx]
  have hproper_eq :
      (∑ S ∈ ((Finset.univ : Finset (Finset (Fin ℓ))).erase ∅).erase Finset.univ,
        ∑ vS : S → Fin 2, 2 ^ #(commonCoreNeighbors haℓm x S vS)) =
      2 ^ (a + 2 ^ ℓ + 1) * baseGraphCarry ℓ x := by
    have hfilt : ((Finset.univ : Finset (Finset (Fin ℓ))).erase ∅).erase Finset.univ =
        (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S ↦ S ≠ ∅ ∧ S ≠ Finset.univ) := by
      ext S
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      tauto
    rw [hfilt, baseGraphCarry_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨_, hS0, hSu⟩ := Finset.mem_filter.mp hS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun vS _ ↦ ?_
    rw [card_commonCoreNeighbors_eq_add_properTransversalExp haℓm x
      (Finset.nonempty_iff_ne_empty.mpr hS0) vS]
    have hge := two_pow_add_one_le_properTransversalExp (x := x) hSu vS
    rw [← pow_add]
    congr 1
    omega
  rw [hproper_eq, baseGraphConst_def]
  ring

/-- **Existential Form of Lemma 3.1**: for every $a \in \mathbb{N}$ and positive integers $\ell, m$
with $a + (\ell + 3) 2^\ell \le m$, there exist a constant $C$ and a function $f : \mathbb{N} \to
\mathbb{N}$ such that for every $x \in [1, 2^{2^\ell}]$, there exists a simple graph $H_x$ on
$m + 2\ell$ vertices with an $m$-clique $M_0$ and
$\gamma(H_x) = C + 2^a (x - 1) + 2^{a + 2^\ell + 1} f(x)$. -/
theorem exists_baseGraph_family {a ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    ∃ (C : ℕ) (f : ℕ → ℕ), ∀ x ∈ Set.Icc 1 (2 ^ 2 ^ ℓ),
      ∃ (H : SimpleGraph (Fin (m + 2 * ℓ))) (M₀ : Set (Fin (m + 2 * ℓ))),
        M₀.ncard = m ∧ H.IsClique M₀ ∧
        cliqueCount H = C + 2 ^ a * (x - 1) + 2 ^ (a + 2 ^ ℓ + 1) * f x :=
  ⟨baseGraphConst a ℓ m, baseGraphCarry ℓ, fun x hx ↦
    ⟨baseGraph a ℓ m haℓm x, coreCliqueSet m ℓ, ncard_coreCliqueSet m ℓ,
      baseGraph_isClique_core a ℓ m haℓm x, cliqueCount_baseGraph hℓ haℓm hx⟩⟩

end Papers.arxiv_2609_21739
