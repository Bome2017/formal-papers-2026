module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Papers.arxiv_2609_12730.Defs

import PaperLib.RingTheory.SegreSubalgebra.Presentation

/-!
# Vertex-Completion Splitting and Minimal Prime Decomposition of Generalized Binomial Edge Ideals

This module establishes, under standard Lean axioms, the ideal-theoretic decomposition theory of
generalized binomial edge ideals $J_{m, G}$ used throughout the paper:

* The lifted vertex-deletion ideal `liftDeleteVertexIdeal K m G v`, representing
  $J_{m, G \setminus v}$ inside the ambient polynomial ring
  $K[x_{iu} : i \in \mathrm{Fin}\ m,\, u \in V]$, its sum identities with the single-vertex
  variable ideal `varIdeal K m {v}`, and Kumar's vertex-completion intersection formula
  $$J_{m, G} = J_{m, G_v} \cap \bigl(\langle x_{iv} : i \in \mathrm{Fin}\ m \rangle +
    J_{m, G \setminus v}\bigr),$$
  together with the characterization of internal vertices `v ∈ iv G` via strict containment
  $J_{m, G} \subsetneq J_{m, G_v}$ when $m \ge 2$.
* Primality of every cut-set candidate ideal $P_T(m, G)$ (`primeIdealCut K m G T`) over any
  integral domain $K$, proved by realizing $P_T(m, G)$ as the kernel of the componentwise Segre
  evaluation homomorphism into a polynomial integral domain.
* Rauh's minimal prime decomposition
  $$J_{m, G} = \bigcap_{T \in \mathscr{C}(G)} P_T(m, G),$$
  radicality of $J_{m, G}$ over any integral domain $K$, pairwise incomparability of $P_T(m, G)$
  across cut sets $T \in \mathscr{C}(G)$ for $m \ge 2$, and the resulting minimal primary
  decomposition, minimal primes, and associated primes of $J_{m, G}$.

## Main declarations

* `Papers.«arxiv-2609.12730».liftDeleteVertexIdeal`: extension of
  `genBinomEdgeIdeal K m (deleteVertex G v)` into `MvPolynomial (Fin m × V) K`.
* `Papers.«arxiv-2609.12730».varIdeal_singleton_sup_genBinomEdgeIdeal_eq`,
  `Papers.«arxiv-2609.12730».cliqueCompletion_sup_varIdeal_sup_liftDeleteVertexIdeal`:
  sum identities for $\langle x_{iv} \rangle + J_{m, G}$ and the sum term in the
  vertex-completion short exact sequence.
* `Papers.«arxiv-2609.12730».genBinomEdgeIdeal_eq_inf_cliqueCompletion`,
  `Papers.«arxiv-2609.12730».genBinomEdgeIdeal_lt_cliqueCompletion_iff_mem_iv`,
  `Papers.«arxiv-2609.12730».genBinomEdgeIdeal_eq_inf_and_lt_of_mem_iv`: Kumar's decomposition
  formula and its strict irredundancy at internal vertices.
* `Papers.«arxiv-2609.12730».isPrime_primeIdealCut`: primality of `primeIdealCut K m G T` over an
  integral domain.
* `Papers.«arxiv-2609.12730».primeIdealCut_cliqueCompletion_of_notMem`,
  `Papers.«arxiv-2609.12730».primeIdealCut_eq_varIdeal_singleton_sup_map_deleteVertex`,
  `Papers.«arxiv-2609.12730».primeIdealCut_insert_image_val`: behavior of `primeIdealCut` under
  clique completion and vertex deletion.
* `Papers.«arxiv-2609.12730».genBinomEdgeIdeal_eq_iInf_primeIdealCut`,
  `Papers.«arxiv-2609.12730».exists_subset_mem_cutSets_primeIdealCut_le`,
  `Papers.«arxiv-2609.12730».genBinomEdgeIdeal_eq_biInf_cutSets`,
  `Papers.«arxiv-2609.12730».isRadical_genBinomEdgeIdeal`: intersection over cut sets and
  radicality of `genBinomEdgeIdeal K m G`.
* `Papers.«arxiv-2609.12730».X_mem_primeIdealCut_iff`,
  `Papers.«arxiv-2609.12730».primeIdealCut_le_primeIdealCut_iff`,
  `Papers.«arxiv-2609.12730».isMinimalPrimaryDecomposition_genBinomEdgeIdeal`,
  `Papers.«arxiv-2609.12730».minimalPrimes_genBinomEdgeIdeal`,
  `Papers.«arxiv-2609.12730».associatedPrimes_genBinomEdgeIdeal`: irredundant minimal prime
  decomposition of `genBinomEdgeIdeal K m G` for $m \ge 2$.

## Source correspondence

* Section 2.2 (`arx-corrected.tex` lines 170–176): `isPrime_primeIdealCut`,
  `exists_subset_mem_cutSets_primeIdealCut_le`, `genBinomEdgeIdeal_eq_biInf_cutSets`,
  `isRadical_genBinomEdgeIdeal`, `primeIdealCut_le_primeIdealCut_iff`,
  `isMinimalPrimaryDecomposition_genBinomEdgeIdeal`, `minimalPrimes_genBinomEdgeIdeal`,
  `associatedPrimes_genBinomEdgeIdeal`.
* Section 2.2, Theorem 2.2 (`arx-corrected.tex` lines 178–181): `liftDeleteVertexIdeal`,
  `varIdeal_singleton_sup_genBinomEdgeIdeal_eq`,
  `cliqueCompletion_sup_varIdeal_sup_liftDeleteVertexIdeal`,
  `genBinomEdgeIdeal_eq_inf_cliqueCompletion`, `genBinomEdgeIdeal_lt_cliqueCompletion_iff_mem_iv`,
  `genBinomEdgeIdeal_eq_inf_and_lt_of_mem_iv`.
* Section 4 (`arx-corrected.tex` line 464):
  `primeIdealCut_eq_varIdeal_singleton_sup_map_deleteVertex`, `primeIdealCut_insert_image_val`.
-/

public section

namespace Papers.arxiv_2609_12730

/-! ### Variable-restriction retraction, lifted deletion ideal, and Kumar's decomposition -/

section LiftDeleteAndKumar

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def restrictVarsAlgHom (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (P : V → Prop) :
    MvPolynomial (Fin m × V) K →ₐ[K] MvPolynomial (Fin m × {u : V // ¬ P u}) K :=
  let := Classical.decPred P
  MvPolynomial.aeval fun p : Fin m × V ↦
    if hp : P p.2 then 0 else MvPolynomial.X (p.1, ⟨p.2, hp⟩)

private lemma restrictVarsAlgHom_X_of_not {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {P : V → Prop} (i : Fin m) {u : V} (hu : ¬ P u) :
    restrictVarsAlgHom K m P (MvPolynomial.X (i, u)) = MvPolynomial.X (i, ⟨u, hu⟩) := by
  rw [restrictVarsAlgHom, MvPolynomial.aeval_X]
  split_ifs with hp
  · exact (hu hp).elim
  · rfl

private lemma restrictVarsAlgHom_X_of_prop {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {P : V → Prop} (i : Fin m) {u : V} (hu : P u) :
    restrictVarsAlgHom K m P (MvPolynomial.X (i, u)) = 0 := by
  rw [restrictVarsAlgHom, MvPolynomial.aeval_X]
  split_ifs with hp
  · rfl
  · exact (hp hu).elim

private noncomputable def liftVarsAlgHom (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (P : V → Prop) :
    MvPolynomial (Fin m × {u : V // ¬ P u}) K →ₐ[K] MvPolynomial (Fin m × V) K :=
  MvPolynomial.rename (Prod.map id Subtype.val)

private lemma liftVarsAlgHom_X {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {P : V → Prop} (i : Fin m) (u : {x : V // ¬ P x}) :
    liftVarsAlgHom K m P (MvPolynomial.X (i, u)) = MvPolynomial.X (i, u.1) :=
  MvPolynomial.rename_X _ _

private lemma restrictVarsAlgHom_comp_liftVarsAlgHom (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (P : V → Prop) :
    (restrictVarsAlgHom K m P).comp (liftVarsAlgHom K m P) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun ⟨i, u⟩ ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, liftVarsAlgHom_X, restrictVarsAlgHom_X_of_not]

private lemma restrictVarsAlgHom_liftVarsAlgHom {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {P : V → Prop} (g : MvPolynomial (Fin m × {u : V // ¬ P u}) K) :
    restrictVarsAlgHom K m P (liftVarsAlgHom K m P g) = g :=
  DFunLike.congr_fun (restrictVarsAlgHom_comp_liftVarsAlgHom K m P) g

private lemma sub_liftVars_restrictVars_mem_varIdeal {K : Type*} [CommRing K] {m : ℕ}
    {V : Type*} {P : V → Prop} (f : MvPolynomial (Fin m × V) K) :
    f - liftVarsAlgHom K m P (restrictVarsAlgHom K m P f) ∈ varIdeal K m {x : V | P x} := by
  refine MvPolynomial.induction_on
    (motive := fun f ↦
      f - liftVarsAlgHom K m P (restrictVarsAlgHom K m P f) ∈ varIdeal K m {x : V | P x})
    f (fun r ↦ ?_) (fun p q hp hq ↦ ?_) (fun p ⟨i, u⟩ hp ↦ ?_)
  · rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact Ideal.zero_mem _
  · convert add_mem hp hq using 1
    simp only [map_add]; ring
  · by_cases hu : P u
    · rw [map_mul, restrictVarsAlgHom_X_of_prop i hu, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (X_mem_varIdeal i hu)
    · rw [map_mul, restrictVarsAlgHom_X_of_not i hu, map_mul, liftVarsAlgHom_X]
      convert Ideal.mul_mem_right (MvPolynomial.X (i, u)) _ hp using 1
      ring

private lemma comap_restrictVarsAlgHom_eq_varIdeal_sup_map (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (P : V → Prop) (I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)) :
    I.comap (restrictVarsAlgHom K m P).toRingHom =
      varIdeal K m {x : V | P x} ⊔ I.map (liftVarsAlgHom K m P).toRingHom := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · have hmem : liftVarsAlgHom K m P (restrictVarsAlgHom K m P f) ∈
        I.map (liftVarsAlgHom K m P).toRingHom :=
      Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp hf)
    have hsub := sub_liftVars_restrictVars_mem_varIdeal (P := P) f
    rw [← sub_add_cancel f (liftVarsAlgHom K m P (restrictVarsAlgHom K m P f))]
    exact add_mem (Ideal.mem_sup_left hsub) (Ideal.mem_sup_right hmem)
  · rw [varIdeal_def, Ideal.span_le]
    rintro _ ⟨i, u, hu, rfl⟩
    change restrictVarsAlgHom K m P (MvPolynomial.X (i, u)) ∈ I
    rw [restrictVarsAlgHom_X_of_prop (P := P) i hu]
    exact Ideal.zero_mem I
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change restrictVarsAlgHom K m P (liftVarsAlgHom K m P g) ∈ I
    rwa [restrictVarsAlgHom_liftVarsAlgHom]

/-- Extension of the generalized binomial edge ideal `genBinomEdgeIdeal K m (deleteVertex G v)`
of $G \setminus v$ into the ambient polynomial ring `MvPolynomial (Fin m × V) K`. -/
noncomputable def liftDeleteVertexIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) : Ideal (MvPolynomial (Fin m × V) K) :=
  (genBinomEdgeIdeal K m (deleteVertex G v)).map
    (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom

/-- Unfolding equation for `liftDeleteVertexIdeal`. -/
theorem liftDeleteVertexIdeal_def (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    liftDeleteVertexIdeal K m G v =
      (genBinomEdgeIdeal K m (deleteVertex G v)).map
        (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom := by rfl

/-- Explicit `2`-minor span presentation of `liftDeleteVertexIdeal K m G v`: it is generated by
`minor2 K i₁ i₂ u₁ u₂` for edges `{u₁, u₂}` of `G` avoiding `v`. -/
theorem liftDeleteVertexIdeal_eq_span (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    liftDeleteVertexIdeal K m G v =
      Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u₁ u₂ : V),
        i₁ ≠ i₂ ∧ u₁ ≠ v ∧ u₂ ≠ v ∧ G.Adj u₁ u₂ ∧ p = minor2 K i₁ i₂ u₁ u₂} := by
  rw [liftDeleteVertexIdeal_def, genBinomEdgeIdeal_eq_span, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i₁, i₂, u₁, u₂, hi, hadj, rfl⟩, rfl⟩
    refine ⟨i₁, i₂, u₁.1, u₂.1, hi, u₁.2, u₂.2, deleteVertex_adj.mp hadj, ?_⟩
    change MvPolynomial.rename (Prod.map id Subtype.val) _ = _
    simp
  · rintro ⟨i₁, i₂, u₁, u₂, hi, hu₁, hu₂, hadj, rfl⟩
    refine ⟨minor2 K i₁ i₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩,
      ⟨i₁, i₂, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hi, deleteVertex_adj.mpr hadj, rfl⟩, ?_⟩
    change MvPolynomial.rename (Prod.map id Subtype.val) _ = _
    simp

/-- Every `2`-minor on an edge of `G` avoiding `v` belongs to `liftDeleteVertexIdeal K m G v`. -/
theorem minor2_mem_liftDeleteVertexIdeal {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {G : SimpleGraph V} {v : V} (i₁ i₂ : Fin m) {u₁ u₂ : V} (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v)
    (hadj : G.Adj u₁ u₂) :
    minor2 K i₁ i₂ u₁ u₂ ∈ liftDeleteVertexIdeal K m G v := by
  rcases eq_or_ne i₁ i₂ with rfl | hi
  · simp
  · rw [liftDeleteVertexIdeal_eq_span]
    exact Ideal.subset_span ⟨i₁, i₂, u₁, u₂, hi, hu₁, hu₂, hadj, rfl⟩

/-- Homogeneity of `liftDeleteVertexIdeal K m G v` under the standard total-degree grading. -/
theorem isHomogeneous_liftDeleteVertexIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    (liftDeleteVertexIdeal K m G v).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin m × V) K) := by
  rw [liftDeleteVertexIdeal_eq_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i₁, i₂, u₁, u₂, _, _, _, _, rfl⟩
  exact ⟨2, isHomogeneous_minor2 K i₁ i₂ u₁ u₂⟩

/-- `liftDeleteVertexIdeal K m G v` is contained in `genBinomEdgeIdeal K m G`. -/
theorem liftDeleteVertexIdeal_le_genBinomEdgeIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    liftDeleteVertexIdeal K m G v ≤ genBinomEdgeIdeal K m G := by
  rw [liftDeleteVertexIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨i₁, i₂, u₁, u₂, _, _, _, hadj, rfl⟩
  exact minor2_mem_genBinomEdgeIdeal i₁ i₂ hadj

/-- Monotonicity of `liftDeleteVertexIdeal` with respect to subgraph inclusion. -/
theorem liftDeleteVertexIdeal_mono (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    liftDeleteVertexIdeal K m G v ≤ liftDeleteVertexIdeal K m H v :=
  Ideal.map_mono (genBinomEdgeIdeal_mono K m (deleteVertex_mono h v))

/-- Modulo `varIdeal K m {v}`, `genBinomEdgeIdeal K m G` coincides with
`liftDeleteVertexIdeal K m G v`. -/
theorem varIdeal_singleton_sup_genBinomEdgeIdeal_eq (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    varIdeal K m {v} ⊔ genBinomEdgeIdeal K m G =
      varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v := by
  refine le_antisymm (sup_le le_sup_left ?_)
    (sup_le_sup_left (liftDeleteVertexIdeal_le_genBinomEdgeIdeal K m G v) _)
  rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨i₁, i₂, u₁, u₂, _, hadj, rfl⟩
  rcases eq_or_ne u₁ v with rfl | hu₁
  · refine Ideal.mem_sup_left ?_
    rw [minor2_def]
    exact sub_mem (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ rfl))
      (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ rfl))
  · rcases eq_or_ne u₂ v with rfl | hu₂
    · refine Ideal.mem_sup_left ?_
      rw [minor2_def]
      exact sub_mem (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ rfl))
        (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ rfl))
    · exact Ideal.mem_sup_right (minor2_mem_liftDeleteVertexIdeal i₁ i₂ hu₁ hu₂ hadj)

/-- The sum of the two ideals in Kumar's vertex-completion decomposition equals
`varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m (cliqueCompletion G v) v`. -/
theorem cliqueCompletion_sup_varIdeal_sup_liftDeleteVertexIdeal
    (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (G : SimpleGraph V) (v : V) :
    genBinomEdgeIdeal K m (cliqueCompletion G v) ⊔
        (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) =
      varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m (cliqueCompletion G v) v := by
  have hle : liftDeleteVertexIdeal K m G v ≤ genBinomEdgeIdeal K m (cliqueCompletion G v) :=
    (liftDeleteVertexIdeal_le_genBinomEdgeIdeal K m G v).trans
      (genBinomEdgeIdeal_mono K m (le_cliqueCompletion G v))
  calc genBinomEdgeIdeal K m (cliqueCompletion G v) ⊔
        (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v)
      = varIdeal K m {v} ⊔
          (genBinomEdgeIdeal K m (cliqueCompletion G v) ⊔ liftDeleteVertexIdeal K m G v) := by
        ac_rfl
    _ = varIdeal K m {v} ⊔ genBinomEdgeIdeal K m (cliqueCompletion G v) := by
        rw [sup_eq_left.mpr hle]
    _ = varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m (cliqueCompletion G v) v :=
        varIdeal_singleton_sup_genBinomEdgeIdeal_eq K m (cliqueCompletion G v) v

private lemma X_mul_minor2_mem_genBinomEdgeIdeal_of_cliqueCompletion {K : Type*} [CommRing K]
    {m : ℕ} {V : Type*} {G : SimpleGraph V} {v : V} (k i j : Fin m) {u w : V}
    (hadj : (cliqueCompletion G v).Adj u w) :
    MvPolynomial.X (k, v) * minor2 K i j u w ∈ genBinomEdgeIdeal K m G := by
  rcases cliqueCompletion_adj.mp hadj with hG | ⟨hne, hu, hw⟩
  · exact Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal i j hG)
  · rcases Set.mem_insert_iff.mp hu with rfl | huv
    · rcases Set.mem_insert_iff.mp hw with rfl | hvw
      · exact (hne rfl).elim
      · exact Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal i j hvw)
    · rcases Set.mem_insert_iff.mp hw with rfl | hvw
      · exact Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal i j huv.symm)
      · have hid : MvPolynomial.X (k, v) * minor2 K i j u w =
            MvPolynomial.X (j, w) * minor2 K i k u v +
              MvPolynomial.X (k, u) * minor2 K i j v w -
              MvPolynomial.X (i, w) * minor2 K j k u v := by
          simp only [minor2_def]; ring
        rw [hid]
        exact sub_mem
          (add_mem (Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal i k huv.symm))
            (Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal i j hvw)))
          (Ideal.mul_mem_left _ _ (minor2_mem_genBinomEdgeIdeal j k huv.symm))

private lemma varIdeal_singleton_mul_cliqueCompletion_le (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (G : SimpleGraph V) (v : V) :
    varIdeal K m {v} * genBinomEdgeIdeal K m (cliqueCompletion G v) ≤ genBinomEdgeIdeal K m G := by
  rw [varIdeal_def, genBinomEdgeIdeal_eq_span, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨k, _, rfl, rfl⟩, _, ⟨i, j, u, w, _, hadj, rfl⟩, rfl⟩
  exact X_mul_minor2_mem_genBinomEdgeIdeal_of_cliqueCompletion k i j hadj

/-- **Kumar's vertex-completion decomposition.** Over any commutative ring `K`, for any graph `G`
and any vertex `v`, the generalized binomial edge ideal $J_{m, G}$ splits as the intersection of
$J_{m, G_v}$ with $\langle x_{iv} : i \in \mathrm{Fin}\ m \rangle + J_{m, G \setminus v}$. -/
theorem genBinomEdgeIdeal_eq_inf_cliqueCompletion (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) :
    genBinomEdgeIdeal K m G =
      genBinomEdgeIdeal K m (cliqueCompletion G v) ⊓
        (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) := by
  refine le_antisymm (le_inf (genBinomEdgeIdeal_mono K m (le_cliqueCompletion G v)) ?_) ?_
  · rw [← varIdeal_singleton_sup_genBinomEdgeIdeal_eq]
    exact le_sup_right
  · let π : MvPolynomial (Fin m × V) K →ₐ[K] MvPolynomial (Fin m × V) K :=
      (liftVarsAlgHom K m (· = v)).comp (restrictVarsAlgHom K m (· = v))
    have hset : {x : V | x = v} = {v} := Set.ext fun _ ↦ Set.mem_singleton_iff.symm
    have hπ_sub (a : MvPolynomial (Fin m × V) K) : a - π a ∈ varIdeal K m {v} :=
      hset ▸ sub_liftVars_restrictVars_mem_varIdeal (P := (· = v)) a
    have hπX_eq (r : Fin m) : π (MvPolynomial.X (r, v)) = 0 := by
      change liftVarsAlgHom K m (· = v)
        (restrictVarsAlgHom K m (· = v) (MvPolynomial.X (r, v))) = 0
      rw [restrictVarsAlgHom_X_of_prop (P := (· = v)) r rfl, map_zero]
    have hπX_ne (r : Fin m) {u : V} (hu : u ≠ v) :
        π (MvPolynomial.X (r, u)) = MvPolynomial.X (r, u) := by
      change liftVarsAlgHom K m (· = v)
        (restrictVarsAlgHom K m (· = v) (MvPolynomial.X (r, u))) = _
      rw [restrictVarsAlgHom_X_of_not (P := (· = v)) r hu]
      simp [liftVarsAlgHom]
    have hπ_minor {i j : Fin m} {x y : V} (hadj : (cliqueCompletion G v).Adj x y) :
        minor2 K i j x y - π (minor2 K i j x y) ∈ genBinomEdgeIdeal K m G := by
      by_cases hxv : x = v
      · have hG : G.Adj x y := by
          rw [hxv] at hadj ⊢
          have hy : y ∈ (cliqueCompletion G v).neighborSet v := hadj
          rwa [neighborSet_cliqueCompletion_self] at hy
        have h0 : π (minor2 K i j x y) = 0 := by
          rw [hxv, minor2_def, map_sub, map_mul, map_mul, hπX_eq, hπX_eq, zero_mul, mul_zero,
            sub_self]
        rw [h0, sub_zero]
        exact minor2_mem_genBinomEdgeIdeal i j hG
      · by_cases hyv : y = v
        · have hG : G.Adj x y := by
            rw [hyv] at hadj ⊢
            have hx : x ∈ (cliqueCompletion G v).neighborSet v := hadj.symm
            rw [neighborSet_cliqueCompletion_self] at hx
            exact hx.symm
          have h0 : π (minor2 K i j x y) = 0 := by
            rw [hyv, minor2_def, map_sub, map_mul, map_mul, hπX_eq, hπX_eq, mul_zero, zero_mul,
              sub_self]
          rw [h0, sub_zero]
          exact minor2_mem_genBinomEdgeIdeal i j hG
        · have hfix : π (minor2 K i j x y) = minor2 K i j x y := by
            rw [minor2_def, map_sub, map_mul, map_mul, hπX_ne i hxv, hπX_ne j hyv,
              hπX_ne i hyv, hπX_ne j hxv]
          rw [hfix, sub_self]
          exact Ideal.zero_mem _
    have hπ_completion {h : MvPolynomial (Fin m × V) K}
        (hh : h ∈ genBinomEdgeIdeal K m (cliqueCompletion G v)) :
        h - π h ∈ genBinomEdgeIdeal K m G := by
      rw [genBinomEdgeIdeal_eq_span] at hh
      refine (Submodule.span_induction (p := fun h _ ↦
        h ∈ genBinomEdgeIdeal K m (cliqueCompletion G v) ∧
          h - π h ∈ genBinomEdgeIdeal K m G)
        (fun g hg ↦ ?_) ⟨Ideal.zero_mem _, by simp⟩
        (fun x y _ _ hx hy ↦ ⟨add_mem hx.1 hy.1, ?_⟩)
        (fun a x _ hx ↦ ⟨Ideal.mul_mem_left _ a hx.1, ?_⟩) hh).2
      · rcases hg with ⟨i, j, x, y, _, hadj, rfl⟩
        exact ⟨minor2_mem_genBinomEdgeIdeal i j hadj, hπ_minor hadj⟩
      · convert add_mem hx.2 hy.2 using 1
        simp only [map_add]; ring
      · have hsplit : a • x - π (a • x) = (a - π a) * x + π a * (x - π x) := by
          simp only [smul_eq_mul, map_mul]; ring
        rw [hsplit]
        exact add_mem
          (varIdeal_singleton_mul_cliqueCompletion_le K m G v
            (Ideal.mul_mem_mul (hπ_sub a) hx.1))
          (Ideal.mul_mem_left _ (π a) hx.2)
    have hπ_sup : varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v ≤
        (genBinomEdgeIdeal K m G).comap π.toRingHom := by
      refine sup_le ?_ ?_
      · rw [varIdeal_def, Ideal.span_le]
        rintro _ ⟨i, u, hu, rfl⟩
        rw [Set.mem_singleton_iff] at hu
        change π (MvPolynomial.X (i, u)) ∈ genBinomEdgeIdeal K m G
        rw [hu, hπX_eq]
        exact Ideal.zero_mem _
      · rw [liftDeleteVertexIdeal_eq_span, Ideal.span_le]
        rintro _ ⟨i₁, i₂, u₁, u₂, _, hu₁, hu₂, hadj, rfl⟩
        change π (minor2 K i₁ i₂ u₁ u₂) ∈ genBinomEdgeIdeal K m G
        have hfix : π (minor2 K i₁ i₂ u₁ u₂) = minor2 K i₁ i₂ u₁ u₂ := by
          rw [minor2_def, map_sub, map_mul, map_mul, hπX_ne i₁ hu₁, hπX_ne i₂ hu₂,
            hπX_ne i₁ hu₂, hπX_ne i₂ hu₁]
        rw [hfix]
        exact minor2_mem_genBinomEdgeIdeal i₁ i₂ hadj
    rintro f ⟨hf₁, hf₂⟩
    have hf_sub : f - π f ∈ genBinomEdgeIdeal K m G := hπ_completion hf₁
    have hf_π : π f ∈ genBinomEdgeIdeal K m G := Ideal.mem_comap.mp (hπ_sup hf₂)
    rw [← sub_add_cancel f (π f)]
    exact add_mem hf_sub hf_π

/-- When `v` is not an internal vertex (`v ∉ iv G`), `cliqueCompletion G v = G`. -/
theorem cliqueCompletion_eq_self_of_notMem_iv {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : v ∉ iv G) : cliqueCompletion G v = G := by
  rw [mem_iv_iff_not_isClique_closedNeighbor, not_not] at hv
  exact cliqueCompletion_eq_self_iff.mpr hv

private lemma minor2_notMem_genBinomEdgeIdeal_of_not_adj {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {V : Type*} {G : SimpleGraph V} {i₁ i₂ : Fin m} {u w : V} (hi : i₁ ≠ i₂)
    (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    minor2 K i₁ i₂ u w ∉ genBinomEdgeIdeal K m G := by
  classical
  let ev : MvPolynomial (Fin m × V) K →ₐ[K] K :=
    MvPolynomial.aeval fun p : Fin m × V ↦
      if p = (i₁, u) ∨ p = (i₂, w) then 1 else 0
  have hker : genBinomEdgeIdeal K m G ≤ RingHom.ker ev.toRingHom := by
    rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨a, b, x, y, _, hadj, rfl⟩
    change ev (minor2 K a b x y) = 0
    have hprod {r s : Fin m} {z₁ z₂ : V} (hz : G.Adj z₁ z₂) :
        ev (MvPolynomial.X (r, z₁)) * ev (MvPolynomial.X (s, z₂)) = 0 := by
      simp only [ev, MvPolynomial.aeval_X]
      split_ifs with h₁ h₂
      · rcases h₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (hz.ne rfl).elim
        · exact (hnadj hz).elim
        · exact (hnadj hz.symm).elim
        · exact (hz.ne rfl).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [minor2_def, map_sub, map_mul, map_mul, hprod hadj, hprod hadj.symm, sub_self]
  intro hmem
  have h0 : ev (minor2 K i₁ i₂ u w) = 0 := hker hmem
  have h1 : ev (minor2 K i₁ i₂ u w) = 1 := by
    simp [ev, minor2_def, hi, hi.symm, huw, huw.symm]
  exact one_ne_zero (h1.symm.trans h0)

private lemma X_notMem_genBinomEdgeIdeal {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ}
    {V : Type*} (G : SimpleGraph V) (i : Fin m) (v : V) :
    MvPolynomial.X (i, v) ∉ genBinomEdgeIdeal K m G := by
  classical
  let ev : MvPolynomial (Fin m × V) K →ₐ[K] K :=
    MvPolynomial.aeval fun p : Fin m × V ↦ if p = (i, v) then 1 else 0
  have hker : genBinomEdgeIdeal K m G ≤ RingHom.ker ev.toRingHom := by
    rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨a, b, x, y, _, hadj, rfl⟩
    change ev (minor2 K a b x y) = 0
    have hprod (r s : Fin m) {z₁ z₂ : V} (hz : z₁ ≠ z₂) :
        ev (MvPolynomial.X (r, z₁)) * ev (MvPolynomial.X (s, z₂)) = 0 := by
      simp only [ev, MvPolynomial.aeval_X]
      split_ifs with h₁ h₂
      · exact (hz ((Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm)).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [minor2_def, map_sub, map_mul, map_mul, hprod a b hadj.ne, hprod a b hadj.ne.symm, sub_self]
  intro hmem
  have h0 : ev (MvPolynomial.X (i, v)) = 0 := hker hmem
  simp only [ev, MvPolynomial.aeval_X, ite_true] at h0
  exact one_ne_zero h0

/-- Over a nontrivial commutative ring with `2 ≤ m`, `genBinomEdgeIdeal K m G` is strictly
contained in `genBinomEdgeIdeal K m (cliqueCompletion G v)` if and only if `v ∈ iv G`. -/
theorem genBinomEdgeIdeal_lt_cliqueCompletion_iff_mem_iv (K : Type*) [CommRing K] [Nontrivial K]
    {m : ℕ} (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    genBinomEdgeIdeal K m G < genBinomEdgeIdeal K m (cliqueCompletion G v) ↔ v ∈ iv G := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦
      hlt.ne (by rw [cliqueCompletion_eq_self_of_notMem_iv hnot]),
    fun hv ↦ lt_of_le_of_ne (genBinomEdgeIdeal_mono K m (le_cliqueCompletion G v)) fun hEq ↦ ?_⟩
  rw [mem_iv_iff_not_isClique_closedNeighbor, SimpleGraph.isClique_iff, Set.Pairwise] at hv
  push Not at hv
  obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hv
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hmem : minor2 K i₀ i₁ u w ∈ genBinomEdgeIdeal K m (cliqueCompletion G v) :=
    minor2_mem_genBinomEdgeIdeal i₀ i₁ (cliqueCompletion_adj.mpr (Or.inr ⟨huw, hu, hw⟩))
  exact minor2_notMem_genBinomEdgeIdeal_of_not_adj hi huw hnadj (hEq ▸ hmem)

/-- **Kumar's decomposition at an internal vertex.** For `v ∈ iv G` (with `[Nontrivial K]` and
`2 ≤ m`), `genBinomEdgeIdeal K m G` is the strictly irredundant intersection of
`genBinomEdgeIdeal K m (cliqueCompletion G v)` and
`varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v`. -/
theorem genBinomEdgeIdeal_eq_inf_and_lt_of_mem_iv (K : Type*) [CommRing K] [Nontrivial K]
    {m : ℕ} (hm : 2 ≤ m) {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} (hv : v ∈ iv G) :
    genBinomEdgeIdeal K m G =
        genBinomEdgeIdeal K m (cliqueCompletion G v) ⊓
          (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) ∧
      genBinomEdgeIdeal K m G < genBinomEdgeIdeal K m (cliqueCompletion G v) ∧
      genBinomEdgeIdeal K m G < varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v := by
  refine ⟨genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v,
    (genBinomEdgeIdeal_lt_cliqueCompletion_iff_mem_iv K hm G v).mpr hv, ?_⟩
  have hle : genBinomEdgeIdeal K m G ≤ varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v := by
    rw [← varIdeal_singleton_sup_genBinomEdgeIdeal_eq]
    exact le_sup_right
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  let i₀ : Fin m := ⟨0, by omega⟩
  have hx : MvPolynomial.X (i₀, v) ∈ varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v :=
    Ideal.mem_sup_left (X_mem_varIdeal i₀ rfl)
  exact X_notMem_genBinomEdgeIdeal G i₀ v (hEq ▸ hx)

end LiftDeleteAndKumar

/-! ### Primality of the cut-set candidate ideals `primeIdealCut` -/

section Primality

private noncomputable def cutSegreExponent (m : ℕ) {V : Type*} (G : SimpleGraph V) (T : Set V)
    (p : Fin m × {u : V // u ∉ T}) :
    ((Fin m × (deleteVertices G T).ConnectedComponent) ⊕ {u : V // u ∉ T}) →₀ ℕ :=
  Finsupp.single (Sum.inl (p.1, (deleteVertices G T).connectedComponentMk p.2)) 1 +
    Finsupp.single (Sum.inr p.2) 1

private noncomputable def cutSegreAlgHom (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (T : Set V) :
    MvPolynomial (Fin m × {u : V // u ∉ T}) K →ₐ[K]
      MvPolynomial ((Fin m × (deleteVertices G T).ConnectedComponent) ⊕ {u : V // u ∉ T}) K :=
  MvPolynomial.aeval fun p ↦ MvPolynomial.monomial (cutSegreExponent m G T p) 1

private lemma linearCombination_cutSegreExponent_inl {m : ℕ} {V : Type*} {G : SimpleGraph V}
    {T : Set V} [DecidableEq (deleteVertices G T).ConnectedComponent]
    (α : (Fin m × {u : V // u ∉ T}) →₀ ℕ) (i : Fin m)
    (C : (deleteVertices G T).ConnectedComponent) :
    (Finsupp.linearCombination ℕ (cutSegreExponent m G T) α) (Sum.inl (i, C)) =
      α.sum fun p n ↦
        if p.1 = i ∧ (deleteVertices G T).connectedComponentMk p.2 = C then n else 0 := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  simp only [cutSegreExponent, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
    ite_false, add_zero]

private lemma linearCombination_cutSegreExponent_inr {m : ℕ} {V : Type*} {G : SimpleGraph V}
    {T : Set V} [DecidableEq {x : V // x ∉ T}] (α : (Fin m × {u : V // u ∉ T}) →₀ ℕ)
    (u : {x : V // x ∉ T}) :
    (Finsupp.linearCombination ℕ (cutSegreExponent m G T) α) (Sum.inr u) =
      α.sum fun p n ↦ if p.2 = u then n else 0 := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  simp only [cutSegreExponent, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add, Sum.inr.injEq]

private lemma prod_sub_prod_mem_ideal {R ι : Type*} [CommRing R] (I : Ideal R) (s : Finset ι)
    (f g : ι → R) (h : ∀ c ∈ s, f c - g c ∈ I) :
    (∏ c ∈ s, f c) - (∏ c ∈ s, g c) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit :
        f a * (∏ c ∈ s, f c) - g a * (∏ c ∈ s, g c) =
          (f a - g a) * (∏ c ∈ s, f c) + g a * ((∏ c ∈ s, f c) - (∏ c ∈ s, g c)) := by ring
    rw [hsplit]
    exact add_mem (Ideal.mul_mem_right _ _ (h a (Finset.mem_insert_self a s)))
      (Ideal.mul_mem_left _ _ (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc)))

private lemma monomial_finset_sum_one {K ι σ : Type*} [CommRing K] (s : Finset ι)
    (g : ι → (σ →₀ ℕ)) :
    (MvPolynomial.monomial (∑ c ∈ s, g c) 1 : MvPolynomial σ K) =
      ∏ c ∈ s, MvPolynomial.monomial (g c) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hcs ih =>
    rw [Finset.sum_insert hcs, Finset.prod_insert hcs, ← ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma finsupp_finset_sum_apply {ι σ : Type*} (s : Finset ι) (g : ι → (σ →₀ ℕ)) (x : σ) :
    (∑ c ∈ s, g c) x = ∑ c ∈ s, g c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hcs ih => rw [Finset.sum_insert hcs, Finset.sum_insert hcs, Finsupp.add_apply, ih]

private lemma ker_cutSegreAlgHom_eq_iSup_connectedComponent (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (G : SimpleGraph V) (T : Set V) :
    RingHom.ker (cutSegreAlgHom K m G T).toRingHom =
      ⨆ C : (deleteVertices G T).ConnectedComponent,
        (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)).map
          (MvPolynomial.rename (Prod.map id (Subtype.val : C → {u : V // u ∉ T}))).toRingHom := by
  classical
  let H := deleteVertices G T
  let L : Ideal (MvPolynomial (Fin m × {u : V // u ∉ T}) K) :=
    ⨆ C : H.ConnectedComponent,
      (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)).map
        (MvPolynomial.rename (Prod.map id (Subtype.val : C → {u : V // u ∉ T}))).toRingHom
  refine le_antisymm ?_ (iSup_le fun C ↦ ?_)
  · have hker : RingHom.ker (cutSegreAlgHom K m G T).toRingHom =
        TauCeti.toricIdeal K (cutSegreExponent m G T) :=
      (TauCeti.toricIdeal_eq_ker_aeval_monomial K (cutSegreExponent m G T)).symm
    rw [hker, TauCeti.toricIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨α, β, hαβ, rfl⟩
    let fC (C : H.ConnectedComponent) : Fin m × C → Fin m × {u : V // u ∉ T} :=
      Prod.map id Subtype.val
    have hfC_inj (C : H.ConnectedComponent) : Function.Injective (fC C) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
    let restrictComp (C : H.ConnectedComponent) (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ) :
        (Fin m × C) →₀ ℕ :=
      Finsupp.comapDomain (fC C) γ (hfC_inj C).injOn
    let S : Finset H.ConnectedComponent :=
      (α.support ∪ β.support).image fun p ↦ H.connectedComponentMk p.2
    have hsum_comp (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ)
        (hsupp : γ.support ⊆ α.support ∪ β.support) :
        ∑ C ∈ S, (restrictComp C γ).mapDomain (fC C) = γ := by
      ext ⟨i, u⟩
      rw [finsupp_finset_sum_apply]
      let C₀ : H.ConnectedComponent := H.connectedComponentMk u
      have hterm (C : H.ConnectedComponent) :
          (restrictComp C γ).mapDomain (fC C) (i, u) = if C = C₀ then γ (i, u) else 0 := by
        split_ifs with hCC
        · have huC : u ∈ C := hCC.symm
          change (restrictComp C γ).mapDomain (fC C) (fC C (i, ⟨u, huC⟩)) = γ (i, u)
          rw [Finsupp.mapDomain_apply_of_injective (hfC_inj C), Finsupp.comapDomain_apply]
          rfl
        · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
          rintro ⟨⟨_, x⟩, hEq⟩
          have hx : x.1 = u := (Prod.mk.inj hEq).2
          have hxC : H.connectedComponentMk x.1 = C := x.2
          exact hCC (hxC.symm.trans (congrArg H.connectedComponentMk hx))
      simp_rw [hterm, Finset.sum_ite_eq' S C₀]
      split_ifs with hC₀
      · rfl
      · symm
        by_contra hne
        exact hC₀ (Finset.mem_image_of_mem _ (hsupp (Finsupp.mem_support_iff.mpr hne)))
    have hmon_prod (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ)
        (hsupp : γ.support ⊆ α.support ∪ β.support) :
        (MvPolynomial.monomial γ 1 : MvPolynomial (Fin m × {u : V // u ∉ T}) K) =
          ∏ C ∈ S, MvPolynomial.rename (fC C) (MvPolynomial.monomial (restrictComp C γ) 1) := by
      have hprod :
          (∏ C ∈ S, MvPolynomial.rename (fC C)
              (MvPolynomial.monomial (restrictComp C γ) (1 : K))) =
            ∏ C ∈ S, MvPolynomial.monomial ((restrictComp C γ).mapDomain (fC C)) 1 := by
        refine Finset.prod_congr rfl fun C _ ↦ ?_
        rw [MvPolynomial.rename_monomial]
      rw [hprod, ← monomial_finset_sum_one, hsum_comp γ hsupp]
    rw [hmon_prod α Finset.subset_union_left, hmon_prod β Finset.subset_union_right]
    refine prod_sub_prod_mem_ideal L S _ _ fun C _ ↦ ?_
    rw [← map_sub]
    refine Ideal.mem_iSup_of_mem C
      (Ideal.mem_map_of_mem (MvPolynomial.rename (fC C)).toRingHom ?_)
    rw [genBinomEdgeIdeal_top_eq_determinantalIdeal,
      ← MvPolynomial.toricIdeal_segreExponent_eq_determinantalIdeal]
    refine TauCeti.monomial_sub_monomial_mem_toricIdeal ?_
    rw [MvPolynomial.linearCombination_segreExponent_eq_iff]
    have hsupp_eq (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ) :
        ((restrictComp C γ).support.map ⟨fC C, hfC_inj C⟩) =
          γ.support.filter fun p ↦ H.connectedComponentMk p.2 = C := by
      ext ⟨j, u⟩
      simp only [Finset.mem_map, Finsupp.mem_support_iff, Finset.mem_filter]
      refine ⟨?_, fun ⟨hγ, huC⟩ ↦ ⟨(j, ⟨u, huC⟩), hγ, rfl⟩⟩
      rintro ⟨⟨_, x⟩, hx, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hx, x.2⟩
    have hsum_row (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ) (i : Fin m) :
        ((restrictComp C γ).sum fun q n ↦ if q.1 = i then n else 0) =
          (Finsupp.linearCombination ℕ (cutSegreExponent m G T) γ) (Sum.inl (i, C)) := by
      rw [linearCombination_cutSegreExponent_inl, Finsupp.sum, Finsupp.sum]
      have hmap :
          (∑ q ∈ (restrictComp C γ).support, if q.1 = i then restrictComp C γ q else 0) =
            ∑ p ∈ (restrictComp C γ).support.map ⟨fC C, hfC_inj C⟩,
              if p.1 = i ∧ H.connectedComponentMk p.2 = C then γ p else 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun ⟨j, x⟩ _ ↦ ?_
        have hxC : H.connectedComponentMk x.1 = C := x.2
        simp [fC, restrictComp, hxC]
      rw [hmap, hsupp_eq γ]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      rw [Finset.mem_filter, not_and] at hnot
      split_ifs with h
      · exact (hnot hp h.2).elim
      · rfl
    have hsum_col (γ : (Fin m × {u : V // u ∉ T}) →₀ ℕ) (x : C) :
        ((restrictComp C γ).sum fun q n ↦ if q.2 = x then n else 0) =
          (Finsupp.linearCombination ℕ (cutSegreExponent m G T) γ) (Sum.inr x.1) := by
      rw [linearCombination_cutSegreExponent_inr, Finsupp.sum, Finsupp.sum]
      have hmap :
          (∑ q ∈ (restrictComp C γ).support, if q.2 = x then restrictComp C γ q else 0) =
            ∑ p ∈ (restrictComp C γ).support.map ⟨fC C, hfC_inj C⟩,
              if p.2 = x.1 then γ p else 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun ⟨j, y⟩ _ ↦ ?_
        by_cases hyx : y = x
        · subst hyx; simp [fC, restrictComp]
        · have hyx' : y.1 ≠ x.1 := fun h ↦ hyx (Subtype.ext h)
          change (if y = x then γ (j, y.1) else 0) = if y.1 = x.1 then γ (j, y.1) else 0
          simp [hyx, hyx']
      rw [hmap, hsupp_eq γ]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      rw [Finset.mem_filter, not_and] at hnot
      split_ifs with hpx
      · have hxC : H.connectedComponentMk x.1 = C := x.2
        exact (hnot hp (hpx.symm ▸ hxC)).elim
      · rfl
    exact ⟨fun i ↦ by rw [hsum_row α i, hsum_row β i, hαβ],
      fun x ↦ by rw [hsum_col α x, hsum_col β x, hαβ]⟩
  · rw [Ideal.map_le_iff_le_comap, genBinomEdgeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i₁, i₂, x, y, _, _, rfl⟩
    change cutSegreAlgHom K m G T
      (MvPolynomial.rename (Prod.map id (Subtype.val : C → {u : V // u ∉ T}))
        (minor2 K i₁ i₂ x y)) = 0
    have hxC : (deleteVertices G T).connectedComponentMk x.1 = C := x.2
    have hyC : (deleteVertices G T).connectedComponentMk y.1 = C := y.2
    have hmon (i : Fin m) (z : C) (hz : (deleteVertices G T).connectedComponentMk z.1 = C) :
        cutSegreAlgHom K m G T (MvPolynomial.X (i, z.1)) =
          MvPolynomial.X (Sum.inl (i, C)) * MvPolynomial.X (Sum.inr z.1) := by
      rw [cutSegreAlgHom, MvPolynomial.aeval_X, cutSegreExponent, hz,
        MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [rename_minor2, id_eq]
    rw [minor2_def, map_sub, map_mul, map_mul,
      hmon i₁ x hxC, hmon i₂ y hyC, hmon i₁ y hyC, hmon i₂ x hxC]
    ring

/-- Over any integral domain `K`, every cut-set candidate ideal `primeIdealCut K m G T` is a prime
ideal of `MvPolynomial (Fin m × V) K`. -/
theorem isPrime_primeIdealCut (K : Type*) [CommRing K] [IsDomain K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (T : Set V) :
    (primeIdealCut K m G T).IsPrime := by
  let φ := (cutSegreAlgHom K m G T).comp (restrictVarsAlgHom K m (· ∈ T))
  have hker : RingHom.ker φ.toRingHom = primeIdealCut K m G T := by
    have hcomap : RingHom.ker φ.toRingHom =
        (RingHom.ker (cutSegreAlgHom K m G T).toRingHom).comap
          (restrictVarsAlgHom K m (· ∈ T)).toRingHom := by
      ext f; rfl
    rw [hcomap, comap_restrictVarsAlgHom_eq_varIdeal_sup_map,
      ker_cutSegreAlgHom_eq_iSup_connectedComponent, Ideal.map_iSup,
      primeIdealCut_eq_varIdeal_sup_iSup_connectedComponent]
    congr 2
    ext C : 1
    rw [Ideal.map_map]
    have hhom :
        (liftVarsAlgHom K m (· ∈ T)).toRingHom.comp
            (MvPolynomial.rename (Prod.map id (Subtype.val : C → {u : V // u ∉ T}))).toRingHom =
          (MvPolynomial.rename (Prod.map id fun u : C ↦ u.1.1)).toRingHom := by
      refine RingHom.ext fun f ↦ ?_
      change MvPolynomial.rename (Prod.map id Subtype.val)
          (MvPolynomial.rename (Prod.map id (Subtype.val : C → {u : V // u ∉ T})) f) =
        MvPolynomial.rename (Prod.map id fun u : C ↦ u.1.1) f
      rw [MvPolynomial.rename_rename]
      rfl
    rw [hhom]
  exact hker ▸ RingHom.ker_isPrime φ.toRingHom

end Primality

/-! ### Behavior of `primeIdealCut` under subgraph inclusion, completion, and vertex deletion -/

section PrimeIdealCutStructure

/-- Monotonicity of `primeIdealCut` with respect to subgraph inclusion `G ≤ H`. -/
theorem primeIdealCut_mono (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    {G H : SimpleGraph V} (h : G ≤ H) (T : Set V) :
    primeIdealCut K m G T ≤ primeIdealCut K m H T := by
  rw [primeIdealCut_def, primeIdealCut_def]
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro _ ⟨i₁, i₂, u, w, hr, rfl⟩
  exact ⟨i₁, i₂, u, w, hr.mono (deleteVertices_mono h T), rfl⟩

/-- When `v ∉ T`, completing the closed neighborhood of `v` does not change `primeIdealCut`. -/
theorem primeIdealCut_cliqueCompletion_of_notMem (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) {v : V} {T : Set V} (hv : v ∉ T) :
    primeIdealCut K m (cliqueCompletion G v) T = primeIdealCut K m G T := by
  refine le_antisymm ?_ (primeIdealCut_mono K m (le_cliqueCompletion G v) T)
  rw [primeIdealCut_def, primeIdealCut_def]
  refine sup_le_sup_left (Ideal.span_le.mpr ?_) _
  rintro _ ⟨i₁, i₂, u, w, hr, rfl⟩
  refine Ideal.subset_span ⟨i₁, i₂, u, w, ?_, rfl⟩
  let vT : {x : V // x ∉ T} := ⟨v, hv⟩
  have hadj_reach {x y : {z : V // z ∉ T}}
      (hadj : (deleteVertices (cliqueCompletion G v) T).Adj x y) :
      (deleteVertices G T).Reachable x y := by
    rcases cliqueCompletion_adj.mp (deleteVertices_adj.mp hadj) with hG | ⟨_, hx, hy⟩
    · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr hG)
    · have hxv : (deleteVertices G T).Reachable x vT := by
        rcases Set.mem_insert_iff.mp hx with hEq | hvx
        · rw [show x = vT from Subtype.ext hEq]
        · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr hvx.symm)
      have hvy : (deleteVertices G T).Reachable vT y := by
        rcases Set.mem_insert_iff.mp hy with hEq | hvy
        · rw [show y = vT from Subtype.ext hEq]
        · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr hvy)
      exact hxv.trans hvy
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (hadj_reach h).trans ih

/-- For `v ∈ T`, `primeIdealCut K m G T` decomposes as `varIdeal K m {v}` plus the lifted
`primeIdealCut` of `Subtype.val ⁻¹' T` on `deleteVertex G v`. -/
theorem primeIdealCut_eq_varIdeal_singleton_sup_map_deleteVertex (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (G : SimpleGraph V) {T : Set V} {v : V} (hv : v ∈ T) :
    primeIdealCut K m G T =
      varIdeal K m {v} ⊔
        (primeIdealCut K m (deleteVertex G v) (Subtype.val ⁻¹' T)).map
          (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom := by
  let T' : Set {u : V // u ≠ v} := Subtype.val ⁻¹' T
  let ι : MvPolynomial (Fin m × {u : V // u ≠ v}) K →+* MvPolynomial (Fin m × V) K :=
    (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom
  have hvar : (varIdeal K m T').map ι = varIdeal K m (T \ {v}) := by
    rw [varIdeal_def, varIdeal_def, Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, u, hu, rfl⟩, rfl⟩
      refine ⟨i, u.1, ⟨hu, u.2⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id Subtype.val) _ = _; simp
    · rintro ⟨i, u, ⟨huT, huv⟩, rfl⟩
      refine ⟨MvPolynomial.X (i, ⟨u, huv⟩), ⟨i, ⟨u, huv⟩, huT, rfl⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id Subtype.val) _ = _; simp
  have hT_union : ({v} : Set V) ∪ (T \ {v}) = T := Set.insert_sdiff_self_of_mem hv
  let e : deleteVertices (deleteVertex G v) T' ≃g deleteVertices G T :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩,
      fun y ↦ ⟨⟨y.1, fun hEq ↦ y.2 (hEq ▸ hv)⟩, y.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun ⟨_, _⟩ ↦ rfl⟩, by simp⟩
  have hminors :
      (Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : {u : V // u ≠ v} // x ∉ T'}),
          (deleteVertices (deleteVertex G v) T').Reachable u w ∧
            p = minor2 K i₁ i₂ u.1 w.1}).map ι =
        Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : V // x ∉ T}),
          (deleteVertices G T).Reachable u w ∧ p = minor2 K i₁ i₂ u.1 w.1} := by
    rw [Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i₁, i₂, u, w, hr, rfl⟩, rfl⟩
      refine ⟨i₁, i₂, e u, e w, e.reachable_iff.mpr hr, ?_⟩
      change MvPolynomial.rename (Prod.map id Subtype.val) _ = _; simp [e]
    · rintro ⟨i₁, i₂, u, w, hr, rfl⟩
      refine ⟨minor2 K i₁ i₂ (e.symm u).1 (e.symm w).1,
        ⟨i₁, i₂, e.symm u, e.symm w, e.symm.reachable_iff.mpr hr, rfl⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id Subtype.val) _ = _; simp [e]
  rw [primeIdealCut_def, primeIdealCut_def, Ideal.map_sup, hvar, hminors, ← sup_assoc,
    ← varIdeal_union, hT_union]

/-- Decomposition of `primeIdealCut K m G (insert v (Subtype.val '' S))` along vertex deletion at
`v`. -/
theorem primeIdealCut_insert_image_val (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (v : V) (S : Set {u : V // u ≠ v}) :
    primeIdealCut K m G (insert v (Subtype.val '' S)) =
      varIdeal K m {v} ⊔
        (primeIdealCut K m (deleteVertex G v) S).map
          (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom := by
  rw [primeIdealCut_eq_varIdeal_singleton_sup_map_deleteVertex K m G (Set.mem_insert v _)]
  have hpre : (Subtype.val : {u : V // u ≠ v} → V) ⁻¹' insert v (Subtype.val '' S) = S := by
    ext u
    simp only [Set.mem_preimage, Set.mem_insert_iff, u.2, false_or, Set.mem_image]
    exact ⟨fun ⟨w, hw, hEq⟩ ↦ Subtype.val_injective hEq ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  rw [hpre]

end PrimeIdealCutStructure

/-! ### Rauh's minimal prime decomposition, radicality, and cut-set irredundancy -/

section RauhDecomposition

private lemma primeIdealCut_empty_le_of_forall_isClique (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} {G : SimpleGraph V} (hcl : ∀ v : V, G.IsClique (insert v (G.neighborSet v))) :
    primeIdealCut K m G ∅ ≤ genBinomEdgeIdeal K m G := by
  have htrans {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) : x = z ∨ G.Adj x z := by
    rcases eq_or_ne x z with rfl | hxz
    · exact Or.inl rfl
    · exact Or.inr (hcl y (Set.mem_insert_of_mem y hxy.symm)
        (Set.mem_insert_of_mem y hyz) hxz)
  have hreach {x y : V} (hr : G.Reachable x y) : x = y ∨ G.Adj x y := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Or.inl rfl
    | cons hadj _ ih =>
      rcases ih with rfl | hbc
      · exact Or.inr hadj
      · exact htrans hadj hbc
  rw [primeIdealCut_def, varIdeal_empty, bot_sup_eq, Ideal.span_le]
  rintro _ ⟨i₁, i₂, u, w, hr, rfl⟩
  have hrG : G.Reachable u.1 w.1 := hr.map ⟨Subtype.val, deleteVertices_adj.mp⟩
  rcases hreach hrG with hEq | hadj
  · rw [hEq, minor2_self_right]
    exact Ideal.zero_mem _
  · exact minor2_mem_genBinomEdgeIdeal i₁ i₂ hadj

private noncomputable def missingEdgePairs {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  have := Classical.decPred fun p : V × V ↦ G.Adj p.1 p.2
  Fintype.card V ^ 2 - (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card

private lemma genBinomEdgeIdeal_eq_iInf_aux (K : Type*) [CommRing K] (m : ℕ) :
    ∀ (N : ℕ) (M : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = N →
      missingEdgePairs G = M →
      genBinomEdgeIdeal K m G = ⨅ T : Finset V, primeIdealCut K m G (T : Set V) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ihM =>
      intro V _ G hN hM
      classical
      refine le_antisymm (le_iInf fun T ↦ genBinomEdgeIdeal_le_primeIdealCut K m G T) ?_
      by_cases hcl : ∀ v : V, G.IsClique (insert v (G.neighborSet v))
      · refine (iInf_le _ (∅ : Finset V)).trans ?_
        rw [Finset.coe_empty]
        exact primeIdealCut_empty_le_of_forall_isClique K m hcl
      · push Not at hcl
        obtain ⟨v, hv⟩ := hcl
        rw [SimpleGraph.isClique_iff, Set.Pairwise] at hv
        push Not at hv
        obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hv
        let Gv := cliqueCompletion G v
        let E (H : SimpleGraph V) : Finset (V × V) :=
          @Finset.filter (V × V) (fun p ↦ H.Adj p.1 p.2) (Classical.decPred _) Finset.univ
        have hmem_E {H : SimpleGraph V} {p : V × V} : p ∈ E H ↔ H.Adj p.1 p.2 := by
          simp only [E, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
        have hE_ssub : E G ⊂ E Gv := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨fun p hp ↦ hmem_E.mpr (le_cliqueCompletion G v (hmem_E.mp hp)), fun hEq ↦ hnadj ?_⟩
          have hmem : (u, w) ∈ E Gv :=
            hmem_E.mpr (cliqueCompletion_adj.mpr (Or.inr ⟨huw, hu, hw⟩))
          exact hmem_E.mp (hEq ▸ hmem)
        have hE_lt : (E G).card < (E Gv).card := Finset.card_lt_card hE_ssub
        have hE_le : (E Gv).card ≤ Fintype.card V ^ 2 := by
          calc (E Gv).card ≤ (Finset.univ : Finset (V × V)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = Fintype.card V ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
        have hM_lt : missingEdgePairs Gv < M := by
          rw [← hM]
          change Fintype.card V ^ 2 - (E Gv).card < Fintype.card V ^ 2 - (E G).card
          omega
        have ih_Gv : genBinomEdgeIdeal K m Gv =
            ⨅ T : Finset V, primeIdealCut K m Gv (T : Set V) :=
          ihM (missingEdgePairs Gv) hM_lt Gv hN rfl
        have hcard_del : Fintype.card {x : V // x ≠ v} < N := by
          rw [← hN]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨x, hxv⟩, rfl⟩; exact hxv rfl)
        have ih_del : genBinomEdgeIdeal K m (deleteVertex G v) =
            ⨅ S : Finset {x : V // x ≠ v},
              primeIdealCut K m (deleteVertex G v) (S : Set {x : V // x ≠ v}) :=
          ihN (Fintype.card {x : V // x ≠ v}) hcard_del _ (deleteVertex G v) rfl rfl
        rw [genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v]
        refine le_inf ?_ ?_
        · rw [ih_Gv]
          exact iInf_mono fun T ↦ primeIdealCut_mono K m (le_cliqueCompletion G v) T
        · have hset : {x : V | x = v} = {v} := Set.ext fun _ ↦ Set.mem_singleton_iff.symm
          have hlift : varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v =
              (genBinomEdgeIdeal K m (deleteVertex G v)).comap
                (restrictVarsAlgHom K m (· = v)).toRingHom := by
            rw [comap_restrictVarsAlgHom_eq_varIdeal_sup_map, hset, liftDeleteVertexIdeal_def]
            rfl
          rw [hlift, ih_del]
          have hcomap_iInf :
              (⨅ S : Finset {x : V // x ≠ v},
                primeIdealCut K m (deleteVertex G v) (S : Set {x : V // x ≠ v})).comap
                  (restrictVarsAlgHom K m (· = v)).toRingHom =
              ⨅ S : Finset {x : V // x ≠ v},
                (primeIdealCut K m (deleteVertex G v) (S : Set {x : V // x ≠ v})).comap
                  (restrictVarsAlgHom K m (· = v)).toRingHom := by
            ext f
            simp
          rw [hcomap_iInf]
          refine le_iInf fun S ↦ ?_
          rw [comap_restrictVarsAlgHom_eq_varIdeal_sup_map, hset]
          let T_S : Finset V := insert v (S.map ⟨Subtype.val, Subtype.val_injective⟩)
          have hcoe : (T_S : Set V) = insert v (Subtype.val '' (S : Set {x : V // x ≠ v})) := by
            simp [T_S]
          have heq_cut :
              varIdeal K m {v} ⊔
                (primeIdealCut K m (deleteVertex G v) (S : Set {x : V // x ≠ v})).map
                  (liftVarsAlgHom K m (· = v)).toRingHom =
              primeIdealCut K m G (T_S : Set V) := by
            rw [hcoe, primeIdealCut_insert_image_val]
            rfl
          rw [heq_cut]
          exact iInf_le _ T_S

/-- Over any commutative ring `K` and finite vertex type `V`, `genBinomEdgeIdeal K m G` equals the
intersection of `primeIdealCut K m G T` over all `T : Finset V`. -/
theorem genBinomEdgeIdeal_eq_iInf_primeIdealCut (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    genBinomEdgeIdeal K m G = ⨅ T : Finset V, primeIdealCut K m G (T : Set V) := by
  cases nonempty_fintype V
  exact genBinomEdgeIdeal_eq_iInf_aux K m (Fintype.card V) (missingEdgePairs G) G rfl rfl

private lemma reachable_deleteVertex_of_numComponents_le {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {x : W} (hle : numComponents (deleteVertex H x) ≤ numComponents H)
    {u w : {y : W // y ≠ x}} (hr : H.Reachable u.1 w.1) :
    (deleteVertex H x).Reachable u w := by
  classical
  by_cases hiso : ∃ z₀ : {y : W // y ≠ x}, H.Adj x z₀.1
  · obtain ⟨z₀, hz₀⟩ := hiso
    let Kgr := deleteVertex H x
    let Φ : Kgr.ConnectedComponent → H.ConnectedComponent :=
      Quot.lift (fun z : {y : W // y ≠ x} ↦ H.connectedComponentMk z.1) fun a b hab ↦
        SimpleGraph.ConnectedComponent.eq.mpr (hab.map ⟨Subtype.val, deleteVertex_adj.mp⟩)
    have hsurj : Function.Surjective Φ := by
      intro c
      refine c.ind fun y ↦ ?_
      rcases eq_or_ne y x with rfl | hyx
      · exact ⟨Kgr.connectedComponentMk z₀,
          SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hz₀.symm)⟩
      · exact ⟨Kgr.connectedComponentMk ⟨y, hyx⟩, rfl⟩
    let _ := Fintype.ofFinite Kgr.ConnectedComponent
    let _ := Fintype.ofFinite H.ConnectedComponent
    have hcard_le : Fintype.card Kgr.ConnectedComponent ≤ Fintype.card H.ConnectedComponent := by
      rwa [numComponents_eq_fintype_card Kgr, numComponents_eq_fintype_card H] at hle
    have hcard_eq : Fintype.card Kgr.ConnectedComponent = Fintype.card H.ConnectedComponent :=
      le_antisymm hcard_le (Fintype.card_le_of_surjective Φ hsurj)
    have hbij : Function.Bijective Φ :=
      (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hsurj, hcard_eq⟩
    have hΦ : Φ (Kgr.connectedComponentMk u) = Φ (Kgr.connectedComponentMk w) :=
      SimpleGraph.ConnectedComponent.eq.mpr hr
    exact SimpleGraph.ConnectedComponent.eq.mp (hbij.1 hΦ)
  · push Not at hiso
    have hwalk : ∀ {a b : W} (ha : a ≠ x) (hb : b ≠ x), H.Walk a b →
        (deleteVertex H x).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a y b hadj _ ih =>
        have hy : y ≠ x := fun hyx ↦ hiso ⟨a, ha⟩ (hyx ▸ hadj.symm)
        exact (SimpleGraph.Adj.reachable (deleteVertex_adj.mpr hadj)).trans (ih hy hb)
    obtain ⟨p⟩ := hr
    exact hwalk u.2 w.2 p

/-- If `x ∈ T` fails the cut-vertex condition (`compCount G T ≤ compCount G (T \ {x})`), then
`primeIdealCut K m G (T \ {x}) ≤ primeIdealCut K m G T`. -/
theorem primeIdealCut_diff_singleton_le_of_compCount_le (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) {T : Set V} {x : V} (hx : x ∈ T)
    (hle : compCount G T ≤ compCount G (T \ {x})) :
    primeIdealCut K m G (T \ {x}) ≤ primeIdealCut K m G T := by
  classical
  let H' := deleteVertices G (T \ {x})
  let x' : {y : V // y ∉ T \ {x}} := ⟨x, by simp⟩
  have hle_num : numComponents (deleteVertex H' x') ≤ numComponents H' := by
    rw [numComponents_iso (deleteVertexDeleteVerticesDiffIso G hx),
      ← compCount_eq_numComponents G T, ← compCount_eq_numComponents G (T \ {x})]
    exact hle
  rw [primeIdealCut_def, primeIdealCut_def]
  refine sup_le ((varIdeal_mono K m Set.sdiff_subset).trans le_sup_left) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i₁, i₂, u, w, hr, rfl⟩
  rcases eq_or_ne u.1 x with hux | hux
  · refine Ideal.mem_sup_left ?_
    rw [hux, minor2_def]
    exact sub_mem (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ hx))
      (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ hx))
  · rcases eq_or_ne w.1 x with hwx | hwx
    · refine Ideal.mem_sup_left ?_
      rw [hwx, minor2_def]
      exact sub_mem (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ hx))
        (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ hx))
    · have hu' : u ≠ x' := fun h ↦ hux (congrArg Subtype.val h)
      have hw' : w ≠ x' := fun h ↦ hwx (congrArg Subtype.val h)
      have hr_del : (deleteVertex H' x').Reachable ⟨u, hu'⟩ ⟨w, hw'⟩ :=
        reachable_deleteVertex_of_numComponents_le hle_num hr
      let toT (z : {z : {y : V // y ∉ T \ {x}} // z ≠ x'}) : {y : V // y ∉ T} :=
        ⟨z.1.1, fun hT ↦ z.1.2 ⟨hT, fun hEq ↦ z.2 (Subtype.ext hEq)⟩⟩
      let hhom : deleteVertex H' x' →g deleteVertices G T :=
        ⟨toT, by
          intro a b h
          have hg : G.Adj a.1.1 b.1.1 := deleteVertices_adj.mp (deleteVertex_adj.mp h)
          exact deleteVertices_adj.mpr hg⟩
      have hrT : (deleteVertices G T).Reachable (toT ⟨u, hu'⟩) (toT ⟨w, hw'⟩) :=
        hr_del.map hhom
      exact Ideal.mem_sup_right (Ideal.subset_span
        ⟨i₁, i₂, toT ⟨u, hu'⟩, toT ⟨w, hw'⟩, hrT, rfl⟩)

/-- Every vertex subset `T : Finset V` contains a cut set `T' ∈ cutSets G` with `T' ⊆ T` and
`primeIdealCut K m G T' ≤ primeIdealCut K m G T`. -/
theorem exists_subset_mem_cutSets_primeIdealCut_le (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    ∃ T' ∈ cutSets G,
      T' ⊆ T ∧ primeIdealCut K m G (T' : Set V) ≤ primeIdealCut K m G (T : Set V) := by
  classical
  have haux : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ T' ∈ cutSets G, T' ⊆ S ∧
        primeIdealCut K m G (T' : Set V) ≤ primeIdealCut K m G (S : Set V) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hn
      by_cases hcut : S ∈ cutSets G
      · exact ⟨S, hcut, Finset.Subset.rfl, le_rfl⟩
      · rw [mem_cutSets_iff, isCutSet_iff] at hcut
        push Not at hcut
        obtain ⟨x, hxS, hle⟩ := hcut
        have hx_fin : x ∈ S := Finset.mem_coe.mp hxS
        have hcard : (S.erase x).card < n := hn ▸ Finset.card_erase_lt_of_mem hx_fin
        obtain ⟨T', hT'cut, hT'sub, hT'le⟩ := ih (S.erase x).card hcard (S.erase x) rfl
        refine ⟨T', hT'cut, hT'sub.trans (Finset.erase_subset x S), hT'le.trans ?_⟩
        rw [Finset.coe_erase]
        exact primeIdealCut_diff_singleton_le_of_compCount_le K m G hxS hle
  exact haux T.card T rfl

/-- **Rauh's decomposition over cut sets.** Over any commutative ring `K` and finite vertex type
`V`, `genBinomEdgeIdeal K m G` equals the intersection of `primeIdealCut K m G T` over all cut sets
`T ∈ cutSets G`. -/
theorem genBinomEdgeIdeal_eq_biInf_cutSets (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    genBinomEdgeIdeal K m G = ⨅ T ∈ cutSets G, primeIdealCut K m G (T : Set V) := by
  rw [genBinomEdgeIdeal_eq_iInf_primeIdealCut]
  refine le_antisymm (le_iInf₂ fun T _ ↦ iInf_le _ T) (le_iInf fun T ↦ ?_)
  obtain ⟨T', hT'cut, _, hle⟩ := exists_subset_mem_cutSets_primeIdealCut_le K m G T
  exact (iInf₂_le T' hT'cut).trans hle

/-- **Radicality of generalized binomial edge ideals.** Over any integral domain `K` and finite
vertex type `V`, `genBinomEdgeIdeal K m G` is a radical ideal. -/
theorem isRadical_genBinomEdgeIdeal (K : Type*) [CommRing K] [IsDomain K] (m : ℕ)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).IsRadical := by
  rw [Ideal.IsRadical, genBinomEdgeIdeal_eq_iInf_primeIdealCut]
  intro f hf
  rw [Ideal.mem_iInf]
  intro T
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
  exact (isPrime_primeIdealCut K m G T).isRadical
    (Ideal.mem_radical_iff.mpr ⟨n, (Ideal.mem_iInf.mp hn) T⟩)

/-- Over a nontrivial commutative ring `K`, a coordinate variable `X (i, v)` belongs to
`primeIdealCut K m G T` if and only if `v ∈ T`. -/
@[simp, grind =]
theorem X_mem_primeIdealCut_iff {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ} {V : Type*}
    {G : SimpleGraph V} {T : Set V} {i : Fin m} {v : V} :
    MvPolynomial.X (i, v) ∈ primeIdealCut K m G T ↔ v ∈ T := by
  refine ⟨fun hmem ↦ by_contra fun hv ↦ ?_,
    fun hv ↦ primeIdealCut_def K m G T ▸ Ideal.mem_sup_left (X_mem_varIdeal i hv)⟩
  classical
  let ev : MvPolynomial (Fin m × V) K →ₐ[K] K :=
    MvPolynomial.aeval fun p : Fin m × V ↦ if p.2 ∈ T then 0 else 1
  have hker : primeIdealCut K m G T ≤ RingHom.ker ev.toRingHom := by
    rw [primeIdealCut_def]
    refine sup_le ?_ ?_
    · rw [varIdeal_def, Ideal.span_le]
      rintro _ ⟨j, w, hw, rfl⟩
      change ev (MvPolynomial.X (j, w)) = 0
      simp [ev, hw]
    · rw [Ideal.span_le]
      rintro _ ⟨i₁, i₂, u, w, _, rfl⟩
      change ev (minor2 K i₁ i₂ u.1 w.1) = 0
      simp [ev, minor2_def, u.2, w.2]
  have h0 : ev (MvPolynomial.X (i, v)) = 0 := hker hmem
  simp only [ev, MvPolynomial.aeval_X, hv, ite_false] at h0
  exact one_ne_zero h0

/-- When `1 ≤ m` and `[Nontrivial K]`, `primeIdealCut K m G T₁ ≤ primeIdealCut K m G T₂` forces
`T₁ ⊆ T₂`. -/
theorem subset_of_primeIdealCut_le {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} {G : SimpleGraph V} {T₁ T₂ : Set V}
    (hle : primeIdealCut K m G T₁ ≤ primeIdealCut K m G T₂) : T₁ ⊆ T₂ := by
  intro v hv
  let i₀ : Fin m := ⟨0, hm⟩
  exact X_mem_primeIdealCut_iff.mp
    (hle (X_mem_primeIdealCut_iff.mpr hv : MvPolynomial.X (i₀, v) ∈ _))

private lemma reachable_deleteVertex_of_neighbors_reachable {W : Type*} {H : SimpleGraph W}
    {x : W} (hall : ∀ a b : {y : W // y ≠ x}, H.Adj x a.1 → H.Adj x b.1 →
      (deleteVertex H x).Reachable a b) :
    ∀ (n : ℕ) {z₁ z₂ : W} (hz₁ : z₁ ≠ x) (hz₂ : z₂ ≠ x) (p : H.Walk z₁ z₂),
      p.length = n → (deleteVertex H x).Reachable ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z₁ z₂ hz₁ hz₂ p hn
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ y _ h₁ q =>
      rcases eq_or_ne y x with rfl | hyx
      · cases q with
        | nil => exact (hz₂ rfl).elim
        | @cons _ y₂ _ h₂ r =>
          have hy₂ : y₂ ≠ y := h₂.ne.symm
          have hr₁ := hall ⟨z₁, hz₁⟩ ⟨y₂, hy₂⟩ h₁.symm h₂
          have hlen : r.length < n := by
            rw [← hn]
            simp [SimpleGraph.Walk.length_cons]
          exact hr₁.trans (ih r.length hlen hy₂ hz₂ r rfl)
      · have hlen : q.length < n := by
          rw [← hn]
          simp [SimpleGraph.Walk.length_cons]
        exact (SimpleGraph.Adj.reachable (deleteVertex_adj.mpr h₁)).trans
          (ih q.length hlen hyx hz₂ q rfl)

private lemma exists_adj_not_reachable_of_isCutSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : Set V} (hT : IsCutSet G T) {v : V} (hv : v ∈ T) :
    ∃ u w : {x : V // x ∉ T},
      G.Adj v u.1 ∧ G.Adj v w.1 ∧ ¬ (deleteVertices G T).Reachable u w := by
  classical
  let H' := deleteVertices G (T \ {v})
  let v' : {y : V // y ∉ T \ {v}} := ⟨v, by simp⟩
  let Kgr := deleteVertex H' v'
  have hlt : numComponents H' < numComponents Kgr := by
    have hcut := isCutSet_iff.mp hT v hv
    rwa [compCount_eq_numComponents G (T \ {v}), compCount_eq_numComponents G T,
      ← numComponents_iso (deleteVertexDeleteVerticesDiffIso G hv)] at hcut
  by_contra hno
  push Not at hno
  let liftT (u : {x : V // x ∉ T}) : {y : {z : V // z ∉ T \ {v}} // y ≠ v'} :=
    ⟨⟨u.1, fun h ↦ u.2 h.1⟩, fun hEq ↦ u.2 (congrArg Subtype.val hEq ▸ hv)⟩
  let hhom : (deleteVertices G T) →g Kgr :=
    ⟨liftT, by
      intro x y h
      have hg : G.Adj x.1 y.1 := deleteVertices_adj.mp h
      exact deleteVertex_adj.mpr (deleteVertices_adj.mpr hg)⟩
  have hall : ∀ a b : {y : {z : V // z ∉ T \ {v}} // y ≠ v'},
      H'.Adj v' a.1 → H'.Adj v' b.1 → Kgr.Reachable a b := by
    intro a b ha hb
    have haT : a.1.1 ∉ T := fun h ↦ a.1.2 ⟨h, fun hEq ↦ a.2 (Subtype.ext hEq)⟩
    have hbT : b.1.1 ∉ T := fun h ↦ b.1.2 ⟨h, fun hEq ↦ b.2 (Subtype.ext hEq)⟩
    have hr := hno ⟨a.1.1, haT⟩ ⟨b.1.1, hbT⟩ (deleteVertices_adj.mp ha) (deleteVertices_adj.mp hb)
    have ha_eq : hhom ⟨a.1.1, haT⟩ = a := Subtype.ext (Subtype.ext rfl)
    have hb_eq : hhom ⟨b.1.1, hbT⟩ = b := Subtype.ext (Subtype.ext rfl)
    rw [← ha_eq, ← hb_eq]
    exact hr.map hhom
  let Φ : Kgr.ConnectedComponent → H'.ConnectedComponent :=
    Quot.lift (fun z : {y : {z : V // z ∉ T \ {v}} // y ≠ v'} ↦ H'.connectedComponentMk z.1)
      fun a b hab ↦ SimpleGraph.ConnectedComponent.eq.mpr
        (hab.map ⟨Subtype.val, deleteVertex_adj.mp⟩)
  have hinj : Function.Injective Φ := by
    intro c₁ c₂
    refine c₁.ind fun a ↦ c₂.ind fun b hΦ ↦ ?_
    have hr : H'.Reachable a.1 b.1 := SimpleGraph.ConnectedComponent.eq.mp hΦ
    obtain ⟨p⟩ := hr
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (reachable_deleteVertex_of_neighbors_reachable hall p.length a.2 b.2 p rfl)
  let _ := Fintype.ofFinite Kgr.ConnectedComponent
  let _ := Fintype.ofFinite H'.ConnectedComponent
  rw [numComponents_eq_fintype_card H', numComponents_eq_fintype_card Kgr] at hlt
  exact not_le_of_gt hlt (Fintype.card_le_of_injective Φ hinj)

/-- Over `[Nontrivial K]` with `2 ≤ m`, if `T₂` is a cut set of `G`, then
`primeIdealCut K m G T₁ ≤ primeIdealCut K m G T₂` holds if and only if `T₁ = T₂`. -/
theorem primeIdealCut_le_iff_eq_of_isCutSet {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] {G : SimpleGraph V} {T₁ T₂ : Set V}
    (hT₂ : IsCutSet G T₂) :
    primeIdealCut K m G T₁ ≤ primeIdealCut K m G T₂ ↔ T₁ = T₂ := by
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hsub : T₁ ⊆ T₂ := subset_of_primeIdealCut_le (by omega) hle
  refine Set.Subset.antisymm hsub fun v hv₂ ↦ by_contra fun hv₁ ↦ ?_
  obtain ⟨u, w, hvu, hvw, hnotr⟩ := exists_adj_not_reachable_of_isCutSet hT₂ hv₂
  have hu₁ : u.1 ∉ T₁ := fun h ↦ u.2 (hsub h)
  have hw₁ : w.1 ∉ T₁ := fun h ↦ w.2 (hsub h)
  let u₁ : {x : V // x ∉ T₁} := ⟨u.1, hu₁⟩
  let v₁ : {x : V // x ∉ T₁} := ⟨v, hv₁⟩
  let w₁ : {x : V // x ∉ T₁} := ⟨w.1, hw₁⟩
  have hadj₁ : (deleteVertices G T₁).Adj u₁ v₁ := deleteVertices_adj.mpr hvu.symm
  have hadj₂ : (deleteVertices G T₁).Adj v₁ w₁ := deleteVertices_adj.mpr hvw
  have hr₁ : (deleteVertices G T₁).Reachable u₁ w₁ := hadj₁.reachable.trans hadj₂.reachable
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hmem₁ : minor2 K i₀ i₁ u.1 w.1 ∈ primeIdealCut K m G T₁ := by
    rw [primeIdealCut_def]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i₀, i₁, u₁, w₁, hr₁, rfl⟩)
  have hmem₂ : minor2 K i₀ i₁ u.1 w.1 ∈ primeIdealCut K m G T₂ := hle hmem₁
  classical
  let cu := (deleteVertices G T₂).connectedComponentMk u
  let cw := (deleteVertices G T₂).connectedComponentMk w
  have hcc_ne : cu ≠ cw := fun hEq ↦ hnotr (SimpleGraph.ConnectedComponent.eq.mp hEq)
  let g (i : Fin m) (c : (deleteVertices G T₂).ConnectedComponent) : K :=
    if (i = i₀ ∧ c = cu) ∨ (i = i₁ ∧ c = cw) then 1 else 0
  let ev : MvPolynomial (Fin m × V) K →ₐ[K] K :=
    MvPolynomial.aeval fun p : Fin m × V ↦
      if hp : p.2 ∈ T₂ then 0 else g p.1 ((deleteVertices G T₂).connectedComponentMk ⟨p.2, hp⟩)
  have hev_notMem (r : Fin m) (y : {x : V // x ∉ T₂}) :
      ev (MvPolynomial.X (r, y.1)) = g r ((deleteVertices G T₂).connectedComponentMk y) := by
    simp only [ev, MvPolynomial.aeval_X]
    split_ifs with hp
    · exact (y.2 hp).elim
    · rfl
  have hker : primeIdealCut K m G T₂ ≤ RingHom.ker ev.toRingHom := by
    rw [primeIdealCut_def]
    refine sup_le ?_ ?_
    · rw [varIdeal_def, Ideal.span_le]
      rintro _ ⟨i, x, hx, rfl⟩
      change ev (MvPolynomial.X (i, x)) = 0
      simp [ev, hx]
    · rw [Ideal.span_le]
      rintro _ ⟨a, b, y₁, y₂, hry, rfl⟩
      change ev (minor2 K a b y₁.1 y₂.1) = 0
      have hcy : (deleteVertices G T₂).connectedComponentMk y₁ =
          (deleteVertices G T₂).connectedComponentMk y₂ :=
        SimpleGraph.ConnectedComponent.eq.mpr hry
      rw [minor2_def, map_sub, map_mul, map_mul,
        hev_notMem, hev_notMem, hev_notMem, hev_notMem, hcy, sub_self]
  have h0 : ev (minor2 K i₀ i₁ u.1 w.1) = 0 := hker hmem₂
  have h1 : ev (minor2 K i₀ i₁ u.1 w.1) = 1 := by
    rw [minor2_def, map_sub, map_mul, map_mul, hev_notMem, hev_notMem, hev_notMem, hev_notMem]
    simp [g, cu, cw, hi, hi.symm, hcc_ne, hcc_ne.symm]
  exact one_ne_zero (h1.symm.trans h0)

/-- **Pairwise incomparability of cut-set primes.** Over `[Nontrivial K]` with `2 ≤ m`, for cut
sets `T₁, T₂ ∈ cutSets G`, `primeIdealCut K m G T₁ ≤ primeIdealCut K m G T₂` holds if and only if
`T₁ = T₂`. -/
theorem primeIdealCut_le_primeIdealCut_iff {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] {G : SimpleGraph V} {T₁ T₂ : Finset V}
    (hT₂ : T₂ ∈ cutSets G) :
    primeIdealCut K m G (T₁ : Set V) ≤ primeIdealCut K m G (T₂ : Set V) ↔ T₁ = T₂ :=
  (primeIdealCut_le_iff_eq_of_isCutSet hm (mem_cutSets_iff.mp hT₂)).trans Finset.coe_inj

/-- Equality characterization for `primeIdealCut` on `cutSets G` when `2 ≤ m`. -/
theorem primeIdealCut_eq_primeIdealCut_iff {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] {G : SimpleGraph V} {T₁ T₂ : Finset V}
    (hT₂ : T₂ ∈ cutSets G) :
    primeIdealCut K m G (T₁ : Set V) = primeIdealCut K m G (T₂ : Set V) ↔ T₁ = T₂ :=
  ⟨fun hEq ↦ (primeIdealCut_le_primeIdealCut_iff hm hT₂).mp hEq.le, fun hEq ↦ hEq ▸ rfl⟩

private lemma exists_le_of_finset_inf_le_isPrime {R ι : Type*} [CommRing R] {s : Finset ι}
    {f : ι → Ideal R} {P : Ideal R} (hP : P.IsPrime) (hle : s.inf f ≤ P) :
    ∃ a ∈ s, f a ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hle
    exact (hP.ne_top (top_unique hle)).elim
  | insert a s _ ih =>
    rw [Finset.inf_insert] at hle
    have hmul : f a * s.inf f ≤ P := Ideal.mul_le_inf.trans hle
    rcases hP.mul_le.mp hmul with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨b, hb, hfb⟩ := ih hs
      exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- **Irredundant minimal primary decomposition of `genBinomEdgeIdeal K m G`.** Over any integral
domain `K` with `2 ≤ m` and finite vertex type `V`, the image of `cutSets G` under
`T ↦ primeIdealCut K m G T` forms a minimal primary decomposition of `genBinomEdgeIdeal K m G`. -/
theorem isMinimalPrimaryDecomposition_genBinomEdgeIdeal (K : Type*) [CommRing K] [IsDomain K]
    {m : ℕ} (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).IsMinimalPrimaryDecomposition
      ((cutSets G).image fun T : Finset V ↦ primeIdealCut K m G (T : Set V)) := by
  classical
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.inf_image (f := fun T : Finset V ↦ primeIdealCut K m G (T : Set V)) (g := id),
      Function.id_comp, Finset.inf_eq_iInf, genBinomEdgeIdeal_eq_biInf_cutSets]
  · intro Q hQ
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hQ
    exact (isPrime_primeIdealCut K m G T).isPrimary
  · intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨T₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [(isPrime_primeIdealCut K m G T₁).radical, (isPrime_primeIdealCut K m G T₂).radical] at hrad
    exact hne hrad
  · intro Q hQ hle
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨Q', hQ'erase, hQ'le⟩ :=
      exists_le_of_finset_inf_le_isPrime (isPrime_primeIdealCut K m G T₂) hle
    obtain ⟨hQ'ne, hQ'mem⟩ := Finset.mem_erase.mp hQ'erase
    obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.mp hQ'mem
    have hEq : T₁ = T₂ := (primeIdealCut_le_primeIdealCut_iff hm hT₂).mp hQ'le
    exact hQ'ne (congrArg (fun T : Finset V ↦ primeIdealCut K m G (T : Set V)) hEq)

/-- **Rauh's theorem on minimal primes.** Over any integral domain `K` with `2 ≤ m` and finite
vertex type `V`, the minimal primes of `genBinomEdgeIdeal K m G` are precisely
`primeIdealCut K m G T` for `T ∈ cutSets G`. -/
theorem minimalPrimes_genBinomEdgeIdeal (K : Type*) [CommRing K] [IsDomain K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).minimalPrimes =
      (fun T : Finset V ↦ primeIdealCut K m G (T : Set V)) '' (cutSets G : Set (Finset V)) := by
  have hinf : ((cutSets G).inf fun T ↦ primeIdealCut K m G (T : Set V)) =
      genBinomEdgeIdeal K m G := by
    rw [Finset.inf_eq_iInf, genBinomEdgeIdeal_eq_biInf_cutSets]
  ext Q
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨⟨hQ_prime, hJQ⟩, hQ_min⟩ := hQ
    obtain ⟨T, hT, hPT_le⟩ :=
      exists_le_of_finset_inf_le_isPrime hQ_prime (hinf.trans_le hJQ)
    have hQ_le : Q ≤ primeIdealCut K m G (T : Set V) :=
      hQ_min ⟨isPrime_primeIdealCut K m G T, genBinomEdgeIdeal_le_primeIdealCut K m G T⟩ hPT_le
    exact ⟨T, hT, le_antisymm hPT_le hQ_le⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨isPrime_primeIdealCut K m G T, genBinomEdgeIdeal_le_primeIdealCut K m G T⟩, ?_⟩
    rintro P ⟨hP_prime, hJP⟩ hPT
    obtain ⟨T', _, hPT'⟩ :=
      exists_le_of_finset_inf_le_isPrime hP_prime (hinf.trans_le hJP)
    have hEq : T' = T :=
      (primeIdealCut_le_primeIdealCut_iff hm (Finset.mem_coe.mp hT)).mp (hPT'.trans hPT)
    exact hEq ▸ hPT'

/-- Over any integral domain `K` with `2 ≤ m` and finite vertex type `V`, the associated primes of
`genBinomEdgeIdeal K m G` coincide with its minimal primes `{P_T(m, G) | T ∈ cutSets G}`. -/
theorem associatedPrimes_genBinomEdgeIdeal (K : Type*) [CommRing K] [IsDomain K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).associatedPrimes =
      (fun T : Finset V ↦ primeIdealCut K m G (T : Set V)) '' (cutSets G : Set (Finset V)) := by
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal
      (isMinimalPrimaryDecomposition_genBinomEdgeIdeal K hm G),
    Finset.coe_image, ← Set.image_comp]
  refine Set.image_congr fun T _ ↦ ?_
  exact (isPrime_primeIdealCut K m G T).radical

end RauhDecomposition

end Papers.arxiv_2609_12730
