module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.LogPartition

/-!
# Positive Binary Discrete Sklar Decomposition

This module formalizes the main $N$-partite Sklar decomposition theorems of Section 4.2 of
`arXiv:2610.12805v1` (`thm:positive-binary-sklar`), combining the exponential-family results of
`ExponentialFamily.lean` and `LogPartition.lean` with the completeness theorem of `Walsh.lean`.

## Main declarations

* `Papers.«arxiv-2610.12805».card_higherOrderSet`: the relational parameter count
  $|\{S \subseteq [N] : |S| \ge 2\}| = 2^N - N - 1$.
* `Papers.«arxiv-2610.12805».dependenceNucleus_equiv_higherOrder`: the coordinate equivalence
  $\mathrm{DependenceNucleus}\,N \simeq (\mathrm{HigherOrderSet}\,N \to \mathbb{R})$.
* `Papers.«arxiv-2610.12805».positive_binary_sklar_walsh`,
  `Papers.«arxiv-2610.12805».positive_binary_sklar_nucleus`,
  `Papers.«arxiv-2610.12805».positive_binary_sklar_equiv`, and
  `Papers.«arxiv-2610.12805».positive_binary_sklar_nucleus_equiv`: Theorem 4.1 in existence-and-
  uniqueness and explicit equivalence forms for both Walsh coordinates and dependence nuclei.
* `Papers.«arxiv-2610.12805».existsUnique_uniform_marginal_representative`,
  `Papers.«arxiv-2610.12805».uniformMarginalRep`, and
  `Papers.«arxiv-2610.12805».bipartiteUniformRep_eq_uniformMarginalRep`: the canonical
  uniform-margin representative $\gamma_p \in [p]$ and its agreement with the $2 \times 2$
  odds-ratio formula.

## Source correspondence

* Section 2.2 (`subsec:setup`) & Section 4.2 (`subsec:sklar-Npartite`): degree-of-freedom count
  $2^N - N - 1$.
* Section 4.2 (`subsec:sklar-Npartite`, `thm:positive-binary-sklar`,
  `eq:sklar-nucleus-decomposition`, `eq:sklar-J-decomposition`): $N$-partite positive binary
  Sklar decomposition and canonical uniform-margin representative $\gamma_p$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators

/-- Number of higher-order subsets $S \subseteq \{0, \dots, N-1\}$ with $|S| \ge 2$ is
$2^N - N - 1$. -/
theorem card_higherOrderSet (N : ℕ) : Fintype.card (HigherOrderSet N) = 2 ^ N - N - 1 := by
  classical
  have hlow_set : (Finset.univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card) =
      insert ∅ ((Finset.univ : Finset (Fin N)).image singleton) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hlt
      have hcases : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcases with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.1 h0)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  have hlow_card : (Finset.univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card).card = N + 1 := by
    rw [hlow_set, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, Fintype.card_fin]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
    Finset (Finset (Fin N)))) (fun S : Finset (Fin N) => 2 ≤ S.card)
  have huniv_card : (Finset.univ : Finset (Finset (Fin N))).card = 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hlow_card, huniv_card] at hpart
  rw [Fintype.card_subtype]
  omega

/-- Coordinate equivalence $\mathcal{N} \longleftrightarrow \{J_S : |S| \ge 2\}$ between
dependence nuclei and higher-order Walsh log-linear coefficients. -/
noncomputable def dependenceNucleus_equiv_higherOrder (N : ℕ) :
    DependenceNucleus N ≃ (HigherOrderSet N → ℝ) where
  toFun := Quotient.lift (fun p S => walshCoeff p.1 S.1) fun p q h =>
    funext fun S =>
      (complete_loglinear_coordinates p.2 q.2).1 (show LocalReweightRel p.1 q.1 from h) S.1 S.2
  invFun J := nucleusOf (gibbsTable (interactionPotential J) 0) (isPositiveTable_gibbsTable _ _)
  left_inv ν := by
    induction ν using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨p, hp⟩
      change nucleusOf (gibbsTable (interactionPotential fun S => walshCoeff p S.1) 0) _ =
        nucleusOf p hp
      exact (nucleusOf_eq_iff (isPositiveTable_gibbsTable _ _) hp).2
        ((complete_loglinear_coordinates (isPositiveTable_gibbsTable _ _) hp).2 fun S hS =>
          walshCoeff_gibbsTable_higher (fun T => walshCoeff p T.1) 0 ⟨S, hS⟩)
  right_inv J := funext fun S => walshCoeff_gibbsTable_higher J 0 S

@[simp]
theorem dependenceNucleus_equiv_higherOrder_apply {N : ℕ} (p : PMF (BinaryConfig N))
    (hp : IsPositiveTable p) (S : HigherOrderSet N) :
    dependenceNucleus_equiv_higherOrder N (nucleusOf p hp) S = walshCoeff p S.1 := rfl

/-- Theorem 4.1 (Positive binary discrete Sklar decomposition, log-linear coordinate form):
for every collection of higher-order Walsh coefficients $\{J_S : |S| \ge 2\}$ and every admissible
collection of strictly positive one-body marginals $r \in (0, 1)^N$, there exists one and only
one strictly positive binary probability table $p$ realizing those marginals and higher-order
coefficients. -/
theorem positive_binary_sklar_walsh {N : ℕ} (J : HigherOrderSet N → ℝ)
    (r : Fin N → Set.Ioo (0 : ℝ) 1) :
    ∃! p : PMF (BinaryConfig N),
      IsPositiveTable p ∧
        (∀ i : Fin N, marginalPlus p i = (r i : ℝ)) ∧
        (∀ S : HigherOrderSet N, walshCoeff p S.1 = J S) := by
  let m : Fin N → ℝ := fun i => 2 * (r i : ℝ) - 1
  have hm : ∀ i : Fin N, m i ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro i
    rcases (r i).2 with ⟨hr0, hr1⟩
    exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨hStar, hhStar⟩ := marginalMean_gibbsTable_surjective (interactionPotential J) hm
  let pStar : PMF (BinaryConfig N) := gibbsTable (interactionPotential J) hStar
  have hpStar_plus : ∀ i : Fin N, marginalPlus pStar i = (r i : ℝ) := by
    intro i
    have hmi : marginalMean pStar i = m i := congrFun hhStar i
    rw [marginalMean_eq_two_mul_marginalPlus_sub_one] at hmi
    dsimp [m] at hmi
    linarith
  refine ⟨pStar, ⟨isPositiveTable_gibbsTable _ _, hpStar_plus,
    walshCoeff_gibbsTable_higher J hStar⟩, ?_⟩
  rintro q ⟨hq_pos, hq_plus, hq_J⟩
  have hq_eq : q = gibbsTable (interactionPotential J) (fun i => walshCoeff q {i}) :=
    eq_gibbsTable_of_higherOrder hq_pos J hq_J
  have hq_mean : marginalMean (gibbsTable (interactionPotential J) (fun i => walshCoeff q {i})) =
      marginalMean (gibbsTable (interactionPotential J) hStar) := by
    rw [← hq_eq, hhStar]
    ext i
    rw [marginalMean_eq_two_mul_marginalPlus_sub_one, hq_plus i]
  have hh_eq : (fun i => walshCoeff q {i}) = hStar :=
    marginalMean_gibbsTable_injective (interactionPotential J) hq_mean
  rw [hq_eq, hh_eq]

/-- Theorem 4.1 (Positive binary discrete Sklar decomposition, dependence-nucleus form):
for every strictly positive dependence nucleus $\mathcal{N} \in \mathrm{DependenceNucleus}\,N$
and every collection of strictly positive one-body marginals $r \in (0, 1)^N$, there exists one
and only one strictly positive binary probability table $p \in \mathcal{N}$ having those
marginals. -/
theorem positive_binary_sklar_nucleus {N : ℕ} (ν : DependenceNucleus N)
    (r : Fin N → Set.Ioo (0 : ℝ) 1) :
    ∃! p : {p : PMF (BinaryConfig N) // IsPositiveTable p},
      nucleusOf p.1 p.2 = ν ∧
        ∀ i : Fin N, marginalPlus p.1 i = (r i : ℝ) := by
  induction ν using Quotient.inductionOn with
  | h p₀ =>
    rcases p₀ with ⟨p₀, hp₀⟩
    let J : HigherOrderSet N → ℝ := fun S => walshCoeff p₀ S.1
    obtain ⟨pStar, ⟨hpStar_pos, hpStar_plus, hpStar_J⟩, hpStar_uniq⟩ :=
      positive_binary_sklar_walsh J r
    have hrel : LocalReweightRel pStar p₀ :=
      (complete_loglinear_coordinates hpStar_pos hp₀).2 fun S hS => hpStar_J ⟨S, hS⟩
    refine ⟨⟨pStar, hpStar_pos⟩,
      ⟨(nucleusOf_eq_iff hpStar_pos hp₀).2 hrel, hpStar_plus⟩, ?_⟩
    rintro ⟨q, hq_pos⟩ ⟨hq_nuc, hq_plus⟩
    have hrel_q : LocalReweightRel q p₀ := (nucleusOf_eq_iff hq_pos hp₀).1 hq_nuc
    have hq_J : ∀ S : HigherOrderSet N, walshCoeff q S.1 = J S := fun S =>
      (complete_loglinear_coordinates hq_pos hp₀).1 hrel_q S.1 S.2
    have hq_eq : q = pStar := hpStar_uniq q ⟨hq_pos, hq_plus, hq_J⟩
    exact Subtype.ext hq_eq

/-- Explicit Sklar bijection $p \longleftrightarrow \bigl((r_i(p))_{i=1}^N,\
(J_S(p))_{|S| \ge 2}\bigr)$ (`eq:sklar-J-decomposition`). -/
noncomputable def positive_binary_sklar_equiv (N : ℕ) :
    {p : PMF (BinaryConfig N) // IsPositiveTable p} ≃
      (Fin N → Set.Ioo (0 : ℝ) 1) × (HigherOrderSet N → ℝ) where
  toFun p :=
    (fun i => ⟨marginalPlus p.1 i, marginalPlus_mem_Ioo p.2 i⟩,
     fun S => walshCoeff p.1 S.1)
  invFun data :=
    let h := Classical.choose (positive_binary_sklar_walsh data.2 data.1)
    ⟨h, (Classical.choose_spec (positive_binary_sklar_walsh data.2 data.1)).1.1⟩
  left_inv p := by
    let r : Fin N → Set.Ioo (0 : ℝ) 1 := fun i => ⟨marginalPlus p.1 i, marginalPlus_mem_Ioo p.2 i⟩
    let J : HigherOrderSet N → ℝ := fun S => walshCoeff p.1 S.1
    have hspec := Classical.choose_spec (positive_binary_sklar_walsh J r)
    have huniq := hspec.2 p.1 ⟨p.2, fun _ => rfl, fun _ => rfl⟩
    exact Subtype.ext huniq.symm
  right_inv data := by
    rcases data with ⟨r, J⟩
    have hspec := Classical.choose_spec (positive_binary_sklar_walsh J r)
    ext i
    · exact hspec.1.2.1 i
    · exact hspec.1.2.2 i

/-- Explicit Sklar bijection $p \longleftrightarrow \bigl((r_i(p))_{i=1}^N,\ \mathcal{N}(p)\bigr)$
(`eq:sklar-nucleus-decomposition`). -/
noncomputable def positive_binary_sklar_nucleus_equiv (N : ℕ) :
    {p : PMF (BinaryConfig N) // IsPositiveTable p} ≃
      (Fin N → Set.Ioo (0 : ℝ) 1) × DependenceNucleus N where
  toFun p :=
    (fun i => ⟨marginalPlus p.1 i, marginalPlus_mem_Ioo p.2 i⟩, nucleusOf p.1 p.2)
  invFun data :=
    Classical.choose (positive_binary_sklar_nucleus data.2 data.1)
  left_inv p := by
    let r : Fin N → Set.Ioo (0 : ℝ) 1 := fun i => ⟨marginalPlus p.1 i, marginalPlus_mem_Ioo p.2 i⟩
    have hspec := Classical.choose_spec (positive_binary_sklar_nucleus (nucleusOf p.1 p.2) r)
    exact (hspec.2 p ⟨rfl, fun _ => rfl⟩).symm
  right_inv data := by
    rcases data with ⟨r, ν⟩
    have hspec := Classical.choose_spec (positive_binary_sklar_nucleus ν r)
    ext i
    · exact hspec.1.2 i
    · exact hspec.1.1

/-- Canonical uniform-margin representative $\gamma_p$: every strictly positive dependence nucleus
$\mathcal{N}$ contains a unique probability table with uniform one-body marginals
$r_i = \frac{1}{2}$ (equivalently $m_i = 0$). -/
theorem existsUnique_uniform_marginal_representative {N : ℕ} (ν : DependenceNucleus N) :
    ∃! γ : {p : PMF (BinaryConfig N) // IsPositiveTable p},
      nucleusOf γ.1 γ.2 = ν ∧
        ∀ i : Fin N, marginalPlus γ.1 i = 1 / 2 :=
  positive_binary_sklar_nucleus ν (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Canonical uniform-margin representative $\gamma_\mathcal{N} \in \mathcal{N}$. -/
noncomputable def uniformMarginalRep {N : ℕ} (ν : DependenceNucleus N) : PMF (BinaryConfig N) :=
  (Classical.choose (existsUnique_uniform_marginal_representative ν)).1

theorem isPositiveTable_uniformMarginalRep {N : ℕ} (ν : DependenceNucleus N) :
    IsPositiveTable (uniformMarginalRep ν) :=
  (Classical.choose (existsUnique_uniform_marginal_representative ν)).2

theorem nucleusOf_uniformMarginalRep {N : ℕ} (ν : DependenceNucleus N) :
    nucleusOf (uniformMarginalRep ν) (isPositiveTable_uniformMarginalRep ν) = ν :=
  (Classical.choose_spec (existsUnique_uniform_marginal_representative ν)).1.1

theorem marginalPlus_uniformMarginalRep {N : ℕ} (ν : DependenceNucleus N) (i : Fin N) :
    marginalPlus (uniformMarginalRep ν) i = 1 / 2 :=
  (Classical.choose_spec (existsUnique_uniform_marginal_representative ν)).1.2 i

theorem marginalMean_uniformMarginalRep {N : ℕ} (ν : DependenceNucleus N) (i : Fin N) :
    marginalMean (uniformMarginalRep ν) i = 0 := by
  rw [marginalMean_eq_two_mul_marginalPlus_sub_one, marginalPlus_uniformMarginalRep]
  norm_num

theorem eq_uniformMarginalRep_of_uniform_margin {N : ℕ} (ν : DependenceNucleus N)
    {q : PMF (BinaryConfig N)} (hq : IsPositiveTable q) (hq_nuc : nucleusOf q hq = ν)
    (hq_unif : ∀ i : Fin N, marginalPlus q i = 1 / 2) :
    q = uniformMarginalRep ν := by
  have huniq := (Classical.choose_spec
    (existsUnique_uniform_marginal_representative ν)).2 ⟨q, hq⟩ ⟨hq_nuc, hq_unif⟩
  exact congrArg Subtype.val huniq

/-- For a strictly positive $2 \times 2$ table $p$, the explicit bipartite uniform-margin
formula `bipartiteUniformRep (oddsRatio p)` agrees with the general $N$-partite canonical
representative `uniformMarginalRep (nucleusOf p hp)`. -/
theorem bipartiteUniformRep_eq_uniformMarginalRep {p : PMF (BinaryConfig 2)}
    (hp : IsPositiveTable p) :
    bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp) = uniformMarginalRep (nucleusOf p hp) :=
  eq_uniformMarginalRep_of_uniform_margin (nucleusOf p hp)
    (isPositiveTable_bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp))
    ((nucleusOf_eq_iff (isPositiveTable_bipartiteUniformRep _ _) hp).2
      (localReweightRel_symm (localReweightRel_bipartiteUniformRep hp)))
    (fun i => by
      fin_cases i
      · exact marginalPlus_bipartiteUniformRep_zero _ _
      · exact marginalPlus_bipartiteUniformRep_one _ _)

end Papers.arxiv_2610_12805
