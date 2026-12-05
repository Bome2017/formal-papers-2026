module

/- Source paper attribution (adapted work):
   Title: "An elementary proof of the Komlós conjecture"
   Authors: Sankeerth Rao Karingula, Shachar Lovett
   Source: arXiv:2609.20979v2 (https://arxiv.org/abs/2609.20979v2)
   Copyright (c) 2026 Sankeerth Rao Karingula, Shachar Lovett. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: Section 5 of CC BY 4.0 (provided without warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
   this adapted work does not imply endorsement by the original authors. -/

public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported

/-!
# Finitely Supported Expectations, Statistical Distance, and Shift Distance

This module develops event probabilities, vector-valued expectations, convex-hull
representations, statistical (total variation) distance, group translations, and shift
distance for finitely supported distributions on $X \to_0 \mathbb{R}$, establishing the
foundational discrete probability and overlap identities of Karingula and Lovett
(`arXiv:2609.20979`). All declarations reside in `namespace Papers.«arxiv-2609.20979»`.

## Main declarations

- `eventProb`: the event mass $\Pr_P[A] = \sum_{x \in \mathrm{supp}(P),\, x \in A} P(x)$
  assigned by $P : X \to_0 \mathbb{R}$ to a set $A \subseteq X$.
- `mean`: the vector-valued mean $\mu(P) = \sum_{x \in \mathrm{supp}(P)} P(x)\,x$ of a
  finitely supported distribution $P : E \to_0 \mathbb{R}$ in a real module $E$.
- `mean_mem_convexHull_support`,
  `exists_isProbMeasure_support_subset_and_mean_eq_of_mem_convexHull`,
  `mem_convexHull_iff_exists_isProbMeasure`: characterization of $\mathrm{conv}(S)$ as
  the set of means of finitely supported probability distributions supported on $S$.
- `snd_mean_eq_eventProb_of_support_zero_one`: for a distribution on $E \times \mathbb{R}$
  whose second coordinate takes values in $\{0, 1\}$, the second coordinate of its mean equals
  $\Pr_Q[b = 1]$.
- `statDist`: the statistical distance
  $d_{\mathrm{TV}}(P, Q) = \frac{1}{2} \|P - Q\|_1$ between finitely supported distributions.
- `translate`, `shiftDist`: the translated distribution $(P + u)(x) = P(x - u)$
  and the shift distance $\Delta(P, u) = d_{\mathrm{TV}}(P, P + u)$ on an additive commutative
  group, together with the overlap identity
  $\sum_x \min\{P(x), P(x - u)\} = 1 - \Delta(P, u)$.
- `exists_probMeasure_euclideanSpace_shiftDist_half_and_one`: non-vacuity and sharpness
  witness on `EuclideanSpace ℝ (Fin 2)` realizing both intermediate overlap
  $\Delta(P, u) = \frac{1}{2} \in (0, 1)$ and disjoint-support saturation
  $\Delta(P, 2u) = 1$.

## Source correspondence

Source file: `komlos.tex`:

- Support positivity and notation (`komlos.tex`, Section 1, Notation):
  `mem_support_iff_pos_of_nonneg`, `mem_support_iff_pos_of_isProbMeasure`,
  `pos_of_mem_support_of_isProbMeasure`, `support_nonempty_of_isProbMeasure`,
  `nonempty_of_isProbMeasure`, `ne_zero_of_isProbMeasure`,
  `support_inf_subset_left_of_nonneg`, `support_inf_subset_right_of_nonneg`.
- Event probability (`komlos.tex`, Section 1, Notation):
  `eventProb`, `eventProb_def`, `eventProb_eq_sum_ite`,
  `eventProb_of_support_subset`, `eventProb_empty`, `eventProb_univ`,
  `eventProb_univ_of_isProbMeasure`, `eventProb_zero`, `eventProb_add`,
  `eventProb_smul`, `eventProb_neg`, `eventProb_sub`,
  `eventProb_sum`, `eventProb_single`, `eventProb_singleton`,
  `eventProb_mapDomain`, `eventProb_nonneg_of_nonneg`,
  `eventProb_nonneg_of_isProbMeasure`, `eventProb_mono_of_nonneg`,
  `eventProb_mono_of_isProbMeasure`, `eventProb_le_one_of_isProbMeasure`,
  `eventProb_disjoint_union`, `eventProb_compl`,
  `eventProb_compl_of_isProbMeasure`.
- Mean, convex hull, and `{0, 1}` extra-bit identity (`komlos.tex`, Section 1 & Section 3):
  `mean`, `mean_def`, `mean_apply`, `mean_eq_linearCombination`,
  `mean_of_support_subset`, `mean_zero`, `mean_add`, `mean_smul`,
  `mean_neg`, `mean_sub`, `mean_sum`, `mean_single`,
  `mean_mapDomain`, `mean_mapDomain_linearMap`,
  `mean_linearCombination`, `support_linearCombination_subset`,
  `coe_support_linearCombination_subset`,
  `mean_mem_convexHull_support`, `mean_mem_convexHull_of_support_subset`,
  `exists_isProbMeasure_support_subset_and_mean_eq_of_mem_convexHull`,
  `exists_isProbMeasure_finset_support_subset_and_mean_eq`,
  `mem_convexHull_iff_exists_isProbMeasure`,
  `finset_mem_convexHull_iff_exists_isProbMeasure`,
  `fst_mean`, `snd_mean`, `fst_mean_eq_sum`, `snd_mean_eq_sum`,
  `snd_mean_eq_eventProb_of_support_zero_one`,
  `eventProb_snd_eq_zero_of_support_zero_one`.
- Statistical distance (`komlos.tex`, Section 1):
  `statDist`, `statDist_def`, `statDist_eq_half_l1Norm_sub`,
  `statDist_apply`, `statDist_self`, `statDist_comm`,
  `statDist_nonneg`, `statDist_eq_zero_iff`, `statDist_triangle`,
  `statDist_eq_one_sub_inf_mass`, `inf_mass_eq_one_sub_statDist`,
  `statDist_le_one`, `statDist_eq_one_iff_disjoint_support`,
  `statDist_mapDomain_le`, `statDist_mapDomain_of_injective`,
  `statDist_linearCombination_le`, `statDist_eq_half_tvDist`.
- `\label{def:shift-distance}` (translation, shift distance, and overlap identity):
  `translate`, `translate_def`, `translate_apply`,
  `translate_zero`, `translate_add`, `translate_comm`,
  `translate_zero_finsupp`, `translate_add_finsupp`,
  `translate_smul_finsupp`, `translate_neg_finsupp`,
  `translate_sub_finsupp`, `translate_single`, `mass_translate`,
  `l1Norm_translate`, `translate_nonneg`, `isProbMeasure_translate`,
  `isProbMeasure_translate_iff`, `mem_support_translate_iff`,
  `statDist_translate_right`, `mapDomain_addMonoidHom_translate`,
  `mean_translate`, `mean_translate_of_isProbMeasure`,
  `shiftDist`, `shiftDist_def`, `shiftDist_eq_statDist_translate`,
  `shiftDist_eq_half_l1Norm_sub`, `shiftDist_zero`,
  `shiftDist_zero_finsupp`, `shiftDist_neg`, `shiftDist_nonneg`,
  `shiftDist_translate`, `shiftDist_add_le`, `shiftDist_smul`,
  `shiftDist_mapDomain_addMonoidHom_le`, `shiftDist_mapDomain_linearMap_le`,
  `shiftDist_le_one`,
  `inf_translate_mass_eq_one_sub_shiftDist`,
  `shiftDist_eq_one_sub_inf_translate_mass`,
  `sum_min_translate_eq_one_sub_shiftDist`,
  `sum_min_translate_of_support_subset_eq_one_sub_shiftDist`,
  `inf_translate_neg_translate_mass_eq_one_sub_shiftDist`,
  `shiftDist_eq_one_iff_disjoint_support`,
  `exists_probMeasure_euclideanSpace_shiftDist_half_and_one`.
-/

public section

namespace Papers.arxiv_2609_20979

open Finsupp

/-! ### Support Positivity and Basic Helpers -/

section SupportPositivity

variable {X : Type*}

/-- For a pointwise nonnegative finitely supported function $P : X \to_0 \mathbb{R}$, membership in
$\mathrm{supp}(P)$ is equivalent to strict positivity $P(x) > 0$. -/
theorem mem_support_iff_pos_of_nonneg {P : X →₀ ℝ} (hP : ∀ x, 0 ≤ P x) {x : X} :
    x ∈ P.support ↔ 0 < P x := by
  rw [Finsupp.mem_support_iff]
  exact ⟨fun hx ↦ lt_of_le_of_ne (hP x) (Ne.symm hx), ne_of_gt⟩

/-- For a finitely supported probability distribution $P : X \to_0 \mathbb{R}$, membership in
$\mathrm{supp}(P)$ is equivalent to strict positivity $P(x) > 0$. -/
theorem mem_support_iff_pos_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) {x : X} :
    x ∈ P.support ↔ 0 < P x :=
  mem_support_iff_pos_of_nonneg hP.nonneg

/-- Every point in the support of a finitely supported probability distribution has strictly
positive probability mass. -/
theorem pos_of_mem_support_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) {x : X}
    (hx : x ∈ P.support) : 0 < P x :=
  (mem_support_iff_pos_of_isProbMeasure hP).mp hx

/-- The finite support of any finitely supported probability distribution is nonempty. -/
theorem support_nonempty_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) :
    P.support.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hmass : P.mass = 0 := by
    rw [mass_apply, Finsupp.sum, hemp, Finset.sum_empty]
  linarith [hP.mass_eq_one]

/-- Any type supporting a finitely supported probability distribution is nonempty. -/
theorem nonempty_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) : Nonempty X := by
  obtain ⟨x, _⟩ := support_nonempty_of_isProbMeasure hP
  exact ⟨x⟩

/-- No finitely supported probability distribution is identically zero. -/
theorem ne_zero_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) : P ≠ 0 :=
  fun h ↦ not_isProbMeasure_zero (h ▸ hP)

/-- For pointwise nonnegative $P, Q : X \to_0 \mathbb{R}$, the support of $P \sqcap Q$ is contained
in $\mathrm{supp}(P)$. -/
theorem support_inf_subset_left_of_nonneg {P Q : X →₀ ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) :
    (P ⊓ Q).support ⊆ P.support := by
  intro x hx
  rw [mem_support_iff_pos_of_nonneg (inf_nonneg hP hQ), Finsupp.inf_apply, lt_inf_iff] at hx
  exact (mem_support_iff_pos_of_nonneg hP).mpr hx.1

/-- For pointwise nonnegative $P, Q : X \to_0 \mathbb{R}$, the support of $P \sqcap Q$ is contained
in $\mathrm{supp}(Q)$. -/
theorem support_inf_subset_right_of_nonneg {P Q : X →₀ ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) :
    (P ⊓ Q).support ⊆ Q.support := by
  intro x hx
  rw [mem_support_iff_pos_of_nonneg (inf_nonneg hP hQ), Finsupp.inf_apply, lt_inf_iff] at hx
  exact (mem_support_iff_pos_of_nonneg hQ).mpr hx.2

end SupportPositivity

/-! ### Event Probability -/

section EventProb

variable {X Y : Type*}

/-- The event mass $\Pr_P[A] := \sum_{x \in \mathrm{supp}(P),\, x \in A} P(x)$ assigned to a set
$A \subseteq X$ by a finitely supported real-valued function $P : X \to_0 \mathbb{R}$. -/
noncomputable def eventProb (P : X →₀ ℝ) (A : Set X) : ℝ :=
  have := Classical.propDecidable
  ∑ x ∈ P.support with x ∈ A, P x

/-- Unfolding formula for `eventProb` as a filtered support sum under any decidability instance
for membership in $A$. -/
lemma eventProb_def (P : X →₀ ℝ) (A : Set X) [DecidablePred (· ∈ A)] :
    eventProb P A = ∑ x ∈ P.support with x ∈ A, P x :=
  Finset.sum_congr (by ext x; simp) (fun _ _ ↦ rfl)

/-- Representation of `eventProb` as an unconditional `Finsupp.sum` with an `ite` indicator. -/
lemma eventProb_eq_sum_ite (P : X →₀ ℝ) (A : Set X) [DecidablePred (· ∈ A)] :
    eventProb P A = P.sum (fun x a ↦ if x ∈ A then a else 0) := by
  rw [eventProb_def, Finset.sum_filter, Finsupp.sum]

/-- Evaluation of `eventProb` over any finite superset $S \supseteq \mathrm{supp}(P)$. -/
theorem eventProb_of_support_subset {P : X →₀ ℝ} {S : Finset X} (hS : P.support ⊆ S)
    (A : Set X) [DecidablePred (· ∈ A)] :
    eventProb P A = ∑ x ∈ S with x ∈ A, P x := by
  rw [eventProb_eq_sum_ite,
    Finsupp.sum_of_support_subset P hS (fun x a ↦ if x ∈ A then a else 0)
      (fun _ _ ↦ ite_self 0),
    Finset.sum_filter]

/-- The event mass of the empty set is zero. -/
@[simp]
theorem eventProb_empty (P : X →₀ ℝ) : eventProb P ∅ = 0 := by
  rw [eventProb_def]
  simp

/-- The event mass of `Set.univ` coincides with total signed mass `P.mass`. -/
@[simp]
theorem eventProb_univ (P : X →₀ ℝ) : eventProb P Set.univ = P.mass := by
  rw [eventProb_def, mass_apply, Finsupp.sum]
  simp

/-- For a finitely supported probability distribution $P$, $\Pr_P[X] = 1$. -/
theorem eventProb_univ_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) :
    eventProb P Set.univ = 1 := by
  rw [eventProb_univ, hP.mass_eq_one]

/-- The zero finitely supported function assigns zero mass to every event. -/
@[simp]
theorem eventProb_zero (A : Set X) : eventProb (0 : X →₀ ℝ) A = 0 := by
  classical
  rw [eventProb_def]
  simp

/-- Additivity of `eventProb` in the finitely supported function $P$. -/
@[simp]
theorem eventProb_add (P Q : X →₀ ℝ) (A : Set X) :
    eventProb (P + Q) A = eventProb P A + eventProb Q A := by
  classical
  simp only [eventProb_eq_sum_ite]
  exact Finsupp.sum_add_index' (fun _ ↦ ite_self 0)
    (fun x a b ↦ by split_ifs <;> ring)

/-- Scalar homogeneity of `eventProb` in the finitely supported function $P$. -/
@[simp]
theorem eventProb_smul (c : ℝ) (P : X →₀ ℝ) (A : Set X) :
    eventProb (c • P) A = c * eventProb P A := by
  classical
  have hsmul :
      ((c • P).sum fun x a ↦ if x ∈ A then a else 0) =
        P.sum fun x a ↦ if x ∈ A then c • a else 0 :=
    Finsupp.sum_smul_index' (fun _ ↦ ite_self 0)
  rw [eventProb_eq_sum_ite, hsmul, eventProb_eq_sum_ite, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  split_ifs <;> simp [smul_eq_mul]

/-- Negation compatibility of `eventProb`. -/
@[simp]
theorem eventProb_neg (P : X →₀ ℝ) (A : Set X) :
    eventProb (-P) A = -eventProb P A := by
  have h := eventProb_smul (-1 : ℝ) P A
  simpa using h

/-- Subtraction compatibility of `eventProb`. -/
@[simp]
theorem eventProb_sub (P Q : X →₀ ℝ) (A : Set X) :
    eventProb (P - Q) A = eventProb P A - eventProb Q A := by
  rw [sub_eq_add_neg, eventProb_add, eventProb_neg, sub_eq_add_neg]

/-- `eventProb` commutes with finite sums of finitely supported functions. -/
theorem eventProb_sum {ι : Type*} (s : Finset ι) (f : ι → (X →₀ ℝ)) (A : Set X) :
    eventProb (∑ i ∈ s, f i) A = ∑ i ∈ s, eventProb (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, eventProb_add, ih, Finset.sum_insert hi]

/-- Event mass of a point mass `Finsupp.single x a` on a set $A$. -/
theorem eventProb_single (x : X) (a : ℝ) (A : Set X) [Decidable (x ∈ A)] :
    eventProb (Finsupp.single x a) A = if x ∈ A then a else 0 := by
  classical
  rw [eventProb_eq_sum_ite,
    Finsupp.sum_single_index (h := fun x a ↦ if x ∈ A then a else 0) (ite_self 0)]
  congr

/-- The event mass of a singleton `{x}` recovers the point mass $P(x)$. -/
@[simp]
theorem eventProb_singleton (P : X →₀ ℝ) (x : X) : eventProb P {x} = P x := by
  classical
  rw [eventProb_of_support_subset (Finset.subset_insert x P.support)]
  have hflt : {y ∈ insert x P.support | y ∈ ({x} : Set X)} = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Set.mem_singleton_iff, Finset.mem_singleton]
    tauto
  rw [hflt, Finset.sum_singleton]

/-- Pushforward compatibility of `eventProb`:
$\Pr_{\mathrm{mapDomain}\,f\,P}[B] = \Pr_P[f^{-1}(B)]$. -/
theorem eventProb_mapDomain (f : X → Y) (P : X →₀ ℝ) (B : Set Y) :
    eventProb (Finsupp.mapDomain f P) B = eventProb P (f ⁻¹' B) := by
  classical
  rw [eventProb_eq_sum_ite, eventProb_eq_sum_ite]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ ite_self 0)
    (fun y a b ↦ by split_ifs <;> ring)

/-- For a pointwise nonnegative $P : X \to_0 \mathbb{R}$, every event has nonnegative mass. -/
theorem eventProb_nonneg_of_nonneg {P : X →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (A : Set X) :
    0 ≤ eventProb P A := by
  classical
  rw [eventProb_def]
  exact Finset.sum_nonneg (fun x _ ↦ hP x)

/-- Every event has nonnegative probability under a finitely supported probability distribution. -/
theorem eventProb_nonneg_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) (A : Set X) :
    0 ≤ eventProb P A :=
  eventProb_nonneg_of_nonneg hP.nonneg A

/-- Monotonicity of `eventProb` in the event $A$ for pointwise nonnegative $P$. -/
theorem eventProb_mono_of_nonneg {P : X →₀ ℝ} (hP : ∀ x, 0 ≤ P x) {A B : Set X} (hAB : A ⊆ B) :
    eventProb P A ≤ eventProb P B := by
  classical
  rw [eventProb_def, eventProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ hP x)
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hAB hx.2⟩

/-- Monotonicity of `eventProb` for finitely supported probability distributions. -/
theorem eventProb_mono_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) {A B : Set X}
    (hAB : A ⊆ B) : eventProb P A ≤ eventProb P B :=
  eventProb_mono_of_nonneg hP.nonneg hAB

/-- Every event has probability at most $1$ under a finitely supported probability distribution. -/
theorem eventProb_le_one_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) (A : Set X) :
    eventProb P A ≤ 1 :=
  (eventProb_mono_of_isProbMeasure hP (Set.subset_univ A)).trans_eq
    (eventProb_univ_of_isProbMeasure hP)

/-- Finite additivity of `eventProb` across disjoint events $A$ and $B$. -/
theorem eventProb_disjoint_union {P : X →₀ ℝ} {A B : Set X} (hAB : Disjoint A B) :
    eventProb P (A ∪ B) = eventProb P A + eventProb P B := by
  classical
  simp only [eventProb_eq_sum_ite, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := Set.disjoint_left.mp hAB hxA
    simp [hxA, hxB]
  · simp [hxA]

/-- Complementary event identity $\Pr_P[A] + \Pr_P[A^c] = \mathrm{mass}(P)$. -/
theorem eventProb_compl (P : X →₀ ℝ) (A : Set X) :
    eventProb P A + eventProb P Aᶜ = P.mass := by
  rw [← eventProb_disjoint_union disjoint_compl_right, Set.union_compl_self, eventProb_univ]

/-- For a finitely supported probability distribution $P$, $\Pr_P[A^c] = 1 - \Pr_P[A]$. -/
theorem eventProb_compl_of_isProbMeasure {P : X →₀ ℝ} (hP : P.IsProbMeasure) (A : Set X) :
    eventProb P Aᶜ = 1 - eventProb P A := by
  linarith [eventProb_compl P A, hP.mass_eq_one]

/-- For a finitely supported probability distribution $Q$ on $X \times \mathbb{R}$ whose support
has second coordinate in $\{0, 1\}$, $\Pr_Q[b = 0] = 1 - \Pr_Q[b = 1]$. -/
theorem eventProb_snd_eq_zero_of_support_zero_one {Q : (X × ℝ) →₀ ℝ}
    (hQ : Q.IsProbMeasure) (hsupp : ∀ p ∈ Q.support, p.2 = 0 ∨ p.2 = 1) :
    eventProb Q {p | p.2 = 0} = 1 - eventProb Q {p | p.2 = 1} := by
  classical
  rw [← eventProb_compl_of_isProbMeasure hQ {p | p.2 = 1}, eventProb_def, eventProb_def]
  refine congrArg (Finset.sum · Q) (Finset.filter_congr fun p hp ↦ ?_)
  rcases hsupp p hp with hp0 | hp1
  · simp [hp0]
  · simp [hp1]

end EventProb

/-! ### Mean, Convex Hull Representation, and Extra-Bit Coordinate Identity -/

section SupportLinearCombination

variable {X Y : Type*}

/-- If every kernel value $K(x)$ for $x \in \mathrm{supp}(P)$ has support contained in a finite set
$T$, then `Finsupp.linearCombination ℝ K P` also has support contained in $T$. -/
theorem support_linearCombination_subset {K : X → (Y →₀ ℝ)} {P : X →₀ ℝ} {T : Finset Y}
    (hK : ∀ x ∈ P.support, (K x).support ⊆ T) :
    (Finsupp.linearCombination ℝ K P).support ⊆ T := by
  intro y hy
  by_contra hyT
  rw [Finsupp.mem_support_iff] at hy
  apply hy
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun x hx ↦ ?_)
  have hzero : K x y = 0 :=
    Finsupp.notMem_support_iff.mp (fun hmem ↦ hyT (hK x hx hmem))
  simp [hzero]

/-- Set-level support inclusion for `Finsupp.linearCombination ℝ K P`: if
$\mathrm{supp}(K(x)) \subseteq S$ for every $x \in \mathrm{supp}(P)$, then
$\mathrm{supp}(\mathrm{linearCombination}\,\mathbb{R}\,K\,P) \subseteq S$. -/
theorem coe_support_linearCombination_subset {K : X → (Y →₀ ℝ)} {P : X →₀ ℝ} {S : Set Y}
    (hK : ∀ x ∈ P.support, ((K x).support : Set Y) ⊆ S) :
    ((Finsupp.linearCombination ℝ K P).support : Set Y) ⊆ S := by
  intro y hy
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.finsetSum_apply] at hy
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hKxy : K x y ≠ 0 := by
    intro h0
    simp [h0] at hne
  exact hK x hx (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hKxy))

end SupportLinearCombination

section Mean

variable {X : Type*} {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The vector-valued mean (expectation) $\mu(P) := \sum_{x \in \mathrm{supp}(P)} P(x)\,x$ of a
finitely supported real-valued function $P : E \to_0 \mathbb{R}$ in a real module $E$. -/
noncomputable def mean (P : E →₀ ℝ) : E := P.sum (fun x a ↦ a • x)

/-- Unfolding formula for `mean`. -/
lemma mean_def : (mean : (E →₀ ℝ) → E) = fun P ↦ P.sum (fun x a ↦ a • x) := by rfl

/-- Evaluation of `mean` as a sum over `P.support`. -/
@[grind =]
lemma mean_apply (P : E →₀ ℝ) : mean P = ∑ x ∈ P.support, P x • x := by rfl

/-- Identification of `mean` with `Finsupp.linearCombination ℝ id`. -/
theorem mean_eq_linearCombination (P : E →₀ ℝ) :
    mean P = Finsupp.linearCombination ℝ id P := by
  rw [Finsupp.linearCombination_apply, mean_apply, Finsupp.sum]
  rfl

/-- Evaluation of `mean` over any finite superset $S \supseteq \mathrm{supp}(P)$. -/
theorem mean_of_support_subset {P : E →₀ ℝ} {S : Finset E} (hS : P.support ⊆ S) :
    mean P = ∑ x ∈ S, P x • x :=
  Finsupp.sum_of_support_subset P hS _ (fun x _ ↦ zero_smul ℝ x)

/-- The zero finitely supported function has mean $0$. -/
@[simp]
theorem mean_zero : mean (0 : E →₀ ℝ) = 0 := by
  rw [mean_eq_linearCombination, map_zero]

/-- Additivity of `mean`. -/
@[simp]
theorem mean_add (P Q : E →₀ ℝ) : mean (P + Q) = mean P + mean Q := by
  simp only [mean_eq_linearCombination, map_add]

/-- Real scalar homogeneity of `mean`. -/
@[simp]
theorem mean_smul (c : ℝ) (P : E →₀ ℝ) : mean (c • P) = c • mean P := by
  simp only [mean_eq_linearCombination, map_smul]

/-- Negation compatibility of `mean`. -/
@[simp]
theorem mean_neg (P : E →₀ ℝ) : mean (-P) = -mean P := by
  simp only [mean_eq_linearCombination, map_neg]

/-- Subtraction compatibility of `mean`. -/
@[simp]
theorem mean_sub (P Q : E →₀ ℝ) : mean (P - Q) = mean P - mean Q := by
  simp only [mean_eq_linearCombination, map_sub]

/-- `mean` commutes with finite sums of finitely supported functions. -/
theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → (E →₀ ℝ)) :
    mean (∑ i ∈ s, f i) = ∑ i ∈ s, mean (f i) := by
  simp only [mean_eq_linearCombination, map_sum]

/-- The mean of a point mass `Finsupp.single x a` is $a \cdot x$. -/
@[simp]
theorem mean_single (x : E) (a : ℝ) : mean (Finsupp.single x a) = a • x := by
  rw [mean_eq_linearCombination, Finsupp.linearCombination_single, id_eq]

/-- Mean of a pushforward `Finsupp.mapDomain g P` along an arbitrary map $g : X \to E$:
$\mu(\mathrm{mapDomain}\,g\,P) = \sum_{x \in \mathrm{supp}(P)} P(x)\,g(x)$. -/
theorem mean_mapDomain (g : X → E) (P : X →₀ ℝ) :
    mean (Finsupp.mapDomain g P) = P.sum (fun x a ↦ a • g x) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Linearity of expectation under $\mathbb{R}$-linear maps:
$\mu(\mathrm{mapDomain}\,f\,P) = f(\mu(P))$. -/
theorem mean_mapDomain_linearMap (f : E →ₗ[ℝ] F) (P : E →₀ ℝ) :
    mean (Finsupp.mapDomain f P) = f (mean P) := by
  rw [mean_mapDomain, mean_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun x _ ↦ (f.map_smul (P x) x).symm)

/-- Tower property (law of total expectation) for Markov linear extensions:
$\mu(\mathrm{linearCombination}\,\mathbb{R}\,K\,P) =
\sum_{x \in \mathrm{supp}(P)} P(x)\,\mu(K(x))$. -/
theorem mean_linearCombination (K : X → (E →₀ ℝ)) (P : X →₀ ℝ) :
    mean (Finsupp.linearCombination ℝ K P) = P.sum (fun x a ↦ a • mean (K x)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, mean_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [mean_smul]

/-- The mean $\mu(P)$ of any finitely supported probability distribution $P : E \to_0 \mathbb{R}$
lies in the convex hull $\mathrm{conv}(\mathrm{supp}(P))$. -/
theorem mean_mem_convexHull_support {P : E →₀ ℝ} (hP : P.IsProbMeasure) :
    mean P ∈ convexHull ℝ (P.support : Set E) := by
  have hsum : ∑ x ∈ P.support, P x = 1 := hP.mass_eq_one
  have hcm : P.support.centerMass P id = mean P := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    rfl
  rw [← hcm]
  exact P.support.centerMass_mem_convexHull (fun x _ ↦ hP.nonneg x)
    (hsum.symm ▸ zero_lt_one) (fun _ hx ↦ hx)

/-- If a finitely supported probability distribution $P : E \to_0 \mathbb{R}$ has support contained
in $S \subseteq E$, then $\mu(P) \in \mathrm{conv}(S)$. -/
theorem mean_mem_convexHull_of_support_subset {P : E →₀ ℝ} (hP : P.IsProbMeasure)
    {S : Set E} (hS : (P.support : Set E) ⊆ S) :
    mean P ∈ convexHull ℝ S :=
  convexHull_mono hS (mean_mem_convexHull_support hP)

/-- Every point $z \in \mathrm{conv}(S)$ in a real module $E$ can be represented as the mean of a
finitely supported probability distribution $R : E \to_0 \mathbb{R}$ with
$\mathrm{supp}(R) \subseteq S$. -/
theorem exists_isProbMeasure_support_subset_and_mean_eq_of_mem_convexHull
    {S : Set E} {z : E} (hz : z ∈ convexHull ℝ S) :
    ∃ R : E →₀ ℝ, R.IsProbMeasure ∧ (R.support : Set E) ⊆ S ∧ mean R = z := by
  rw [mem_convexHull_iff_exists_fintype] at hz
  obtain ⟨ι, _, w, p, hw₀, hw₁, hpS, hpz⟩ := hz
  let R : E →₀ ℝ := ∑ i : ι, Finsupp.single (p i) (w i)
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [isProbMeasure_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg (fun i _ ↦ ?_)
      by_cases hpy : y = p i
      · subst hpy
        simpa using hw₀ i
      · rw [Finsupp.single_eq_of_ne hpy]
    · rw [mass_sum]
      have hcongr : ∑ i : ι, (Finsupp.single (p i) (w i)).mass = ∑ i : ι, w i :=
        Finset.sum_congr rfl (fun i _ ↦ mass_single (p i) (w i))
      rw [hcongr, hw₁]
  · intro y hy
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hy
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hyp : y = p i := by
      by_contra hne
      exact hi (Finsupp.single_eq_of_ne hne)
    exact hyp ▸ hpS i
  · rw [mean_sum]
    have hcongr : ∑ i : ι, mean (Finsupp.single (p i) (w i)) = ∑ i : ι, w i • p i :=
      Finset.sum_congr rfl (fun i _ ↦ mean_single (p i) (w i))
    rw [hcongr, hpz]

/-- Finset specialization of convex-hull representation: every point
$z \in \mathrm{conv}(\uparrow S)$ is the mean of a finitely supported probability distribution
$R : E \to_0 \mathbb{R}$ with $R.\mathrm{support} \subseteq S$. -/
theorem exists_isProbMeasure_finset_support_subset_and_mean_eq
    {S : Finset E} {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    ∃ R : E →₀ ℝ, R.IsProbMeasure ∧ R.support ⊆ S ∧ mean R = z := by
  obtain ⟨R, hR, hsupp, hmean⟩ :=
    exists_isProbMeasure_support_subset_and_mean_eq_of_mem_convexHull hz
  exact ⟨R, hR, Finset.coe_subset.mp hsupp, hmean⟩

/-- Exact characterization of the convex hull $\mathrm{conv}(S)$ in a real module $E$ as the set of
means of finitely supported probability distributions supported on $S$. -/
theorem mem_convexHull_iff_exists_isProbMeasure {S : Set E} {z : E} :
    z ∈ convexHull ℝ S ↔
      ∃ R : E →₀ ℝ, R.IsProbMeasure ∧ (R.support : Set E) ⊆ S ∧ mean R = z :=
  ⟨exists_isProbMeasure_support_subset_and_mean_eq_of_mem_convexHull,
    fun ⟨_, hR, hsupp, hmean⟩ ↦ hmean ▸ mean_mem_convexHull_of_support_subset hR hsupp⟩

/-- Finset characterization of $\mathrm{conv}(\uparrow S)$ via finitely supported probability
distributions with support contained in $S$. -/
theorem finset_mem_convexHull_iff_exists_isProbMeasure {S : Finset E} {z : E} :
    z ∈ convexHull ℝ (S : Set E) ↔
      ∃ R : E →₀ ℝ, R.IsProbMeasure ∧ R.support ⊆ S ∧ mean R = z :=
  ⟨exists_isProbMeasure_finset_support_subset_and_mean_eq,
    fun ⟨_, hR, hsupp, hmean⟩ ↦
      hmean ▸ mean_mem_convexHull_of_support_subset hR (Finset.coe_subset.mpr hsupp)⟩

/-- First-coordinate projection of the mean on a product module $E \times F$:
$\mu(Q)_1 = \mu(\mathrm{mapDomain}\,\mathrm{fst}\,Q)$. -/
theorem fst_mean (Q : (E × F) →₀ ℝ) :
    (mean Q).1 = mean (Finsupp.mapDomain Prod.fst Q) :=
  (mean_mapDomain_linearMap (LinearMap.fst ℝ E F) Q).symm

/-- Second-coordinate projection of the mean on a product module $E \times F$:
$\mu(Q)_2 = \mu(\mathrm{mapDomain}\,\mathrm{snd}\,Q)$. -/
theorem snd_mean (Q : (E × F) →₀ ℝ) :
    (mean Q).2 = mean (Finsupp.mapDomain Prod.snd Q) :=
  (mean_mapDomain_linearMap (LinearMap.snd ℝ E F) Q).symm

/-- Explicit support-sum formula for the first coordinate of the mean on $E \times F$. -/
theorem fst_mean_eq_sum (Q : (E × F) →₀ ℝ) :
    (mean Q).1 = Q.sum (fun p a ↦ a • p.1) := by
  rw [fst_mean, mean_mapDomain]

/-- Explicit support-sum formula for the second coordinate of the mean on $E \times F$. -/
theorem snd_mean_eq_sum (Q : (E × F) →₀ ℝ) :
    (mean Q).2 = Q.sum (fun p a ↦ a • p.2) := by
  rw [snd_mean, mean_mapDomain]

/-- For a finitely supported distribution $Q$ on $E \times \mathbb{R}$ whose support has second
coordinate in $\{0, 1\}$, the second coordinate of $\mu(Q)$ equals $\Pr_Q[b = 1]$. -/
theorem snd_mean_eq_eventProb_of_support_zero_one {Q : (E × ℝ) →₀ ℝ}
    (hsupp : ∀ p ∈ Q.support, p.2 = 0 ∨ p.2 = 1) :
    (mean Q).2 = eventProb Q {p | p.2 = 1} := by
  classical
  rw [snd_mean_eq_sum, eventProb_eq_sum_ite, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  rcases hsupp p hp with hp0 | hp1
  · simp [hp0]
  · simp [hp1]

end Mean

/-! ### Statistical Distance -/

section StatDist

variable {X Y : Type*}

/-- The statistical distance (total variation distance)
$d_{\mathrm{TV}}(P, Q) := \frac{1}{2} \|P - Q\|_1 = \frac{1}{2} \sum_x |P(x) - Q(x)|$ between two
finitely supported real-valued functions $P, Q : X \to_0 \mathbb{R}$. -/
noncomputable def statDist (P Q : X →₀ ℝ) : ℝ := (1 / 2 : ℝ) * (P - Q).l1Norm

/-- Unfolding formula for `statDist`. -/
lemma statDist_def :
    (statDist : (X →₀ ℝ) → (X →₀ ℝ) → ℝ) = fun P Q ↦ (1 / 2 : ℝ) * (P - Q).l1Norm := by rfl

/-- Evaluation of `statDist` as half the $\ell^1$-distance. -/
@[grind =]
lemma statDist_eq_half_l1Norm_sub (P Q : X →₀ ℝ) :
    statDist P Q = (1 / 2 : ℝ) * (P - Q).l1Norm := by rfl

/-- Evaluation of `statDist` as half the support sum of $|P(x) - Q(x)|$. -/
lemma statDist_apply (P Q : X →₀ ℝ) :
    statDist P Q = (1 / 2 : ℝ) * (P - Q).sum (fun _ a ↦ |a|) := by
  rw [statDist_eq_half_l1Norm_sub, l1Norm_apply]

/-- The statistical distance from any $P$ to itself is zero. -/
@[simp]
theorem statDist_self (P : X →₀ ℝ) : statDist P P = 0 := by
  simp [statDist_eq_half_l1Norm_sub]

/-- Symmetry of statistical distance: $d_{\mathrm{TV}}(P, Q) = d_{\mathrm{TV}}(Q, P)$. -/
theorem statDist_comm (P Q : X →₀ ℝ) : statDist P Q = statDist Q P := by
  rw [statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub, l1Norm_sub_comm]

/-- Nonnegativity of statistical distance: $d_{\mathrm{TV}}(P, Q) \ge 0$. -/
theorem statDist_nonneg (P Q : X →₀ ℝ) : 0 ≤ statDist P Q :=
  mul_nonneg (by norm_num) (l1Norm_nonneg (P - Q))

/-- Statistical distance vanishes if and only if $P = Q$. -/
@[simp]
theorem statDist_eq_zero_iff (P Q : X →₀ ℝ) : statDist P Q = 0 ↔ P = Q := by
  rw [statDist_eq_half_l1Norm_sub, mul_eq_zero, l1Norm_eq_zero_iff, sub_eq_zero]
  norm_num

/-- Triangle inequality for statistical distance. -/
theorem statDist_triangle (P Q R : X →₀ ℝ) :
    statDist P R ≤ statDist P Q + statDist Q R := by
  rw [statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub]
  have hsub : P - R = (P - Q) + (Q - R) := by abel
  have htri : (P - R).l1Norm ≤ (P - Q).l1Norm + (Q - R).l1Norm := by
    rw [hsub]
    exact l1Norm_add_le (P - Q) (Q - R)
  linarith

/-- Overlap formula for statistical distance between finitely supported probability distributions:
$d_{\mathrm{TV}}(P, Q) = 1 - \mathrm{mass}(P \sqcap Q)$. -/
theorem statDist_eq_one_sub_inf_mass {P Q : X →₀ ℝ}
    (hP : P.IsProbMeasure) (hQ : Q.IsProbMeasure) :
    statDist P Q = 1 - (P ⊓ Q).mass := by
  rw [statDist_eq_half_l1Norm_sub, hP.l1Norm_sub_eq_two_sub_two_mul_inf hQ,
    l1Norm_eq_mass_of_nonneg (inf_nonneg hP.nonneg hQ.nonneg)]
  ring

/-- Overlap mass identity for finitely supported probability distributions:
$\mathrm{mass}(P \sqcap Q) = 1 - d_{\mathrm{TV}}(P, Q)$. -/
theorem inf_mass_eq_one_sub_statDist {P Q : X →₀ ℝ}
    (hP : P.IsProbMeasure) (hQ : Q.IsProbMeasure) :
    (P ⊓ Q).mass = 1 - statDist P Q := by
  linarith [statDist_eq_one_sub_inf_mass hP hQ]

/-- Statistical distance between finitely supported probability distributions is at most $1$. -/
theorem statDist_le_one {P Q : X →₀ ℝ}
    (hP : P.IsProbMeasure) (hQ : Q.IsProbMeasure) :
    statDist P Q ≤ 1 := by
  rw [statDist_eq_half_l1Norm_sub]
  linarith [hP.l1Norm_sub_le_two hQ]

/-- For finitely supported probability distributions $P$ and $Q$, $d_{\mathrm{TV}}(P, Q) = 1$ if
and only if $\mathrm{supp}(P)$ and $\mathrm{supp}(Q)$ are disjoint. -/
theorem statDist_eq_one_iff_disjoint_support {P Q : X →₀ ℝ}
    (hP : P.IsProbMeasure) (hQ : Q.IsProbMeasure) :
    statDist P Q = 1 ↔ Disjoint P.support Q.support := by
  rw [← hP.l1Norm_symmDiff_eq_two_iff_disjoint_support hQ, l1Norm_symmDiff,
    statDist_eq_half_l1Norm_sub]
  constructor <;> intro h <;> linarith

/-- Data-processing inequality for deterministic pushforwards:
$d_{\mathrm{TV}}(\mathrm{mapDomain}\,f\,P, \mathrm{mapDomain}\,f\,Q) \le d_{\mathrm{TV}}(P, Q)$. -/
theorem statDist_mapDomain_le (f : X → Y) (P Q : X →₀ ℝ) :
    statDist (Finsupp.mapDomain f P) (Finsupp.mapDomain f Q) ≤ statDist P Q := by
  rw [statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub, ← Finsupp.mapDomain_sub]
  linarith [l1Norm_mapDomain_le f (P - Q)]

/-- Pushforward along an injective map $f : X \to Y$ preserves statistical distance. -/
theorem statDist_mapDomain_of_injective {f : X → Y} (hf : Function.Injective f) (P Q : X →₀ ℝ) :
    statDist (Finsupp.mapDomain f P) (Finsupp.mapDomain f Q) = statDist P Q := by
  rw [statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub, ← Finsupp.mapDomain_sub,
    l1Norm_mapDomain_of_injective hf]

/-- Contraction of statistical distance under any $\ell^1$-contractive Markov kernel $K$. -/
theorem statDist_linearCombination_le {K : X → (Y →₀ ℝ)} (hK : ∀ x, (K x).l1Norm ≤ 1)
    (P Q : X →₀ ℝ) :
    statDist (Finsupp.linearCombination ℝ K P) (Finsupp.linearCombination ℝ K Q) ≤
      statDist P Q := by
  rw [statDist_eq_half_l1Norm_sub, statDist_eq_half_l1Norm_sub]
  linarith [l1Norm_linearCombination_sub_le hK P Q]

/-- On a countable measurable space $X$ with measurable singletons, `statDist` equals half the
measure-theoretic total variation distance `MeasureTheory.tvDist`. -/
theorem statDist_eq_half_tvDist [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P Q : X →₀ ℝ}
    (hP : P.IsProbMeasure) (hQ : Q.IsProbMeasure) :
    statDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist hP.toPMF.toMeasure hQ.toPMF.toMeasure := by
  rw [statDist_eq_half_l1Norm_sub, hP.tvDist_toMeasure_toPMF hQ]

end StatDist

/-! ### Translation and Shift Distance -/

section TranslateAndShiftDist

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Translate $(P + u)$ of a finitely supported function $P : G \to_0 \mathbb{R}$ by $u \in G$,
representing the distribution of $X + u$ when $X \sim P$, so $(P + u)(x) = P(x - u)$. -/
noncomputable def translate (u : G) (P : G →₀ ℝ) : G →₀ ℝ :=
  Finsupp.mapDomain (Equiv.addRight u) P

/-- Unfolding formula for `translate`. -/
lemma translate_def (u : G) (P : G →₀ ℝ) :
    translate u P = Finsupp.mapDomain (Equiv.addRight u) P := by rfl

/-- Pointwise evaluation of `translate`: $(P + u)(x) = P(x - u)$. -/
@[simp, grind =]
lemma translate_apply (u : G) (P : G →₀ ℝ) (x : G) :
    translate u P x = P (x - u) := by
  rw [translate_def, Finsupp.mapDomain_equiv_apply]
  exact congrArg P ((Equiv.symm_apply_eq (Equiv.addRight u)).mpr (sub_add_cancel x u).symm)

/-- Translating by $0 \in G$ acts as the identity on $G \to_0 \mathbb{R}$. -/
@[simp]
theorem translate_zero (P : G →₀ ℝ) : translate 0 P = P := by
  ext x
  simp

/-- Composition law for translations: $(P + u) + v = P + (u + v)$. -/
theorem translate_add (u v : G) (P : G →₀ ℝ) :
    translate v (translate u P) = translate (u + v) P := by
  ext x
  simp [sub_sub, add_comm]

/-- Translations by $u$ and $v$ commute on $G \to_0 \mathbb{R}$. -/
theorem translate_comm (u v : G) (P : G →₀ ℝ) :
    translate v (translate u P) = translate u (translate v P) := by
  rw [translate_add, translate_add, add_comm]

/-- Translating the zero finitely supported function yields $0$. -/
@[simp]
theorem translate_zero_finsupp (u : G) : translate u (0 : G →₀ ℝ) = 0 := by
  ext x
  simp

/-- Additivity of `translate` in the finitely supported function. -/
@[simp]
theorem translate_add_finsupp (u : G) (P Q : G →₀ ℝ) :
    translate u (P + Q) = translate u P + translate u Q := by
  ext x
  simp

/-- Scalar homogeneity of `translate` in the finitely supported function. -/
@[simp]
theorem translate_smul_finsupp (u : G) (c : ℝ) (P : G →₀ ℝ) :
    translate u (c • P) = c • translate u P := by
  ext x
  simp

/-- Negation compatibility of `translate`. -/
@[simp]
theorem translate_neg_finsupp (u : G) (P : G →₀ ℝ) :
    translate u (-P) = -translate u P := by
  ext x
  simp

/-- Subtraction compatibility of `translate`. -/
@[simp]
theorem translate_sub_finsupp (u : G) (P Q : G →₀ ℝ) :
    translate u (P - Q) = translate u P - translate u Q := by
  ext x
  simp

/-- Translating a point mass `Finsupp.single x a` by $u$ shifts its support point to $x + u$. -/
@[simp]
theorem translate_single (u x : G) (a : ℝ) :
    translate u (Finsupp.single x a) = Finsupp.single (x + u) a := by
  rw [translate_def, Finsupp.mapDomain_single]
  rfl

/-- Translation preserves total signed mass. -/
@[simp]
theorem mass_translate (u : G) (P : G →₀ ℝ) : (translate u P).mass = P.mass := by
  rw [translate_def, mass_mapDomain]

/-- Translation preserves the $\ell^1$-norm. -/
@[simp]
theorem l1Norm_translate (u : G) (P : G →₀ ℝ) : (translate u P).l1Norm = P.l1Norm := by
  rw [translate_def, l1Norm_mapDomain_of_injective (Equiv.injective _)]

/-- Pointwise nonnegativity is preserved under translation. -/
theorem translate_nonneg {P : G →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (u : G) (x : G) :
    0 ≤ translate u P x := by
  simpa using hP (x - u)

/-- Translating a finitely supported probability distribution yields a finitely supported
probability distribution. -/
theorem isProbMeasure_translate {P : G →₀ ℝ} (hP : P.IsProbMeasure) (u : G) :
    (translate u P).IsProbMeasure :=
  hP.mapDomain (Equiv.addRight u)

/-- Translation by $u \in G$ preserves and reflects `Finsupp.IsProbMeasure`. -/
theorem isProbMeasure_translate_iff (u : G) (P : G →₀ ℝ) :
    (translate u P).IsProbMeasure ↔ P.IsProbMeasure :=
  isProbMeasure_mapDomain_equiv_iff (Equiv.addRight u) P

/-- Characterization of the finite support of $P + u$: $x \in \mathrm{supp}(P + u)$ if and only if
$x - u \in \mathrm{supp}(P)$. -/
theorem mem_support_translate_iff (u : G) (P : G →₀ ℝ) (x : G) :
    x ∈ (translate u P).support ↔ x - u ∈ P.support := by
  simp [Finsupp.mem_support_iff]

/-- Simultaneous translation of both arguments preserves statistical distance. -/
theorem statDist_translate_right (u : G) (P Q : G →₀ ℝ) :
    statDist (translate u P) (translate u Q) = statDist P Q := by
  rw [translate_def, translate_def, statDist_mapDomain_of_injective (Equiv.injective _)]

/-- Group homomorphisms intertwine `translate` with `Finsupp.mapDomain`. -/
theorem mapDomain_addMonoidHom_translate (f : G →+ H) (u : G) (P : G →₀ ℝ) :
    Finsupp.mapDomain f (translate u P) = translate (f u) (Finsupp.mapDomain f P) := by
  rw [translate_def, translate_def, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have hcomp : (f ∘ Equiv.addRight u) = (Equiv.addRight (f u) ∘ f) := by
    ext x
    exact f.map_add x u
  rw [hcomp]

/-- The shift distance
$\Delta(P, u) := d_{\mathrm{TV}}(P, P + u) = \frac{1}{2}\sum_x |P(x) - P(x - u)|$
of a finitely supported function $P : G \to_0 \mathbb{R}$ at shift $u \in G$. -/
noncomputable def shiftDist (P : G →₀ ℝ) (u : G) : ℝ := statDist P (translate u P)

/-- Unfolding formula for `shiftDist`. -/
lemma shiftDist_def :
    (shiftDist : (G →₀ ℝ) → G → ℝ) = fun P u ↦ statDist P (translate u P) := by rfl

/-- Evaluation of `shiftDist` as `statDist P (translate u P)`. -/
@[grind =]
lemma shiftDist_eq_statDist_translate (P : G →₀ ℝ) (u : G) :
    shiftDist P u = statDist P (translate u P) := by rfl

/-- Evaluation of `shiftDist` as $\frac{1}{2}\|P - (P + u)\|_1$. -/
lemma shiftDist_eq_half_l1Norm_sub (P : G →₀ ℝ) (u : G) :
    shiftDist P u = (1 / 2 : ℝ) * (P - translate u P).l1Norm := by rfl

/-- Shift distance at $0 \in G$ vanishes. -/
@[simp]
theorem shiftDist_zero (P : G →₀ ℝ) : shiftDist P 0 = 0 := by
  simp [shiftDist_eq_statDist_translate]

/-- The zero finitely supported function has zero shift distance at every shift. -/
@[simp]
theorem shiftDist_zero_finsupp (u : G) : shiftDist (0 : G →₀ ℝ) u = 0 := by
  simp [shiftDist_eq_statDist_translate]

/-- Symmetry of shift distance under negating the shift vector:
$\Delta(P, -u) = \Delta(P, u)$. -/
theorem shiftDist_neg (P : G →₀ ℝ) (u : G) : shiftDist P (-u) = shiftDist P u := by
  rw [shiftDist_eq_statDist_translate, statDist_comm, ← statDist_translate_right u,
    translate_add, neg_add_cancel, translate_zero, shiftDist_eq_statDist_translate]

/-- Nonnegativity of shift distance: $\Delta(P, u) \ge 0$. -/
theorem shiftDist_nonneg (P : G →₀ ℝ) (u : G) : 0 ≤ shiftDist P u :=
  statDist_nonneg P (translate u P)

/-- Translation invariance of shift distance: $\Delta(P + v, u) = \Delta(P, u)$. -/
theorem shiftDist_translate (P : G →₀ ℝ) (v u : G) :
    shiftDist (translate v P) u = shiftDist P u := by
  rw [shiftDist_eq_statDist_translate, translate_comm, statDist_translate_right,
    shiftDist_eq_statDist_translate]

/-- Subadditivity of shift distance in the shift vector:
$\Delta(P, u + v) \le \Delta(P, u) + \Delta(P, v)$. -/
theorem shiftDist_add_le (P : G →₀ ℝ) (u v : G) :
    shiftDist P (u + v) ≤ shiftDist P u + shiftDist P v := by
  rw [shiftDist_eq_statDist_translate, ← translate_add]
  refine (statDist_triangle P (translate u P) (translate v (translate u P))).trans_eq ?_
  rw [← shiftDist_eq_statDist_translate, ← shiftDist_eq_statDist_translate, shiftDist_translate]

/-- Absolute scalar homogeneity of shift distance: $\Delta(cP, u) = |c|\,\Delta(P, u)$. -/
@[simp]
theorem shiftDist_smul (c : ℝ) (P : G →₀ ℝ) (u : G) :
    shiftDist (c • P) u = |c| * shiftDist P u := by
  rw [shiftDist_eq_half_l1Norm_sub, translate_smul_finsupp, ← smul_sub, l1Norm_smul,
    shiftDist_eq_half_l1Norm_sub]
  ring

/-- Shift distance does not increase under pushforward along an additive group homomorphism:
$\Delta(\mathrm{mapDomain}\,f\,P, f(u)) \le \Delta(P, u)$. -/
theorem shiftDist_mapDomain_addMonoidHom_le (f : G →+ H) (P : G →₀ ℝ) (u : G) :
    shiftDist (Finsupp.mapDomain f P) (f u) ≤ shiftDist P u := by
  rw [shiftDist_eq_statDist_translate, ← mapDomain_addMonoidHom_translate,
    shiftDist_eq_statDist_translate]
  exact statDist_mapDomain_le f P (translate u P)

/-- For any finitely supported probability distribution $P$, $\Delta(P, u) \le 1$. -/
theorem shiftDist_le_one {P : G →₀ ℝ} (hP : P.IsProbMeasure) (u : G) :
    shiftDist P u ≤ 1 :=
  statDist_le_one hP (isProbMeasure_translate hP u)

/-- Overlap mass identity for shift distance:
$\mathrm{mass}(P \sqcap (P + u)) = 1 - \Delta(P, u)$. -/
theorem inf_translate_mass_eq_one_sub_shiftDist {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (u : G) :
    (P ⊓ translate u P).mass = 1 - shiftDist P u :=
  inf_mass_eq_one_sub_statDist hP (isProbMeasure_translate hP u)

/-- Representation of shift distance via overlap mass:
$\Delta(P, u) = 1 - \mathrm{mass}(P \sqcap (P + u))$. -/
theorem shiftDist_eq_one_sub_inf_translate_mass {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (u : G) :
    shiftDist P u = 1 - (P ⊓ translate u P).mass :=
  statDist_eq_one_sub_inf_mass hP (isProbMeasure_translate hP u)

/-- Explicit overlap sum identity over the meet support:
$\sum_{x \in \mathrm{supp}(P \sqcap (P + u))} \min\{P(x), P(x - u)\} = 1 - \Delta(P, u)$. -/
theorem sum_min_translate_eq_one_sub_shiftDist {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (u : G) :
    ∑ x ∈ (P ⊓ translate u P).support, min (P x) (P (x - u)) = 1 - shiftDist P u := by
  rw [← inf_translate_mass_eq_one_sub_shiftDist hP u, mass_apply, Finsupp.sum]
  exact Finset.sum_congr rfl (fun x _ ↦ by simp)

/-- Overlap sum identity over any finite superset $S \supseteq \mathrm{supp}(P \sqcap (P + u))$
(in particular for $S = \mathrm{supp}(P)$):
$\sum_{x \in S} \min\{P(x), P(x - u)\} = 1 - \Delta(P, u)$. -/
theorem sum_min_translate_of_support_subset_eq_one_sub_shiftDist {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (u : G) {S : Finset G}
    (hS : (P ⊓ translate u P).support ⊆ S) :
    ∑ x ∈ S, min (P x) (P (x - u)) = 1 - shiftDist P u := by
  rw [← inf_translate_mass_eq_one_sub_shiftDist hP u, mass_apply,
    Finsupp.sum_of_support_subset (P ⊓ translate u P) hS _ (fun _ _ ↦ rfl)]
  exact Finset.sum_congr rfl (fun x _ ↦ by simp)

/-- Symmetric opposite-shift overlap identity:
$\mathrm{mass}((P - v) \sqcap (P + v)) = 1 - \Delta(P, v + v)$. -/
theorem inf_translate_neg_translate_mass_eq_one_sub_shiftDist {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (v : G) :
    (translate (-v) P ⊓ translate v P).mass = 1 - shiftDist P (v + v) := by
  have htr : translate v P = translate (v + v) (translate (-v) P) := by
    rw [translate_add, neg_add_cancel_left]
  rw [htr, inf_translate_mass_eq_one_sub_shiftDist (isProbMeasure_translate hP (-v)) (v + v),
    shiftDist_translate]

/-- For a finitely supported probability distribution $P$, $\Delta(P, u) = 1$ if and only if
$\mathrm{supp}(P)$ and $\mathrm{supp}(P + u)$ are disjoint. -/
theorem shiftDist_eq_one_iff_disjoint_support {P : G →₀ ℝ}
    (hP : P.IsProbMeasure) (u : G) :
    shiftDist P u = 1 ↔ Disjoint P.support (translate u P).support :=
  statDist_eq_one_iff_disjoint_support hP (isProbMeasure_translate hP u)

end TranslateAndShiftDist

section MeanTranslate

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Mean of a translated finitely supported function:
$\mu(P + u) = \mu(P) + \mathrm{mass}(P) \cdot u$. -/
theorem mean_translate (u : E) (P : E →₀ ℝ) :
    mean (translate u P) = mean P + P.mass • u := by
  rw [translate_def, mean_mapDomain]
  have hcongr : P.sum (fun x a ↦ a • Equiv.addRight u x) =
      (∑ x ∈ P.support, P x • x) + (∑ x ∈ P.support, P x • u) := by
    rw [Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ smul_add (P x) x u)
  have hmass_sum : ∑ x ∈ P.support, P x = P.mass := (mass_apply P).symm
  rw [hcongr, ← mean_apply, ← Finset.sum_smul, hmass_sum]

/-- Translating a finitely supported probability distribution by $u \in E$ shifts its mean by $u$:
$\mu(P + u) = \mu(P) + u$. -/
theorem mean_translate_of_isProbMeasure {P : E →₀ ℝ} (hP : P.IsProbMeasure) (u : E) :
    mean (translate u P) = mean P + u := by
  rw [mean_translate, hP.mass_eq_one, one_smul]

/-- Shift distance does not increase under pushforward along an $\mathbb{R}$-linear map:
$\Delta(\mathrm{mapDomain}\,f\,P, f(u)) \le \Delta(P, u)$. -/
theorem shiftDist_mapDomain_linearMap_le (f : E →ₗ[ℝ] F) (P : E →₀ ℝ) (u : E) :
    shiftDist (Finsupp.mapDomain f P) (f u) ≤ shiftDist P u :=
  shiftDist_mapDomain_addMonoidHom_le f.toAddMonoidHom P u

end MeanTranslate

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Intended-domain non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the two-point
uniform distribution $P = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_u$ along a nonzero vector $u$ is
a finitely supported probability distribution with $\mu(P) = \frac{1}{2}u$, intermediate shift
distance $\Delta(P, u) = \frac{1}{2} \in (0, 1)$, and disjoint-support saturation
$\Delta(P, 2u) = 1$. -/
theorem exists_probMeasure_euclideanSpace_shiftDist_half_and_one :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →₀ ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ P.IsProbMeasure ∧ mean P = (1 / 2 : ℝ) • u ∧
        shiftDist P u = 1 / 2 ∧ shiftDist P ((2 : ℝ) • u) = 1 := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let P : EuclideanSpace ℝ (Fin 2) →₀ ℝ :=
    (1 / 2 : ℝ) • Finsupp.single 0 1 + (1 / 2 : ℝ) • Finsupp.single u 1
  have hu0 : u 0 = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 : u 0 = 0 := by simp [h]
    linarith
  have hP : P.IsProbMeasure := by
    rw [isProbMeasure_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · have h1 := (isProbMeasure_single (0 : EuclideanSpace ℝ (Fin 2))).nonneg x
      have h2 := (isProbMeasure_single u).nonneg x
      simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [P, mass_add, mass_smul, mass_single]
      norm_num
  have hmean : mean P = (1 / 2 : ℝ) • u := by
    simp [P]
  have hP_zero : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → z ≠ u → P z = 0 := by
    intro z hz0 hzu
    simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hz0, Finsupp.single_eq_of_ne hzu, mul_zero, add_zero]
  have hP_zero_of_neg_coord :
      ∀ z : EuclideanSpace ℝ (Fin 2), z 0 < 0 → P z = 0 := by
    intro z hz
    refine hP_zero z (fun h ↦ ?_) (fun h ↦ ?_)
    · have hc : z 0 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      linarith
    · have hc : z 0 = 1 := by simpa [hu0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      linarith
  have hsing_u_zero : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ u →
      ((1 / 2 : ℝ) • Finsupp.single u (1 : ℝ)) z = 0 := by
    intro z hzu
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hzu, mul_zero]
  have hPu : P u = 1 / 2 := by
    simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hu_ne, Finsupp.single_eq_same, mul_zero, mul_one, zero_add]
  have hP0 : P 0 = 1 / 2 := by
    have h0u : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u := Ne.symm hu_ne
    simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne h0u, mul_one, mul_zero, add_zero]
  have hmeet_u : P ⊓ translate u P = (1 / 2 : ℝ) • Finsupp.single u 1 := by
    ext x
    simp only [Finsupp.inf_apply, translate_apply]
    by_cases hxu : x = u
    · subst hxu
      rw [sub_self, hPu, hP0, min_self]
      simp
    · rw [hsing_u_zero x hxu]
      by_cases hx0 : x = 0
      · subst hx0
        have hc : ((0 : EuclideanSpace ℝ (Fin 2)) - u) 0 = -1 := by simp [hu0]
        rw [hP_zero_of_neg_coord (0 - u) (by linarith)]
        exact inf_eq_right.mpr (hP.nonneg 0)
      · rw [hP_zero x hx0 hxu]
        exact inf_eq_left.mpr (hP.nonneg (x - u))
  have hshift_u : shiftDist P u = 1 / 2 := by
    rw [shiftDist_eq_one_sub_inf_translate_mass hP u, hmeet_u, mass_smul, mass_single]
    norm_num
  have hmeet_2u : P ⊓ translate ((2 : ℝ) • u) P = 0 := by
    ext x
    simp only [Finsupp.inf_apply, translate_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hx0 : x = 0
    · subst hx0
      have hc : ((0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • u) 0 = -(2 * 1) := by simp [hu0]
      rw [hP_zero_of_neg_coord (0 - (2 : ℝ) • u) (by linarith)]
      exact inf_eq_right.mpr (hP.nonneg 0)
    · by_cases hxu : x = u
      · subst hxu
        have hc : (u - (2 : ℝ) • u) 0 = 1 - 2 * 1 := by simp [hu0]
        rw [hP_zero_of_neg_coord (u - (2 : ℝ) • u) (by linarith)]
        exact inf_eq_right.mpr (hP.nonneg u)
      · rw [hP_zero x hx0 hxu]
        exact inf_eq_left.mpr (hP.nonneg (x - (2 : ℝ) • u))
  have hshift_2u : shiftDist P ((2 : ℝ) • u) = 1 := by
    rw [shiftDist_eq_one_sub_inf_translate_mass hP ((2 : ℝ) • u), hmeet_2u, mass_zero, sub_zero]
  exact ⟨P, u, hu_ne, hP, hmean, hshift_u, hshift_2u⟩

end Witnesses

end Papers.arxiv_2609_20979
