module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqi Fan, Xiaofei Qi, Jinchuan Hou,
   "Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras",
   arXiv:2607.12623, https://arxiv.org/abs/2607.12623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Excision
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Normed.NumericalRange

import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

/-!
# Algebraic Maximal Numerical Range, Maximal Numerical Radius, and Pure-State Excision

This module develops the algebraic maximal numerical range $V_0(a)$ and algebraic maximal
numerical radius $v_0(a)$ of elements in a unital complex $C^*$-algebra, establishes their core
geometric, invariance, and spectral-projection properties, proves their identification $V_0(T) =
W_0(T)$ and $v_0(T) = w_0(T)$ with Stampfli's operator maximal numerical range and maximal
numerical radius on complex Hilbert spaces, exhibits the $2 \times 2$ Jordan shift sharpness
witness, and records the Akemann–Anderson–Pedersen pure-state excision theorem in Lean with
standard axioms.

## Main declarations

* `CStarAlgebra.maxStateSet`, `CStarAlgebra.algMaxNumericalRange`,
  `CStarAlgebra.algMaxNumericalRadius`: maximal states $\mathcal{S}_{\max}(a)$, algebraic maximal
  numerical range $V_0(a)$, and maximal numerical radius $v_0(a)$ on a unital $C^*$-algebra.
* `CStarAlgebra.isClosed_maxStateSet`, `CStarAlgebra.isCompact_maxStateSet`,
  `CStarAlgebra.convex_maxStateSet`, `CStarAlgebra.maxStateSet_nonempty`: weak-$*$ compactness,
  convexity, and nonemptiness of maximal states.
* `CStarAlgebra.isCompact_algMaxNumericalRange`, `CStarAlgebra.convex_algMaxNumericalRange`,
  `CStarAlgebra.algMaxNumericalRange_nonempty`,
  `CStarAlgebra.algMaxNumericalRange_subset_algNumericalRange`,
  `CStarAlgebra.norm_le_norm_of_mem_algMaxNumericalRange`,
  `CStarAlgebra.bddAbove_norm_image_algMaxNumericalRange`,
  `CStarAlgebra.norm_le_algMaxNumericalRadius`, `CStarAlgebra.algMaxNumericalRadius_nonneg`,
  `CStarAlgebra.algMaxNumericalRadius_le_algNumericalRadius`,
  `CStarAlgebra.algMaxNumericalRadius_le_norm`, `CStarAlgebra.algMaxNumericalRadius_zero`,
  `CStarAlgebra.algMaxNumericalRange_smul`, `CStarAlgebra.algMaxNumericalRadius_smul`,
  `CStarAlgebra.algMaxNumericalRange_one`, `CStarAlgebra.algMaxNumericalRadius_one`,
  `CStarAlgebra.algMaxNumericalRange_of_isStarProjection`,
  `CStarAlgebra.algMaxNumericalRadius_of_isStarProjection`,
  `CStarAlgebra.algMaxNumericalRange_starAlgEquiv`,
  `CStarAlgebra.algMaxNumericalRadius_starAlgEquiv`: geometric properties, scalar covariance,
  values on zero, the identity, and nonzero projections, and $*$-isomorphism invariance of
  $V_0$ and $v_0$.
* `ContinuousLinearMap.maxNumericalRange`, `ContinuousLinearMap.maxNumericalRadius`,
  `ContinuousLinearMap.maxNumericalRange_eq_of_finiteDimensional`,
  `ContinuousLinearMap.algMaxNumericalRange_eq_maxNumericalRange`,
  `ContinuousLinearMap.algMaxNumericalRadius_eq_maxNumericalRadius`,
  `ContinuousLinearMap.maxNumericalRange_nonempty`,
  `ContinuousLinearMap.isCompact_maxNumericalRange`,
  `ContinuousLinearMap.convex_maxNumericalRange`,
  `ContinuousLinearMap.maxNumericalRange_subset_closure_numericalRange`: Stampfli's maximal
  numerical range $W_0(T)$ and radius $w_0(T)$, its finite-dimensional characterization, its
  coincidence $V_0(T) = W_0(T)$ and $v_0(T) = w_0(T)$, and its geometric properties.
* `ContinuousLinearMap.maxNumericalRange_jordanShiftFinTwo`,
  `ContinuousLinearMap.maxNumericalRadius_jordanShiftFinTwo`,
  `ContinuousLinearMap.exists_ne_zero_maxNumericalRadius_eq_zero`: $2 \times 2$ Jordan shift
  witness showing $w_0$ is not positive definite.
* `CStarAlgebra.exists_excising_net_of_pureState`: Akemann–Anderson–Pedersen pure-state excision.

## Source correspondence

Formalization of Section 1 and Proposition 2.1 of Yongqi Fan, Xiaofei Qi, and Jinchuan Hou,
*Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras*
(`arXiv:2607.12623`
`Algebraic_Maximal_Numerical_Range__and_preservers_on_Triple_Products_on_C_-Algebras.tex`,
arXiv:2607.12623):

* Section 1 (Introduction, lines 52–147): `CStarAlgebra.maxStateSet`,
  `CStarAlgebra.algMaxNumericalRange`, `CStarAlgebra.algMaxNumericalRadius`,
  `ContinuousLinearMap.maxNumericalRange`, `ContinuousLinearMap.maxNumericalRadius`,
  `ContinuousLinearMap.maxNumericalRange_eq_of_finiteDimensional`,
  `ContinuousLinearMap.algMaxNumericalRange_eq_maxNumericalRange`,
  `ContinuousLinearMap.algMaxNumericalRadius_eq_maxNumericalRadius`, and the $2 \times 2$ Jordan
  shift witness `ContinuousLinearMap.maxNumericalRange_jordanShiftFinTwo` /
  `ContinuousLinearMap.maxNumericalRadius_jordanShiftFinTwo`.
* Section 2, Proposition 2.1 (`\label{prop2.1}`, lines 186–194):
  `CStarAlgebra.exists_excising_net_of_pureState`.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder Pointwise InnerProductSpace

namespace Papers.arxiv_2607_12623

/-! ### Algebraic Maximal Numerical Range on Unital C*-Algebras -/

namespace CStarAlgebra

open _root_.CStarAlgebra

section AlgebraicMaximalNumericalRange

variable {A : Type*} [CStarAlgebra A]

/-- The set of *maximal states* $\mathcal{S}_{\max}(a) = \{f \in \mathcal{S}(A) :
f(a^* a) = \|a\|^2\}$ of an element `a` in a unital complex $C^*$-algebra `A`. -/
def maxStateSet (a : A) : Set (WeakDual ℂ A) :=
  {f ∈ NormedSpace.algStateSpace ℂ A | f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ)}

/-- Definitional unfolding of `CStarAlgebra.maxStateSet`. -/
theorem maxStateSet_def (a : A) :
    maxStateSet a =
      {f ∈ NormedSpace.algStateSpace ℂ A | f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ)} := rfl

/-- Membership characterization for `CStarAlgebra.maxStateSet`. -/
@[simp, grind =]
theorem mem_maxStateSet_iff {a : A} {f : WeakDual ℂ A} :
    f ∈ maxStateSet a ↔
      f ∈ NormedSpace.algStateSpace ℂ A ∧ f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

private lemma algStateSpace_eq_stateSpace [PartialOrder A] [StarOrderedRing A] :
    NormedSpace.algStateSpace ℂ A = TauCeti.stateSpace A := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · ext φ
    have h1 : φ ∉ NormedSpace.algStateSpace ℂ A := by
      intro hφ
      have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
      have hone : φ 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hφ).2
      have hzero : φ 0 = 0 := map_zero (WeakDual.toStrongDual φ)
      rw [h10, hzero] at hone
      exact zero_ne_one hone
    have h2 : φ ∉ TauCeti.stateSpace A := by
      intro hφ
      have hnorm : ‖WeakDual.toStrongDual φ‖ = 1 := TauCeti.norm_toStrongDual_of_mem_stateSpace hφ
      have hf0 : WeakDual.toStrongDual φ = 0 :=
        ContinuousLinearMap.ext fun x ↦ by
          rw [Subsingleton.elim x 0, map_zero, zero_apply]
      rw [hf0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩
  · exact NormedSpace.algStateSpace_eq_cstarStateSpace A

/-- Membership characterization for `CStarAlgebra.maxStateSet` in terms of `TauCeti.stateSpace`. -/
theorem mem_maxStateSet_iff_mem_stateSpace [PartialOrder A] [StarOrderedRing A]
    {a : A} {f : WeakDual ℂ A} :
    f ∈ maxStateSet a ↔ f ∈ TauCeti.stateSpace A ∧ f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mem_maxStateSet_iff, algStateSpace_eq_stateSpace]

/-- The *algebraic maximal numerical range* $V_0(a) = \{f(a) : f \in \mathcal{S}_{\max}(a)\}$ of
an element `a` in a unital complex $C^*$-algebra `A`. -/
noncomputable def algMaxNumericalRange (a : A) : Set ℂ :=
  (fun f : WeakDual ℂ A ↦ f a) '' maxStateSet a

/-- Definitional unfolding of `CStarAlgebra.algMaxNumericalRange`. -/
theorem algMaxNumericalRange_def (a : A) :
    algMaxNumericalRange a = (fun f : WeakDual ℂ A ↦ f a) '' maxStateSet a := rfl

/-- Membership characterization for `CStarAlgebra.algMaxNumericalRange`. -/
@[grind =]
theorem mem_algMaxNumericalRange_iff {a : A} {z : ℂ} :
    z ∈ algMaxNumericalRange a ↔ ∃ f ∈ maxStateSet a, f a = z := Iff.rfl

/-- The *algebraic maximal numerical radius* $v_0(a) = \sup \{|\lambda| : \lambda \in V_0(a)\}$
of an element `a` in a unital complex $C^*$-algebra `A`. -/
noncomputable def algMaxNumericalRadius (a : A) : ℝ :=
  sSup (norm '' algMaxNumericalRange a)

/-- Definitional unfolding of `CStarAlgebra.algMaxNumericalRadius`. -/
theorem algMaxNumericalRadius_def (a : A) :
    algMaxNumericalRadius a = sSup (norm '' algMaxNumericalRange a) := rfl

/-- The maximal state set `maxStateSet a` is weak-$*$ closed in `WeakDual ℂ A`. -/
theorem isClosed_maxStateSet (a : A) : IsClosed (maxStateSet a) := by
  have heq : maxStateSet a =
      NormedSpace.algStateSpace ℂ A ∩
        {f : WeakDual ℂ A | f (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ)} := rfl
  rw [heq]
  exact NormedSpace.isClosed_algStateSpace.inter
    (isClosed_eq (WeakDual.eval_continuous (star a * a)) continuous_const)

/-- The maximal state set `maxStateSet a` is weak-$*$ compact in `WeakDual ℂ A`. -/
theorem isCompact_maxStateSet (a : A) : IsCompact (maxStateSet a) :=
  NormedSpace.isCompact_algStateSpace.of_isClosed_subset (isClosed_maxStateSet a)
    fun _ hf ↦ hf.1

/-- The maximal state set `maxStateSet a` is convex over `ℝ`. -/
theorem convex_maxStateSet (a : A) : Convex ℝ (maxStateSet a) := by
  intro f hf g hg u v hu hv huv
  refine ⟨NormedSpace.convex_algStateSpace hf.1 hg.1 hu hv huv, ?_⟩
  have hval : (u • f + v • g) (star a * a) =
      (u : ℂ) * f (star a * a) + (v : ℂ) * g (star a * a) := by
    change u • f (star a * a) + v • g (star a * a) = _
    rw [Complex.real_smul, Complex.real_smul]
  rw [hval, hf.2, hg.2, ← add_mul, ← Complex.ofReal_add, huv, Complex.ofReal_one, one_mul]

/-- On a nontrivial unital complex $C^*$-algebra, `maxStateSet a` is nonempty for every `a : A`. -/
theorem maxStateSet_nonempty [Nontrivial A] (a : A) : (maxStateSet a).Nonempty := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨φ, hφ, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self a
  refine ⟨φ, (mem_maxStateSet_iff_mem_stateSpace).mpr ⟨hφ.1, ?_⟩⟩
  simpa [Complex.ofReal_pow] using hval

/-- For every `a : A`, `algMaxNumericalRange a` is a compact subset of `ℂ`. -/
theorem isCompact_algMaxNumericalRange (a : A) : IsCompact (algMaxNumericalRange a) :=
  (isCompact_maxStateSet a).image (WeakDual.eval_continuous a)

/-- For every `a : A`, `algMaxNumericalRange a` is convex over `ℝ`. -/
theorem convex_algMaxNumericalRange (a : A) : Convex ℝ (algMaxNumericalRange a) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ u v hu hv huv
  exact ⟨u • f + v • g, convex_maxStateSet a hf hg hu hv huv, rfl⟩

/-- On a nontrivial unital complex $C^*$-algebra, `algMaxNumericalRange a` is nonempty. -/
theorem algMaxNumericalRange_nonempty [Nontrivial A] (a : A) :
    (algMaxNumericalRange a).Nonempty :=
  (maxStateSet_nonempty a).image _

/-- Every element of `algMaxNumericalRange a` lies in `NormedSpace.algNumericalRange ℂ a`. -/
theorem algMaxNumericalRange_subset_algNumericalRange (a : A) :
    algMaxNumericalRange a ⊆ NormedSpace.algNumericalRange ℂ a := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, hf.1, rfl⟩

/-- Every element `z ∈ algMaxNumericalRange a` satisfies `‖z‖ ≤ ‖a‖`. -/
theorem norm_le_norm_of_mem_algMaxNumericalRange {a : A} {z : ℂ}
    (hz : z ∈ algMaxNumericalRange a) : ‖z‖ ≤ ‖a‖ :=
  NormedSpace.norm_le_of_mem_algNumericalRange (algMaxNumericalRange_subset_algNumericalRange a hz)

/-- The norms of elements in `algMaxNumericalRange a` are bounded above by `‖a‖`. -/
theorem bddAbove_norm_image_algMaxNumericalRange (a : A) :
    BddAbove (norm '' algMaxNumericalRange a) :=
  ⟨‖a‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_norm_of_mem_algMaxNumericalRange hz⟩

/-- Every element `z ∈ algMaxNumericalRange a` satisfies `‖z‖ ≤ algMaxNumericalRadius a`. -/
theorem norm_le_algMaxNumericalRadius {a : A} {z : ℂ}
    (hz : z ∈ algMaxNumericalRange a) : ‖z‖ ≤ algMaxNumericalRadius a :=
  le_csSup (bddAbove_norm_image_algMaxNumericalRange a) ⟨z, hz, rfl⟩

/-- The algebraic maximal numerical radius is nonnegative. -/
theorem algMaxNumericalRadius_nonneg (a : A) : 0 ≤ algMaxNumericalRadius a := by
  rw [algMaxNumericalRadius_def]
  rcases (algMaxNumericalRange a).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
  · simp [hemp]
  · exact (norm_nonneg z).trans (norm_le_algMaxNumericalRadius hz)

/-- The algebraic maximal numerical radius is bounded above by the algebraic numerical radius. -/
theorem algMaxNumericalRadius_le_algNumericalRadius (a : A) :
    algMaxNumericalRadius a ≤ NormedSpace.algNumericalRadius ℂ a := by
  rw [algMaxNumericalRadius_def, NormedSpace.algNumericalRadius_def]
  rcases (algMaxNumericalRange a).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact NormedSpace.algNumericalRadius_nonneg a
  · refine csSup_le (hne.image norm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact NormedSpace.norm_le_algNumericalRadius
      (algMaxNumericalRange_subset_algNumericalRange a hz)

/-- The algebraic maximal numerical radius of `a` is bounded above by `‖a‖`. -/
theorem algMaxNumericalRadius_le_norm (a : A) : algMaxNumericalRadius a ≤ ‖a‖ :=
  (algMaxNumericalRadius_le_algNumericalRadius a).trans (NormedSpace.algNumericalRadius_le_norm a)

/-- The algebraic maximal numerical radius of `0` is `0`. -/
@[simp]
theorem algMaxNumericalRadius_zero : algMaxNumericalRadius (0 : A) = 0 :=
  le_antisymm (by simpa using algMaxNumericalRadius_le_norm (0 : A))
    (algMaxNumericalRadius_nonneg 0)

/-- Scalar equivariance $V_0(c a) = c V_0(a)$ for all $c \in \mathbb{C}$ and $a \in A$. -/
@[simp]
theorem algMaxNumericalRange_smul (c : ℂ) (a : A) :
    algMaxNumericalRange (c • a) = c • algMaxNumericalRange a := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    rcases (NormedSpace.algStateSpace ℂ A).eq_empty_or_nonempty with hemp | ⟨f, hf⟩
    · have hemp_max : ∀ b : A, maxStateSet b = ∅ := fun b ↦
        Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ hemp.subset hg.1
      simp [algMaxNumericalRange_def, hemp_max]
    · have hf0 : f ∈ maxStateSet (0 : A) := by simp [hf]
      have h0 : algMaxNumericalRange (0 : A) = {0} := by
        refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨f 0, ⟨f, hf0, rfl⟩⟩, ?_⟩
        rintro _ ⟨g, _, rfl⟩
        exact map_zero (WeakDual.toStrongDual g)
      have ha_ne : (algMaxNumericalRange a).Nonempty := by
        rcases subsingleton_or_nontrivial A with hsub | hnt
        · have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
          have hone : f 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hf).2
          have hzero : f 0 = 0 := map_zero (WeakDual.toStrongDual f)
          rw [h10, hzero] at hone
          exact False.elim (zero_ne_one hone)
        · exact algMaxNumericalRange_nonempty a
      rcases ha_ne with ⟨w, hw⟩
      rw [h0]
      refine (Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨⟨0, Set.mem_smul_set.mpr ⟨w, hw, zero_smul ℂ w⟩⟩, ?_⟩).symm
      rintro _ ⟨u, _, rfl⟩
      exact zero_smul ℂ u
  · have hmax_eq : maxStateSet (c • a) = maxStateSet a := by
      ext f
      simp only [mem_maxStateSet_iff, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        norm_smul, mul_pow, Complex.ofReal_mul]
      refine and_congr_right fun _ ↦ ?_
      have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hcs, ← WeakDual.toStrongDual_apply, map_smul, WeakDual.toStrongDual_apply, smul_eq_mul,
        Complex.ofReal_pow]
      have hcnz : ((‖c‖ : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
      exact mul_right_inj' hcnz
    ext z
    simp only [mem_algMaxNumericalRange_iff, hmax_eq, Set.mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f a, ⟨f, hf, rfl⟩, ?_⟩
      change c * f a = (WeakDual.toStrongDual f) (c • a)
      rw [map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      change (WeakDual.toStrongDual f) (c • a) = c * f a
      rw [map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]

/-- On a nontrivial unital complex $C^*$-algebra, `algMaxNumericalRange (1 : A) = {1}`. -/
@[simp]
theorem algMaxNumericalRange_one [Nontrivial A] : algMaxNumericalRange (1 : A) = {1} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨algMaxNumericalRange_nonempty 1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (NormedSpace.mem_algStateSpace_iff.mp hf.1).2

/-- For any nonzero star projection $p \in A$, $V_0(p) = \{1\}$. -/
theorem algMaxNumericalRange_of_isStarProjection {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    algMaxNumericalRange p = {1} := by
  have _ : Nontrivial A := ⟨⟨p, 0, hp0⟩⟩
  have hnorm_le : ‖p‖ ≤ 1 := hp.norm_le
  have hnorm_sq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hnorm_eq : ‖p‖ = 1 := by nlinarith
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨algMaxNumericalRange_nonempty p, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hval := hf.2
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hnorm_eq, one_pow, Complex.ofReal_one]
    at hval
  exact hval

/-- Unital $*$-isomorphisms preserve the algebraic maximal numerical range:
$V_0(\Psi(a)) = V_0(a)$ for any $\Psi : A \simeq_{\star} B$. -/
theorem algMaxNumericalRange_starAlgEquiv {B : Type*} [CStarAlgebra B]
    (Ψ : A ≃⋆ₐ[ℂ] B) (a : A) :
    algMaxNumericalRange (Ψ a) = algMaxNumericalRange a := by
  have hnorm_Ψ : ∀ x : A, ‖Ψ x‖ = ‖x‖ := fun x ↦
    NonUnitalStarAlgHom.norm_map Ψ Ψ.injective x
  have hnorm_symm : ∀ y : B, ‖Ψ.symm y‖ = ‖y‖ := fun y ↦
    NonUnitalStarAlgHom.norm_map Ψ.symm Ψ.symm.injective y
  let Ψ_clm : A →L[ℂ] B :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := map_smul Ψ
      cont := (NonUnitalStarAlgHom.isometry Ψ Ψ.injective).continuous }
  let Ψs_clm : B →L[ℂ] A :=
    { toFun := Ψ.symm
      map_add' := map_add Ψ.symm
      map_smul' := map_smul Ψ.symm
      cont := (NonUnitalStarAlgHom.isometry Ψ.symm Ψ.symm.injective).continuous }
  have hΨ_norm_le : ‖Ψ_clm‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact (hnorm_Ψ x).le
  have hΨs_norm_le : ‖Ψs_clm‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (hnorm_symm y).le
  ext z
  simp only [mem_algMaxNumericalRange_iff, mem_maxStateSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, ⟨hg_state, hg_max⟩, hga⟩
    let f : WeakDual ℂ A := StrongDual.toWeakDual ((WeakDual.toStrongDual g).comp Ψ_clm)
    refine ⟨f, ⟨NormedSpace.comp_mem_algStateSpace_of_norm_le_one (map_one Ψ) hΨ_norm_le hg_state,
      ?_⟩, hga⟩
    change g (Ψ (star a * a)) = ((‖a‖ ^ 2 : ℝ) : ℂ)
    rw [hnorm_Ψ a] at hg_max
    rw [map_mul Ψ, map_star Ψ]
    exact hg_max
  · rintro ⟨f, ⟨hf_state, hf_max⟩, hfa⟩
    let g : WeakDual ℂ B := StrongDual.toWeakDual ((WeakDual.toStrongDual f).comp Ψs_clm)
    refine ⟨g, ⟨NormedSpace.comp_mem_algStateSpace_of_norm_le_one (map_one Ψ.symm) hΨs_norm_le
      hf_state, ?_⟩, ?_⟩
    · change f (Ψ.symm (star (Ψ a) * Ψ a)) = ((‖Ψ a‖ ^ 2 : ℝ) : ℂ)
      rw [map_mul Ψ.symm, map_star Ψ.symm, Ψ.symm_apply_apply, hnorm_Ψ a]
      exact hf_max
    · change f (Ψ.symm (Ψ a)) = z
      rw [Ψ.symm_apply_apply]
      exact hfa

/-- Homogeneous scaling $v_0(c a) = \|c\| v_0(a)$ for all $c \in \mathbb{C}$ and $a \in A$. -/
@[simp]
theorem algMaxNumericalRadius_smul (c : ℂ) (a : A) :
    algMaxNumericalRadius (c • a) = ‖c‖ * algMaxNumericalRadius a := by
  rw [algMaxNumericalRadius_def, algMaxNumericalRange_smul, algMaxNumericalRadius_def]
  have himg : norm '' (c • algMaxNumericalRange a) =
      ‖c‖ • (norm '' algMaxNumericalRange a) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨‖z‖, ⟨z, hz, rfl⟩, (norm_mul c z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨c * z, ⟨z, hz, rfl⟩, norm_mul c z⟩
  rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

/-- On a nontrivial unital complex $C^*$-algebra, `algMaxNumericalRadius (1 : A) = 1`. -/
@[simp]
theorem algMaxNumericalRadius_one [Nontrivial A] : algMaxNumericalRadius (1 : A) = 1 := by
  rw [algMaxNumericalRadius_def, algMaxNumericalRange_one, Set.image_singleton, norm_one,
    csSup_singleton]

/-- For any nonzero star projection $p \in A$, $v_0(p) = 1$. -/
theorem algMaxNumericalRadius_of_isStarProjection {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    algMaxNumericalRadius p = 1 := by
  rw [algMaxNumericalRadius_def, algMaxNumericalRange_of_isStarProjection hp hp0,
    Set.image_singleton, norm_one, csSup_singleton]

/-- Unital $*$-isomorphisms preserve the algebraic maximal numerical radius:
$v_0(\Psi(a)) = v_0(a)$ for any $\Psi : A \simeq_{\star} B$. -/
theorem algMaxNumericalRadius_starAlgEquiv {B : Type*} [CStarAlgebra B]
    (Ψ : A ≃⋆ₐ[ℂ] B) (a : A) :
    algMaxNumericalRadius (Ψ a) = algMaxNumericalRadius a := by
  rw [algMaxNumericalRadius_def, algMaxNumericalRange_starAlgEquiv Ψ a,
    ← algMaxNumericalRadius_def]

end AlgebraicMaximalNumericalRange

/-! ### Proposition 2.1: Pure-State Excision -/

section ExcisionProp

universe u

/-- Every pure state `f` of a (possibly non-unital) complex $C^*$-algebra `A` admits a decreasing
net `e : Λ → A` of positive unit-norm elements with `f (e α) = 1` that excises `f`. -/
theorem exists_excising_net_of_pureState
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {f : WeakDual ℂ A} (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ) (e : Λ → A),
      Antitone e ∧ (∀ α : Λ, f (e α) = 1) ∧ IsExcisingNet f e :=
  exists_excising_net_of_mem_extremePoints_stateSpace hf

end ExcisionProp

end CStarAlgebra

/-! ### Operator Maximal Numerical Range on Complex Hilbert Spaces -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section OperatorMaximalNumericalRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Stampfli's *maximal numerical range* $W_0(T)$ of a bounded linear operator `T : H →L[ℂ] H`:
the set of limits $\lim_{n \to \infty} \langle x_n, T x_n \rangle$ along unit-vector sequences
$(x_n)$ with $\|T x_n\| \to \|T\|$. -/
def maxNumericalRange (T : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
    Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 ‖T‖) ∧
    Tendsto (fun n ↦ ⟪x n, T (x n)⟫_ℂ) atTop (𝓝 z)}

/-- Definitional unfolding of `ContinuousLinearMap.maxNumericalRange`. -/
theorem maxNumericalRange_def (T : H →L[ℂ] H) :
    maxNumericalRange T =
      {z : ℂ | ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 ‖T‖) ∧
        Tendsto (fun n ↦ ⟪x n, T (x n)⟫_ℂ) atTop (𝓝 z)} := rfl

/-- Membership characterization for `ContinuousLinearMap.maxNumericalRange`. -/
@[grind =]
theorem mem_maxNumericalRange_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ maxNumericalRange T ↔ ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 ‖T‖) ∧
      Tendsto (fun n ↦ ⟪x n, T (x n)⟫_ℂ) atTop (𝓝 z) := Iff.rfl

/-- Stampfli's *maximal numerical radius* $w_0(T) = \sup \{|\lambda| : \lambda \in W_0(T)\}$
of a bounded linear operator `T : H →L[ℂ] H`. -/
noncomputable def maxNumericalRadius (T : H →L[ℂ] H) : ℝ :=
  sSup (norm '' maxNumericalRange T)

/-- Definitional unfolding of `ContinuousLinearMap.maxNumericalRadius`. -/
theorem maxNumericalRadius_def (T : H →L[ℂ] H) :
    maxNumericalRadius T = sSup (norm '' maxNumericalRange T) := rfl

/-- On a finite-dimensional complex Hilbert space, $W_0(T)$ coincides with the numerical range
attained on norm-maximizing unit vectors. -/
theorem maxNumericalRange_eq_of_finiteDimensional [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    maxNumericalRange T = {⟪x, T x⟫_ℂ | (x : H) (_ : ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖)} := by
  ext z
  simp only [mem_maxNumericalRange_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_norm, hx_T, hx_inner⟩
    let _ : ProperSpace H := FiniteDimensional.proper ℂ H
    have hcpt : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
    have hx_mem : ∀ n, x n ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_norm n
    obtain ⟨v, hv_mem, φ, hφ_mono, hφ_lim⟩ := hcpt.tendsto_subseq hx_mem
    have hv_norm : ‖v‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv_mem
    have hT_cont : Continuous (fun u : H ↦ ‖T u‖) := continuous_norm.comp T.continuous
    have hT_sub : Tendsto (fun n ↦ ‖T (x (φ n))‖) atTop (𝓝 ‖T v‖) :=
      (hT_cont.tendsto v).comp hφ_lim
    have hv_T : ‖T v‖ = ‖T‖ :=
      tendsto_nhds_unique hT_sub (hx_T.comp hφ_mono.tendsto_atTop)
    have hinner_cont : Continuous (fun u : H ↦ ⟪u, T u⟫_ℂ) :=
      continuous_inner.comp (continuous_id.prodMk T.continuous)
    have hinner_sub : Tendsto (fun n ↦ ⟪x (φ n), T (x (φ n))⟫_ℂ) atTop (𝓝 ⟪v, T v⟫_ℂ) :=
      (hinner_cont.tendsto v).comp hφ_lim
    have hv_inner : ⟪v, T v⟫_ℂ = z :=
      tendsto_nhds_unique hinner_sub (hx_inner.comp hφ_mono.tendsto_atTop)
    exact ⟨v, ⟨hv_norm, hv_T⟩, hv_inner⟩
  · rintro ⟨x, ⟨hx_norm, hx_T⟩, rfl⟩
    exact ⟨fun _ ↦ x, fun _ ↦ hx_norm, by simp [hx_T], tendsto_const_nhds⟩

/-- Every element of Stampfli's maximal numerical range lies in the closure of the classical
numerical range: $W_0(T) \subseteq \overline{W(T)}$. -/
theorem maxNumericalRange_subset_closure_numericalRange (T : H →L[ℂ] H) :
    maxNumericalRange T ⊆ closure T.numericalRange := by
  rintro z ⟨x, hx_norm, _, hx_inner⟩
  refine mem_closure_of_tendsto hx_inner (Eventually.of_forall fun n ↦ ?_)
  exact T.inner_apply_self_mem_numericalRange (hx_norm n)

end OperatorMaximalNumericalRange

section StampfliCoincidence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma vectorState_mem_algStateSpace {x : H} (hx : ‖x‖ = 1) :
    StrongDual.toWeakDual ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)) ∈
      NormedSpace.algStateSpace ℂ (H →L[ℂ] H) := by
  rw [NormedSpace.mem_algStateSpace_iff]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S ↦ ?_, ?_⟩
  · rw [one_mul, StrongDual.toStrongDual_toWeakDual, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    calc ‖⟪x, S x⟫_ℂ‖ ≤ ‖x‖ * ‖S x‖ := norm_inner_le_norm x (S x)
      _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
      _ = ‖S‖ := by rw [hx, mul_one, one_mul]
  · change ⟪x, (1 : H →L[ℂ] H) x⟫_ℂ = 1
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, hx]
    simp

private lemma eq_of_clusterPt_eval {A : Type*} [CStarAlgebra A] {φ : ℕ → WeakDual ℂ A}
    {f : WeakDual ℂ A} (hf : ClusterPt f (Filter.map φ Filter.atTop))
    {a : A} {c : ℂ} (htend : Tendsto (fun n ↦ φ n a) atTop (𝓝 c)) : f a = c := by
  have hcl : ClusterPt (f a) (Filter.map (fun n ↦ φ n a) atTop) :=
    hf.map (WeakDual.eval_continuous a).continuousAt tendsto_map
  have hle : 𝓝 (f a) ⊓ Filter.map (fun n ↦ φ n a) atTop ≤ 𝓝 (f a) ⊓ 𝓝 c :=
    inf_le_inf_left _ htend
  have hne : (𝓝 (f a) ⊓ 𝓝 c).NeBot := hcl.neBot.mono hle
  exact eq_of_nhds_neBot hne

private lemma spectralProjGt_state_eq_one (T : H →L[ℂ] H)
    {f : WeakDual ℂ (H →L[ℂ] H)} (hf : f ∈ CStarAlgebra.maxStateSet T)
    {δ : ℝ} (hδ : 0 < δ) :
    let A : (⊤ : VonNeumannAlgebra H) := ⟨star T * T, VonNeumannAlgebra.mem_top⟩
    let hA : 0 ≤ A := Subtype.coe_le_coe.mp (star_mul_self_nonneg T)
    let P : H →L[ℂ] H := (VonNeumannAlgebra.spectralProjGt A hA (‖T‖ ^ 2 - δ) : H →L[ℂ] H)
    f P = 1 ∧ P ≠ 0 := by
  intro A hA P
  have hf_state : f ∈ TauCeti.stateSpace (H →L[ℂ] H) :=
    (CStarAlgebra.mem_maxStateSet_iff_mem_stateSpace.mp hf).1
  let Q_M := VonNeumannAlgebra.spectralProjLe A hA (‖T‖ ^ 2 - δ)
  let P_M := VonNeumannAlgebra.spectralProjGt A hA (‖T‖ ^ 2 - δ)
  let Q : H →L[ℂ] H := (Q_M : H →L[ℂ] H)
  have hP_def : P = 1 - Q := rfl
  have hP_sub : P_M = 1 - Q_M := VonNeumannAlgebra.spectralProjGt_def A hA (‖T‖ ^ 2 - δ)
  have hPQ : P_M + Q_M = 1 := by rw [hP_sub, sub_add_cancel]
  have hcomm_Q : Commute A Q_M := VonNeumannAlgebra.commute_spectralProjLe A hA (‖T‖ ^ 2 - δ)
  have hPQ_A : P_M * A * Q_M = 0 :=
    VonNeumannAlgebra.spectralProjGt_mul_mul_spectralProjLe A hA (‖T‖ ^ 2 - δ)
  have hQP_A : Q_M * A * P_M = 0 := by
    calc Q_M * A * P_M = A * Q_M * P_M := by rw [hcomm_Q.eq]
      _ = A * (Q_M * (1 - Q_M)) := by rw [mul_assoc, hP_sub]
      _ = A * (Q_M - Q_M * Q_M) := by rw [mul_sub, mul_one]
      _ = 0 := by
        have hQ_idem :=
          (VonNeumannAlgebra.isStarProjection_spectralProjLe A hA (‖T‖ ^ 2 - δ)).isIdempotentElem.eq
        rw [hQ_idem, sub_self, mul_zero]
  have hA_split : A = P_M * A * P_M + Q_M * A * Q_M := by
    calc A = (P_M + Q_M) * A * (P_M + Q_M) := by rw [hPQ, one_mul, mul_one]
      _ = P_M * A * P_M + P_M * A * Q_M + (Q_M * A * P_M + Q_M * A * Q_M) := by noncomm_ring
      _ = P_M * A * P_M + Q_M * A * Q_M := by rw [hPQ_A, hQP_A, add_zero, zero_add]
  have hQ_bound : Q * (star T * T) * Q ≤ ((‖T‖ ^ 2 - δ : ℝ) : ℂ) • Q :=
    Subtype.coe_le_coe.mpr (VonNeumannAlgebra.spectralProjLe_mul_le A hA (‖T‖ ^ 2 - δ))
  have hP_proj : IsStarProjection P := by
    have hP_M := VonNeumannAlgebra.isStarProjection_spectralProjGt A hA (‖T‖ ^ 2 - δ)
    exact ⟨congrArg Subtype.val hP_M.isIdempotentElem.eq,
      congrArg Subtype.val hP_M.isSelfAdjoint.star_eq⟩
  have hQ_proj : IsStarProjection Q := by
    have hQ_M := VonNeumannAlgebra.isStarProjection_spectralProjLe A hA (‖T‖ ^ 2 - δ)
    exact ⟨congrArg Subtype.val hQ_M.isIdempotentElem.eq,
      congrArg Subtype.val hQ_M.isSelfAdjoint.star_eq⟩
  have hP_bound : P * (star T * T) * P ≤ ((‖T‖ ^ 2 : ℝ) : ℂ) • P := by
    have hconj := CStarAlgebra.star_left_conjugate_le_norm_smul P (star T * T)
      (star_mul_self_nonneg T).isSelfAdjoint
    rw [hP_proj.isSelfAdjoint.star_eq, hP_proj.isIdempotentElem.eq,
      CStarRing.norm_star_mul_self, ← sq] at hconj
    rw [Complex.coe_smul]
    exact hconj
  have hA_coe : star T * T = P * (star T * T) * P + Q * (star T * T) * Q :=
    congrArg Subtype.val hA_split
  have hA_le : star T * T ≤ ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (δ : ℂ) • Q := by
    have hrhs : ((‖T‖ ^ 2 : ℝ) : ℂ) • P + ((‖T‖ ^ 2 - δ : ℝ) : ℂ) • Q =
        ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (δ : ℂ) • Q := by
      rw [hP_def, smul_sub, Complex.ofReal_sub, sub_smul]
      abel
    rw [hA_coe, ← hrhs]
    exact add_le_add hP_bound hQ_bound
  let ω := TauCeti.stateToPositiveLinearMap f hf_state
  have hle_ω : ω (star T * T) ≤ ω (((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (δ : ℂ) • Q) :=
    OrderHomClass.mono ω hA_le
  have hω_sub : ω (((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (δ : ℂ) • Q) =
      ((‖T‖ ^ 2 : ℝ) : ℂ) - (δ : ℂ) * f Q := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hf1 : f 1 = 1 := (NormedSpace.mem_algStateSpace_iff.mp hf.1).2
    change ((‖T‖ ^ 2 : ℝ) : ℂ) * f 1 - (δ : ℂ) * f Q = _
    rw [hf1, mul_one]
  have hf_TT : ω (star T * T) = ((‖T‖ ^ 2 : ℝ) : ℂ) := hf.2
  rw [hf_TT, hω_sub] at hle_ω
  have hQ_nn : (0 : ℂ) ≤ f Q := TauCeti.map_nonneg_of_mem_stateSpace hf_state hQ_proj.nonneg
  have hδQ_nn : (0 : ℂ) ≤ (δ : ℂ) * f Q :=
    mul_nonneg (Complex.zero_le_real.mpr hδ.le) hQ_nn
  have hδQ_np : (δ : ℂ) * f Q ≤ 0 := by
    have h0 := sub_nonneg.mpr hle_ω
    have heq : ((‖T‖ ^ 2 : ℝ) : ℂ) - (δ : ℂ) * f Q - ((‖T‖ ^ 2 : ℝ) : ℂ) = -((δ : ℂ) * f Q) := by
      ring
    rw [heq, neg_nonneg] at h0
    exact h0
  have hδQ_zero : (δ : ℂ) * f Q = 0 := le_antisymm hδQ_np hδQ_nn
  have hfQ_zero : f Q = 0 :=
    (mul_eq_zero.mp hδQ_zero).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
  have hfP : f P = 1 := by
    change (WeakDual.toStrongDual f) (1 - Q) = 1
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      (NormedSpace.mem_algStateSpace_iff.mp hf.1).2, hfQ_zero, sub_zero]
  refine ⟨hfP, fun hP0 ↦ ?_⟩
  rw [hP0, map_zero] at hfP
  exact zero_ne_one hfP

private lemma map_conj_proj_eq_of_map_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) {P : A}
    (hP_proj : IsStarProjection P) (hfP : f P = 1) (X : A) :
    f (P * X * P) = f X := by
  let Q : A := 1 - P
  have hQ_proj : IsStarProjection Q := hP_proj.one_sub
  have hfQ : f (star Q * Q) = 0 := by
    rw [hQ_proj.isSelfAdjoint.star_eq, hQ_proj.isIdempotentElem.eq]
    change (WeakDual.toStrongDual f) (1 - P) = 0
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace hf, hfP, sub_self]
  let ω := TauCeti.stateToPositiveLinearMap f hf
  have hmul_left (Y : A) : f (Q * Y) = 0 := by
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω Q Y
    have h0 : ω (star Q * Q) = 0 := hfQ
    rw [h0, norm_zero, zero_mul] at hcs
    have hn0 : ‖ω (star Q * Y)‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    have hq0 : f (star Q * Y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    rwa [hQ_proj.isSelfAdjoint.star_eq] at hq0
  have hmul_right (Y : A) : f (Y * Q) = 0 := by
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω Q (star Y)
    have h0 : ω (star Q * Q) = 0 := hfQ
    rw [h0, norm_zero, zero_mul] at hcs
    have hn0 : ‖ω (star Q * star Y)‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    have hq0 : f (star Q * star Y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    have hstar : f (star (Y * Q)) = star (f (Y * Q)) := by
      obtain ⟨ω', -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hf
      exact map_star ω' (Y * Q)
    rw [star_mul, hq0] at hstar
    exact star_eq_zero.mp hstar.symm
  have hsplit : X = P * X * P + (P * X * Q + (Q * X * P + Q * X * Q)) := by
    have hPQ : P + Q = 1 := by simp [Q]
    calc X = (P + Q) * X * (P + Q) := by rw [hPQ, one_mul, mul_one]
      _ = P * X * P + (P * X * Q + (Q * X * P + Q * X * Q)) := by noncomm_ring
  conv_rhs => rw [hsplit]
  change _ = (WeakDual.toStrongDual f) (P * X * P + (P * X * Q + (Q * X * P + Q * X * Q)))
  rw [map_add, map_add, map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
    WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hmul_right (P * X),
    mul_assoc Q X P, hmul_left (X * P), mul_assoc Q X Q, hmul_left (X * Q),
    add_zero, add_zero, add_zero]

private lemma map_mem_closure_compression_numericalRange (T : H →L[ℂ] H)
    {f : WeakDual ℂ (H →L[ℂ] H)} (hf : f ∈ CStarAlgebra.maxStateSet T)
    {P : H →L[ℂ] H} (hP_proj : IsStarProjection P) (hfP : f P = 1) :
    let _ : CompleteSpace P.range :=
      (IsIdempotentElem.isClosed_range hP_proj.isIdempotentElem).completeSpace_coe
    let S : P.range →L[ℂ] P.range := P.range.orthogonalProjectionOnto ∘L T ∘L P.range.subtypeL
    f T ∈ closure S.numericalRange := by
  intro _ S
  have hf_state : f ∈ TauCeti.stateSpace (H →L[ℂ] H) :=
    (CStarAlgebra.mem_maxStateSet_iff_mem_stateSpace.mp hf).1
  by_contra hnot
  have hconv : Convex ℝ (closure S.numericalRange) := S.convex_numericalRange.closure
  obtain ⟨l, c, hls, hlc⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hnot
  let α : ℂ := (l 1 : ℂ) - Complex.I * (l Complex.I : ℂ)
  have hl_eq (w : ℂ) : l w = (α * w).re := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [α, Complex.mul_re]
    ring
  let Z : H →L[ℂ] H := (c : ℂ) • (1 : H →L[ℂ] H) - α • T
  let Y : H →L[ℂ] H := P * Z * P
  let B : H →L[ℂ] H := (2⁻¹ : ℂ) • (Y + star Y)
  have hB_sa : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, star_smul, show star (2⁻¹ : ℂ) = 2⁻¹ by simp, star_add, star_star,
      add_comm]
  have hB_nonneg : 0 ≤ B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hB_sa, fun v ↦ ?_⟩
    let Pv : P.range := ⟨P v, ⟨v, rfl⟩⟩
    have hPv_inner : ⟪v, Y v⟫_ℂ = ⟪Pv, ((c : ℂ) • (1 : P.range →L[ℂ] P.range) - α • S) Pv⟫_ℂ := by
      have h1 : ⟪v, Y v⟫_ℂ = ⟪P v, Z (P v)⟫_ℂ := by
        calc ⟪v, (P * Z * P) v⟫_ℂ = ⟪v, P (Z (P v))⟫_ℂ := rfl
          _ = ⟪P.adjoint v, Z (P v)⟫_ℂ := (P.adjoint_inner_left (Z (P v)) v).symm
          _ = ⟪P v, Z (P v)⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hP_proj.isSelfAdjoint.star_eq]
      have hS : ⟪Pv, S Pv⟫_ℂ = ⟪P v, T (P v)⟫_ℂ := by
        simp only [S, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [h1]
      simp only [Z, sub_apply, smul_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hS]
      rfl
    have hB_v : ⟪v, B v⟫_ℂ = ((⟪v, Y v⟫_ℂ).re : ℂ) := by
      have hstar_Y : ⟪v, star Y v⟫_ℂ = star ⟪v, Y v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          RCLike.star_def, inner_conj_symm]
      have h1 : ⟪v, B v⟫_ℂ = (2⁻¹ : ℂ) * (⟪v, Y v⟫_ℂ + star ⟪v, Y v⟫_ℂ) := by
        simp only [B, smul_apply, add_apply, inner_smul_right, inner_add_right, hstar_Y]
      rw [h1, Complex.star_def, Complex.add_conj]
      push_cast
      ring
    have hBv_sym : ⟪B v, v⟫_ℂ = ⟪v, B v⟫_ℂ := hB_sa.isSymmetric v v
    rw [hBv_sym, hB_v, hPv_inner]
    by_cases hPv0 : Pv = 0
    · simp [hPv0]
    · have hPv_pos : 0 < ‖Pv‖ := norm_pos_iff.mpr hPv0
      let u : P.range := ((‖Pv‖ : ℝ)⁻¹ : ℂ) • Pv
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ hPv_pos.ne']
      have hPv_eq : Pv = (‖Pv‖ : ℂ) • u := by
        have hne : (‖Pv‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPv_pos.ne'
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      have hu_inner : ⟪Pv, ((c : ℂ) • (1 : P.range →L[ℂ] P.range) - α • S) Pv⟫_ℂ =
          ((‖Pv‖ ^ 2 : ℝ) : ℂ) * ((c : ℂ) - α * ⟪u, S u⟫_ℂ) := by
        conv_lhs => rw [hPv_eq]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, map_smul, inner_sub_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hu_norm]
        push_cast
        ring
      have hre_prod : (((‖Pv‖ ^ 2 : ℝ) : ℂ) * ((c : ℂ) - α * ⟪u, S u⟫_ℂ)).re =
          ‖Pv‖ ^ 2 * (c - l (⟪u, S u⟫_ℂ)) := by
        rw [hl_eq ⟪u, S u⟫_ℂ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp [Complex.sub_re]
      have hmem : ⟪u, S u⟫_ℂ ∈ closure S.numericalRange :=
        subset_closure (S.inner_apply_self_mem_numericalRange hu_norm)
      have hnonneg_re : 0 ≤ ‖Pv‖ ^ 2 * (c - l (⟪u, S u⟫_ℂ)) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hls _ hmem).le)
      rw [hu_inner, hre_prod]
      exact Complex.zero_le_real.mpr hnonneg_re
  have hfB_nn : (0 : ℂ) ≤ f B := TauCeti.map_nonneg_of_mem_stateSpace hf_state hB_nonneg
  have hfY : f Y = (c : ℂ) - α * f T := by
    rw [show Y = P * Z * P from rfl,
      map_conj_proj_eq_of_map_eq_one hf_state hP_proj hfP Z]
    change (WeakDual.toStrongDual f) ((c : ℂ) • (1 : H →L[ℂ] H) - α • T) = _
    rw [map_sub, map_smul, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      (NormedSpace.mem_algStateSpace_iff.mp hf.1).2, smul_eq_mul, smul_eq_mul, mul_one]
  have hfY_star : f (star Y) = star (f Y) := by
    obtain ⟨ω', -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hf_state
    exact map_star ω' Y
  have hfB_eq : f B = ((c - l (f T) : ℝ) : ℂ) := by
    change (WeakDual.toStrongDual f) ((2⁻¹ : ℂ) • (Y + star Y)) = _
    rw [map_smul, map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfY_star,
      hfY, smul_eq_mul, Complex.star_def, Complex.add_conj, Complex.sub_re, Complex.ofReal_re,
      hl_eq (f T), Complex.ofReal_sub]
    push_cast
    ring
  rw [hfB_eq] at hfB_nn
  have hle_c : 0 ≤ c - l (f T) := (Complex.nonneg_iff.mp hfB_nn).1
  linarith

/-- Stampfli's theorem: on any complete complex Hilbert space $H$ and for every $T \in
\mathcal{B}(H)$, the algebraic maximal numerical range $V_0(T)$ coincides with the operator
maximal numerical range $W_0(T)$. -/
theorem algMaxNumericalRange_eq_maxNumericalRange (T : H →L[ℂ] H) :
    CStarAlgebra.algMaxNumericalRange T = maxNumericalRange T := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := CStarAlgebra.mem_algMaxNumericalRange_iff.mp hz
    have hchoose : ∀ n : ℕ, ∃ x : H,
        ‖x‖ = 1 ∧ ‖T‖ ^ 2 - 1 / ((n : ℝ) + 1) ≤ ‖T x‖ ^ 2 ∧
          dist (f T) ⟪x, T x⟫_ℂ < 1 / ((n : ℝ) + 1) := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let A : (⊤ : VonNeumannAlgebra H) := ⟨star T * T, VonNeumannAlgebra.mem_top⟩
      have hA : 0 ≤ A := Subtype.coe_le_coe.mp (star_mul_self_nonneg T)
      let P_M := VonNeumannAlgebra.spectralProjGt A hA (‖T‖ ^ 2 - δ)
      let P : H →L[ℂ] H := (P_M : H →L[ℂ] H)
      have hP_proj : IsStarProjection P := by
        have hP_M := VonNeumannAlgebra.isStarProjection_spectralProjGt A hA (‖T‖ ^ 2 - δ)
        exact ⟨congrArg Subtype.val hP_M.isIdempotentElem.eq,
          congrArg Subtype.val hP_M.isSelfAdjoint.star_eq⟩
      obtain ⟨hfP, -⟩ := spectralProjGt_state_eq_one T hf hδ
      let _ : CompleteSpace P.range :=
        (IsIdempotentElem.isClosed_range hP_proj.isIdempotentElem).completeSpace_coe
      let S : P.range →L[ℂ] P.range :=
        P.range.orthogonalProjectionOnto ∘L T ∘L P.range.subtypeL
      have hmem := map_mem_closure_compression_numericalRange T hf hP_proj hfP
      obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
      obtain ⟨u, hu_norm, hu_w⟩ := mem_numericalRange_iff.mp hw_mem
      have hPu : P (u : H) = (u : H) := by
        obtain ⟨v, hv⟩ := u.2
        change P v = (u : H) at hv
        rw [← hv, ← mul_apply_eq_comp, hP_proj.isIdempotentElem.eq]
      have hbound : ((‖T‖ ^ 2 - δ : ℝ) : ℂ) • P ≤ P * (star T * T) * P :=
        Subtype.coe_le_coe.mpr (VonNeumannAlgebra.le_spectralProjGt_mul A hA (‖T‖ ^ 2 - δ))
      have hdiff_pos : (P * (star T * T) * P - ((‖T‖ ^ 2 - δ : ℝ) : ℂ) • P).IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hbound)
      have hre := hdiff_pos.re_inner_nonneg_right (u : H)
      have h_inner_TT : (⟪(u : H), (P * (star T * T) * P) (u : H)⟫_ℂ).re = ‖T (u : H)‖ ^ 2 := by
        have h1 : ⟪(u : H), (P * (star T * T) * P) (u : H)⟫_ℂ =
            ⟪(u : H), (star T * T) (u : H)⟫_ℂ := by
          calc ⟪(u : H), (P * (star T * T) * P) (u : H)⟫_ℂ
            _ = ⟪(u : H), P ((star T * T) (P (u : H)))⟫_ℂ := rfl
            _ = ⟪P.adjoint (u : H), (star T * T) (u : H)⟫_ℂ := by
                rw [hPu]; exact (P.adjoint_inner_left ((star T * T) (u : H)) (u : H)).symm
            _ = ⟪P (u : H), (star T * T) (u : H)⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, hP_proj.isSelfAdjoint.star_eq]
            _ = ⟪(u : H), (star T * T) (u : H)⟫_ℂ := by rw [hPu]
        have h2 : ⟪(u : H), (star T * T) (u : H)⟫_ℂ = ⟪T (u : H), T (u : H)⟫_ℂ := by
          change ⟪(u : H), T.adjoint (T (u : H))⟫_ℂ = _
          exact ContinuousLinearMap.adjoint_inner_right T (u : H) (T (u : H))
        rw [h1, h2, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
      have h_inner_P : (⟪(u : H), (((‖T‖ ^ 2 - δ : ℝ) : ℂ) • P) (u : H)⟫_ℂ).re =
          ‖T‖ ^ 2 - δ := by
        rw [smul_apply, hPu, inner_smul_right,
          inner_self_eq_norm_sq_to_K, show ‖(u : H)‖ = 1 from hu_norm,
          RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
      have hlow : ‖T‖ ^ 2 - δ ≤ ‖T (u : H)‖ ^ 2 := by
        rw [sub_apply, inner_sub_right, map_sub] at hre
        simp only [RCLike.re_to_complex] at hre
        rw [h_inner_TT, h_inner_P, sub_nonneg] at hre
        exact hre
      have hinner_u : ⟪(u : H), T (u : H)⟫_ℂ = w := by
        rw [← hu_w]
        simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      refine ⟨(u : H), hu_norm, hlow, ?_⟩
      rwa [hinner_u]
    let x : ℕ → H := fun n ↦ (hchoose n).choose
    refine mem_maxNumericalRange_iff.mpr ⟨x, fun n ↦ (hchoose n).choose_spec.1, ?_, ?_⟩
    · have hsq_tend : Tendsto (fun n ↦ ‖T (x n)‖ ^ 2) atTop (𝓝 (‖T‖ ^ 2)) := by
        have hlim_low : Tendsto (fun n : ℕ ↦ ‖T‖ ^ 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖T‖ ^ 2)) := by
          simpa [one_div] using
            (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds
          (fun n ↦ (hchoose n).choose_spec.2.1) (fun n ↦ ?_)
        have hle : ‖T (x n)‖ ≤ ‖T‖ :=
          (T.le_opNorm (x n)).trans_eq (by rw [(hchoose n).choose_spec.1, mul_one])
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hsqrt := (Real.continuous_sqrt.tendsto (‖T‖ ^ 2)).comp hsq_tend
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [dist_comm]
      exact (hchoose n).choose_spec.2.2.le
  · obtain ⟨x, hx_norm, hx_T, hx_inner⟩ := mem_maxNumericalRange_iff.mp hz
    let φ : ℕ → WeakDual ℂ (H →L[ℂ] H) := fun n ↦
      StrongDual.toWeakDual ((innerSL ℂ (x n)).comp (ContinuousLinearMap.apply ℂ H (x n)))
    have hφ_mem : ∀ n, φ n ∈ NormedSpace.algStateSpace ℂ (H →L[ℂ] H) := fun n ↦
      vectorState_mem_algStateSpace (hx_norm n)
    have hle : Filter.map φ atTop ≤ 𝓟 (NormedSpace.algStateSpace ℂ (H →L[ℂ] H)) :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hφ_mem))
    obtain ⟨f, hf_state, hf_cl⟩ := NormedSpace.isCompact_algStateSpace.exists_clusterPt hle
    have hfT : f T = z := eq_of_clusterPt_eval hf_cl hx_inner
    have hTT_tend : Tendsto (fun n ↦ φ n (star T * T)) atTop (𝓝 ((‖T‖ ^ 2 : ℝ) : ℂ)) := by
      have hval : ∀ n, φ n (star T * T) = ((‖T (x n)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
        change ⟪x n, T.adjoint (T (x n))⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      simp_rw [hval]
      have hsq : Tendsto (fun n ↦ ‖T (x n)‖ ^ 2) atTop (𝓝 (‖T‖ ^ 2)) :=
        hx_T.pow 2
      exact (Complex.continuous_ofReal.tendsto (‖T‖ ^ 2)).comp hsq
    have hfTT : f (star T * T) = ((‖T‖ ^ 2 : ℝ) : ℂ) := eq_of_clusterPt_eval hf_cl hTT_tend
    exact CStarAlgebra.mem_algMaxNumericalRange_iff.mpr ⟨f, ⟨hf_state, hfTT⟩, hfT⟩

/-- On any complete complex Hilbert space $H$, the algebraic maximal numerical radius coincides
with Stampfli's maximal numerical radius: $v_0(T) = w_0(T)$. -/
theorem algMaxNumericalRadius_eq_maxNumericalRadius (T : H →L[ℂ] H) :
    CStarAlgebra.algMaxNumericalRadius T = maxNumericalRadius T := by
  rw [CStarAlgebra.algMaxNumericalRadius_def, maxNumericalRadius_def,
    algMaxNumericalRange_eq_maxNumericalRange]

/-- On a nontrivial complete complex Hilbert space $H$, $W_0(T)$ is nonempty. -/
theorem maxNumericalRange_nonempty [Nontrivial H] (T : H →L[ℂ] H) :
    (maxNumericalRange T).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have _ : Nontrivial (H →L[ℂ] H) := ⟨⟨1, 0, fun h ↦ by
    have hv' := DFunLike.congr_fun h v
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_apply] at hv'
    exact hv hv'⟩⟩
  rw [← algMaxNumericalRange_eq_maxNumericalRange]
  exact CStarAlgebra.algMaxNumericalRange_nonempty T

/-- On a complete complex Hilbert space $H$, $W_0(T)$ is compact. -/
theorem isCompact_maxNumericalRange (T : H →L[ℂ] H) : IsCompact (maxNumericalRange T) := by
  rw [← algMaxNumericalRange_eq_maxNumericalRange]
  exact CStarAlgebra.isCompact_algMaxNumericalRange T

/-- On a complete complex Hilbert space $H$, $W_0(T)$ is convex over $\mathbb{R}$. -/
theorem convex_maxNumericalRange (T : H →L[ℂ] H) : Convex ℝ (maxNumericalRange T) := by
  rw [← algMaxNumericalRange_eq_maxNumericalRange]
  exact CStarAlgebra.convex_algMaxNumericalRange T

end StampfliCoincidence

/-! ### Jordan Shift Witness -/

section JordanShiftWitness

/-- The $2 \times 2$ nilpotent Jordan shift `jordanShiftFinTwo` has maximal numerical range
$\{0\}$. -/
@[simp]
theorem maxNumericalRange_jordanShiftFinTwo : maxNumericalRange jordanShiftFinTwo = {0} := by
  rw [maxNumericalRange_eq_of_finiteDimensional, norm_jordanShiftFinTwo]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hJx⟩, rfl⟩
    have hjx : jordanShiftFinTwo x = x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
      congr 1
      simpa using EuclideanSpace.inner_single_left (1 : Fin 2) (1 : ℂ) x
    have hnorm_j : ‖jordanShiftFinTwo x‖ = ‖x 1‖ := by
      rw [hjx, norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0, mul_one]
    have hx1_norm : ‖x 1‖ = 1 := hnorm_j.symm.trans hJx
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq x).symm.trans (by rw [hx1, one_pow])
    have hx0_norm : ‖x 0‖ = 0 := by nlinarith
    have hx0 : x 0 = 0 := norm_eq_zero.mp hx0_norm
    rw [hjx, inner_smul_right, EuclideanSpace.inner_single_right, hx0]
    simp
  · rintro rfl
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have he₁_norm : ‖e₁‖ = 1 := horth.1 1
    have hj_e₁ : jordanShiftFinTwo e₁ = EuclideanSpace.single 0 1 := by
      rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
        EuclideanSpace.inner_single_left]
      simp [e₁]
    have hj_norm : ‖jordanShiftFinTwo e₁‖ = 1 := by
      rw [hj_e₁]; exact horth.1 0
    have hinner : ⟪e₁, jordanShiftFinTwo e₁⟫_ℂ = 0 := by
      rw [hj_e₁]
      exact horth.2 (by decide)
    exact ⟨e₁, ⟨he₁_norm, hj_norm⟩, hinner⟩

/-- The $2 \times 2$ nilpotent Jordan shift `jordanShiftFinTwo` has maximal numerical radius
`0`. -/
@[simp]
theorem maxNumericalRadius_jordanShiftFinTwo : maxNumericalRadius jordanShiftFinTwo = 0 := by
  rw [maxNumericalRadius_def, maxNumericalRange_jordanShiftFinTwo, Set.image_singleton,
    norm_zero, csSup_singleton]

/-- Witness that the maximal numerical radius $w_0$ is not positive definite: the $2 \times 2$
Jordan shift on `EuclideanSpace ℂ (Fin 2)` satisfies $T \neq 0$ and $\|T\| = 1$, while
$W_0(T) = \{0\}$ and $w_0(T) = 0$. -/
theorem exists_ne_zero_maxNumericalRadius_eq_zero :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ ‖T‖ = 1 ∧ maxNumericalRange T = {0} ∧ maxNumericalRadius T = 0 :=
  ⟨jordanShiftFinTwo, jordanShiftFinTwo_ne_zero, norm_jordanShiftFinTwo,
    maxNumericalRange_jordanShiftFinTwo, maxNumericalRadius_jordanShiftFinTwo⟩

end JordanShiftWitness

end ContinuousLinearMap

end Papers.arxiv_2607_12623
