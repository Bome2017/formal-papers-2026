module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33710.IntegerTranslates
public import Papers.arxiv_2610_33710.Semigroups

/-!
# Integer Translates of Prime Semigroups and Symbolic Subshift Applications

This module combines the prime-semigroup and tail-divisibility results of
`Papers.arxiv-2610.33710.Semigroups` with the integer-translate and symbolic-coding engines of
`Papers.arxiv-2610.33710.IntegerTranslates` to formalize the remaining applications of Section 4 of
Zhuowei Liu, *"Weak mixing and non-recurrence along finitely generated multiplicative semigroups of
$\mathbb N$"* (`arXiv:2610.33710`), under standard Lean axioms:

1. **Integer translates of prime-generated multiplicative semigroups**: for any finite nonempty set
   of primes $\mathcal{P}$ and any integer shift $h \in \mathbb{Z}$, there exist a standard
   nonatomic Borel probability space $(X, \mu)$, an invertible weakly mixing probability-preserving
   transformation $T : X \simeq_{\mathrm{m}} X$, and a Borel set $A \subseteq X$ with $\mu(A) > 0$
   and $A \cap T^{-r} A = \varnothing$ for every $r \in (S_{\mathcal{P}} + h) \cap \mathbb{N}_{> 0}$
   (`exists_weaklyMixing_nonRecurrence_primeSemigroup_translate`, plus the indexed prime-tuple form
   `exists_weaklyMixing_nonRecurrence_primeSemigroup_translate_indexed`).
2. **Compact symbolic subshift realizations**: topologically weakly mixing compact subshifts
   $Y \subseteq \{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`) carrying full-support weakly mixing invariant
   Borel probability measures and nonempty clopen sets $U \subseteq Y$ avoiding returns along
   $S_{\mathcal{P}}$ (`exists_symbolicSubshift_nonRecurrence_primeSemigroup`,
   `exists_subsystemSpace_nonRecurrence_primeSemigroup`, and their indexed prime-tuple forms), as
   well as the corresponding symbolic realizations for the general tail-divisibility criterion,
   the infinitely generated semigroup $\Gamma$, and integer translates $(S_{\mathcal{P}} + h) \cap
   \mathbb{N}_{> 0}$.

## Main declarations

- `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_primeSemigroup_translate`,
  `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_primeSemigroup_translate_indexed`.
- `Papers.arxiv_2610_33710.exists_symbolicSubshift_nonRecurrence_primeSemigroup`,
  `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_primeSemigroup`,
  `Papers.arxiv_2610_33710.exists_symbolicSubshift_nonRecurrence_primeSemigroup_indexed`,
  `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_primeSemigroup_indexed`.
- `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_of_tailGcd`,
  `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_infGenSemigroup`,
  `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_primeSemigroup_translate`.

## Source correspondence

- `main2.tex`:
  - Subsection 4.3, `\label{cor:translates}`:
    `exists_weaklyMixing_nonRecurrence_primeSemigroup_translate`,
    `exists_weaklyMixing_nonRecurrence_primeSemigroup_translate_indexed`.
  - Subsection 4.4, `\label{prop:symbolic}` and concluding application
    paragraph (lines 1714–1771):
    `exists_symbolicSubshift_nonRecurrence_primeSemigroup`,
    `exists_subsystemSpace_nonRecurrence_primeSemigroup`,
    `exists_symbolicSubshift_nonRecurrence_primeSemigroup_indexed`,
    `exists_subsystemSpace_nonRecurrence_primeSemigroup_indexed`,
    `exists_subsystemSpace_nonRecurrence_of_tailGcd`,
    `exists_subsystemSpace_nonRecurrence_infGenSemigroup`,
    `exists_subsystemSpace_nonRecurrence_primeSemigroup_translate`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2610_33710

/-! ### 1. Integer translates of prime-generated multiplicative semigroups -/

section PrimeSemigroupTranslates

/-- **Weakly mixing non-recurrence along integer translates of prime semigroups.**
For any finite nonempty set of primes $\mathcal{P}$ and any integer $h \in \mathbb{Z}$, there exist
a standard nonatomic Borel probability space $(X, \mu)$, an invertible weakly mixing
probability-preserving measurable equivalence $T : X \simeq_{\mathrm{m}} X$, and a measurable set
$A \subseteq X$ with $\mu(A) > 0$ such that $A \cap T^{-r} A = \varnothing$ for every
$r \in (S_{\mathcal{P}} + h) \cap \mathbb{N}_{> 0}$. -/
theorem exists_weaklyMixing_nonRecurrence_primeSemigroup_translate {P : Finset ℕ}
    (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p) (h : ℤ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ intTranslatePos (primeSemigroup P) h, A ∩ (⇑T)^[r] ⁻¹' A = ∅ := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [intTranslatePos_zero_of_pos (primeSemigroup_pos hP)]
    exact exists_weaklyMixing_nonRecurrence_primeSemigroup hP_ne hP
  · let d : ℕ := P.card
    have hd : 1 ≤ d := Finset.card_pos.mpr hP_ne
    let emb : Fin d ↪o ℕ := P.orderEmbOfFin rfl
    have hp_inj : Function.Injective (fun i : Fin d ↦ emb i) := emb.injective
    have hp_prime : ∀ i : Fin d, Nat.Prime (emb i) :=
      fun i ↦ hP (emb i) (P.orderEmbOfFin_mem rfl i)
    have hfin_val : ∀ K : ℕ, 1 ≤ K →
        {r ∈ primeSemigroup P | ∀ i : Fin d, padicValNat (emb i) r < K}.Finite := by
      intro K _
      refine (finite_primeSemigroup_padicValNat_lt hP K).subset fun r ⟨hrS, hval⟩ ↦ ⟨hrS, ?_⟩
      intro q hqP
      have hq_range : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hqP
      obtain ⟨i, rfl⟩ := hq_range
      exact hval i
    obtain ⟨s, F, E, -, -, -, hF_fin, -, hE_inf, hR_eq, hE_gcd⟩ :=
      exists_tailGcd_cover_of_padicValNat_finite (primeSemigroup_pos hP)
        (primeSemigroup_infinite hP_ne hP) hd hp_inj hp_prime hfin_val
    exact exists_weaklyMixing_nonRecurrence_intTranslatePos_of_eq_tailGcd
      hF_fin hE_inf hE_gcd hR_eq hh

private lemma image_univ_prime_nonempty_and_prime {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i : Fin d, Nat.Prime (p i)) :
    (Finset.univ.image p).Nonempty ∧ ∀ q ∈ Finset.univ.image p, Nat.Prime q := by
  have hP_card : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_fin]
  refine ⟨Finset.card_pos.mp (by omega), fun q hq ↦ ?_⟩
  rcases Finset.mem_image.mp hq with ⟨i, -, rfl⟩
  exact hp_prime i

/-- **Indexed prime-tuple form of weakly mixing non-recurrence along integer translates.**
For $d \ge 1$ distinct primes $p_1, \ldots, p_d$ and any integer $h \in \mathbb{Z}$, there exist a
standard nonatomic Borel probability space $(X, \mu)$, an invertible weakly mixing
probability-preserving measurable equivalence $T : X \simeq_{\mathrm{m}} X$, and a measurable set
$A \subseteq X$ with $\mu(A) > 0$ and no returns along the positive integer translate
$(\{\prod_{i=1}^d p_i^{n_i} : n_i \in \mathbb{N}\} + h) \cap \mathbb{N}_{> 0}$. -/
theorem exists_weaklyMixing_nonRecurrence_primeSemigroup_translate_indexed {d : ℕ}
    (hd : 1 ≤ d) {p : Fin d → ℕ} (hp_inj : Function.Injective p)
    (hp_prime : ∀ i : Fin d, Nat.Prime (p i)) (h : ℤ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ intTranslatePos ({r : ℕ | ∃ n : Fin d → ℕ, r = ∏ i : Fin d, p i ^ n i}) h,
        A ∩ (⇑T)^[r] ⁻¹' A = ∅ := by
  obtain ⟨hP_ne, hP_prime⟩ := image_univ_prime_nonempty_and_prime hd hp_inj hp_prime
  rw [← primeSemigroup_image_eq p]
  exact exists_weaklyMixing_nonRecurrence_primeSemigroup_translate hP_ne hP_prime h

end PrimeSemigroupTranslates

/-! ### 2. Compact symbolic subshift realizations for multiplicative semigroups -/

section SymbolicSemigroupApplications

/-- **Compact symbolic subshift non-recurrence along prime semigroups (explicit subset and cylinder
formulation).**
For any finite nonempty set of primes $\mathcal{P}$, there exist a compact nonempty shift-invariant
subshift $Y \in \mathrm{SubsystemSpace}(\sigma_{\mathrm{Bool}})$ of $\{0, 1\}^{\mathbb{Z}}$
(`ℤ → Bool`), an ambient clopen cylinder $U_0 \subseteq \{0, 1\}^{\mathbb{Z}}$ with nonempty clopen
trace $U = Y \cap U_0 \subseteq Y$, and a Borel probability measure $m_Y$ on $Y$ such that:
- $(Y : \mathrm{Set}(\mathbb{Z} \to \mathrm{Bool}))$ is compact, nonempty, and shift-invariant
  ($\sigma_{\mathrm{Bool}}(Y) = Y$);
- $U$ is nonempty and clopen in $Y$, and both $U \cap S_Y^{-r} U = \varnothing$ and
  $(Y \cap U_0) \cap \sigma_{\mathrm{Bool}}^{-r}(Y \cap U_0) = \varnothing$ hold for every
  $r \in S_{\mathcal{P}}$;
- the restricted shift $S_Y$ on $Y$ is topologically weakly mixing;
- $m_Y$ has full support (`m_Y.IsOpenPosMeasure`, `m_Y.support = Set.univ`), is shift-invariant, and
  is weakly mixing for $S_Y$. -/
theorem exists_symbolicSubshift_nonRecurrence_primeSemigroup {P : Finset ℕ}
    (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U₀ : Set (ℤ → Bool)) (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsCompact (Y : Set (ℤ → Bool)) ∧
      (Y : Set (ℤ → Bool)).Nonempty ∧
      Dynamics.twoSidedShift Bool '' (Y : Set (ℤ → Bool)) = (Y : Set (ℤ → Bool)) ∧
      IsClopen U₀ ∧
      U = Subtype.val ⁻¹' U₀ ∧
      IsClopen U ∧
      U.Nonempty ∧
      ((Y : Set (ℤ → Bool)) ∩ U₀).Nonempty ∧
      (∀ r ∈ primeSemigroup P, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      (∀ r ∈ primeSemigroup P, ((Y : Set (ℤ → Bool)) ∩ U₀) ∩
        (⇑(Dynamics.twoSidedShift Bool))^[r] ⁻¹' ((Y : Set (ℤ → Bool)) ∩ U₀) = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_primeSemigroup hP_ne hP
  exact exists_symbolicSubshift_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

/-- **Compact symbolic subshift non-recurrence along prime semigroups (`SubsystemSpace`
formulation).**
For any finite nonempty set of primes $\mathcal{P}$, there exist a compact invariant subshift
$Y : \mathrm{SubsystemSpace}(\sigma_{\mathrm{Bool}})$, a nonempty clopen subset $U \subseteq Y$, and
a full-support invariant Borel probability measure $m_Y$ on $Y$ such that
$U \cap S_Y^{-r} U = \varnothing$ for every $r \in S_{\mathcal{P}}$, $S_Y$ is topologically weakly
mixing, and $(Y, m_Y, S_Y)$ is weakly mixing. -/
theorem exists_subsystemSpace_nonRecurrence_primeSemigroup {P : Finset ℕ}
    (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ primeSemigroup P, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_primeSemigroup hP_ne hP
  exact exists_subsystemSpace_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

/-- **Indexed prime-tuple explicit symbolic subshift non-recurrence.**
For $d \ge 1$ distinct primes $p_1, \ldots, p_d$, there exist a compact nonempty shift-invariant
subshift $Y \subseteq \{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`), an ambient clopen cylinder $U_0$, a
nonempty clopen trace $U \subseteq Y$, and a full-support weakly mixing invariant Borel probability
measure $m_Y$ on $Y$ such that $S_Y$ is topologically weakly mixing and $U$ has no returns at any
time in $\{\prod_{i=1}^d p_i^{n_i} : n_i \in \mathbb{N}\}$. -/
theorem exists_symbolicSubshift_nonRecurrence_primeSemigroup_indexed {d : ℕ}
    (hd : 1 ≤ d) {p : Fin d → ℕ} (hp_inj : Function.Injective p)
    (hp_prime : ∀ i : Fin d, Nat.Prime (p i)) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U₀ : Set (ℤ → Bool)) (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsCompact (Y : Set (ℤ → Bool)) ∧
      (Y : Set (ℤ → Bool)).Nonempty ∧
      Dynamics.twoSidedShift Bool '' (Y : Set (ℤ → Bool)) = (Y : Set (ℤ → Bool)) ∧
      IsClopen U₀ ∧
      U = Subtype.val ⁻¹' U₀ ∧
      IsClopen U ∧
      U.Nonempty ∧
      ((Y : Set (ℤ → Bool)) ∩ U₀).Nonempty ∧
      (∀ r ∈ ({r : ℕ | ∃ n : Fin d → ℕ, r = ∏ i : Fin d, p i ^ n i} : Set ℕ),
        U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      (∀ r ∈ ({r : ℕ | ∃ n : Fin d → ℕ, r = ∏ i : Fin d, p i ^ n i} : Set ℕ),
        ((Y : Set (ℤ → Bool)) ∩ U₀) ∩
          (⇑(Dynamics.twoSidedShift Bool))^[r] ⁻¹' ((Y : Set (ℤ → Bool)) ∩ U₀) = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨hP_ne, hP_prime⟩ := image_univ_prime_nonempty_and_prime hd hp_inj hp_prime
  simp_rw [← primeSemigroup_image_eq p]
  exact exists_symbolicSubshift_nonRecurrence_primeSemigroup hP_ne hP_prime

/-- **Indexed prime-tuple `SubsystemSpace` symbolic subshift non-recurrence.** -/
theorem exists_subsystemSpace_nonRecurrence_primeSemigroup_indexed {d : ℕ}
    (hd : 1 ≤ d) {p : Fin d → ℕ} (hp_inj : Function.Injective p)
    (hp_prime : ∀ i : Fin d, Nat.Prime (p i)) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ ({r : ℕ | ∃ n : Fin d → ℕ, r = ∏ i : Fin d, p i ^ n i} : Set ℕ),
        U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨hP_ne, hP_prime⟩ := image_univ_prime_nonempty_and_prime hd hp_inj hp_prime
  simp_rw [← primeSemigroup_image_eq p]
  exact exists_subsystemSpace_nonRecurrence_primeSemigroup hP_ne hP_prime

/-- **Compact symbolic subshift realization under the general tail-divisibility and rotation
separation criterion.**
Under the hypotheses of `exists_weaklyMixing_nonRecurrence_of_tailGcd`, there exist a topologically
weakly mixing compact subshift $Y \subseteq \{0, 1\}^{\mathbb{Z}}$, a nonempty clopen subset
$U \subseteq Y$ avoiding returns along $R$, and a full-support weakly mixing invariant Borel
probability measure on $Y$. -/
theorem exists_subsystemSpace_nonRecurrence_of_tailGcd {R : Set ℕ}
    (hR_pos : ∀ r ∈ R, 0 < r) {d : ℕ} (hd : 1 ≤ d) {F : Set ℕ} (hF_fin : F.Finite)
    {E : Fin d → Set ℕ} (hE_inf : ∀ i, (E i).Infinite) (hR_eq : R = F ∪ ⋃ i : Fin d, E i)
    (hE_gcd : ∀ i, HasTailGcdAtTop (E i)) {m : ℕ} (hm : 1 ≤ m) {α : Fin m → UnitAddCircle}
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∃ a : Fin m, δ ≤ ‖fourier (r : ℤ) (α a) - 1‖) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ R, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_of_tailGcd
      hR_pos hd hF_fin hE_inf hR_eq hE_gcd hm hδ hsep
  exact exists_subsystemSpace_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

/-- **Compact symbolic subshift realization for the infinitely generated semigroup $\Gamma$.** -/
theorem exists_subsystemSpace_nonRecurrence_infGenSemigroup :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ infGenSemigroup, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_infGenSemigroup
  exact exists_subsystemSpace_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

/-- **Compact symbolic subshift realization for integer translates $(S_{\mathcal{P}} + h) \cap
\mathbb{N}_{> 0}$.** -/
theorem exists_subsystemSpace_nonRecurrence_primeSemigroup_translate {P : Finset ℕ}
    (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p) (h : ℤ) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ intTranslatePos (primeSemigroup P) h,
        U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_primeSemigroup_translate hP_ne hP h
  exact exists_subsystemSpace_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

end SymbolicSemigroupApplications

end Papers.arxiv_2610_33710
