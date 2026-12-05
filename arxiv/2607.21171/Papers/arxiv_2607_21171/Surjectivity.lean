module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21171.Fibers
public import Papers.arxiv_2607_21171.Lifting

import Mathlib.Tactic.FinCases

/-!
# Surjectivity of Engel Maps on Trace-Zero $2 \times 2$ Matrices

This module proves the central lifting criteria and main surjectivity theorems for Engel word
maps $e_{m+1}^{\mathcal{O}}$ on $\mathrm{M}_2(\mathcal{O})$ and
$\mathfrak{sl}_2^\circ(\mathcal{O})$, where $\mathcal{O}$ is a complete local principal ideal
ring with residue field $k$ of characteristic $\neq 2$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_21171.prop_cyclic_nilpotent_central`: every lift in
  $\mathfrak{sl}_2^\circ(\mathcal{O})$ of a cyclic non-regular-semisimple element of
  $\mathfrak{sl}_2(k)$ lies in the image of $e_{m+1}^{\mathcal{O}}$.
- `Papers.arxiv_2607_21171.prop_regular_semisimple_central`: a lift in
  $\mathfrak{sl}_2^\circ(\mathcal{O})$ of a regular semisimple element
  $\mathbf{g} \in \mathfrak{sl}_2(k)$ lies in $\mathrm{im}(e_{m+1}^{\mathcal{O}})$ iff
  $\mathbf{g} \in \mathrm{im}(\bar e_{m+1})$.
- `Papers.arxiv_2607_21171.prop_lifting_central_result_1`: lifting criterion for any
  $A \in \mathfrak{sl}_2^\circ(\mathcal{O})$ with nonzero residue image $\bar A \neq 0$.
- `Papers.arxiv_2607_21171.lemma_splitting_scalar_and_trace_zero`: scalar plus trace-zero
  decomposition in $\mathrm{M}_2(\mathcal{O}_\ell)$ for $\ell \ge 1$.
- `Papers.arxiv_2607_21171.exists_pow_smul_sl_of_ne_zero_of_residue_eq_zero` and
  `Papers.arxiv_2607_21171.lemma_lift_of_zero`: factoring out $\pi^\mu$ from a nonzero lift
  of $0$ and lifting to $\mathrm{im}(e_{m+1}^{\mathcal{O}})$.
- `Papers.arxiv_2607_21171.theorem_th1`, `Papers.arxiv_2607_21171.theorem_th1_iff_forall`:
  $\mathrm{im}(e_{m+1}^{\mathcal{O}}) = \mathfrak{sl}_2^\circ(\mathcal{O})$ iff
  $\mathrm{im}(\bar e_{m+1}) = \mathfrak{sl}_2(k)$.
- `Papers.arxiv_2607_21171.lemma_from_m2_to_trace_zero`: adjusting level-$(\ell+1)$
  preimages from $\mathrm{M}_2(\mathcal{O}_{\ell+1})$ to
  $\mathfrak{sl}_2^\circ(\mathcal{O}_{\ell+1})$.
- `Papers.arxiv_2607_21171.theorem_th2`:
  $e_{m+1}^{\mathcal{O}} \colon \mathfrak{sl}_2^\circ(\mathcal{O})^2 \to
  \mathfrak{sl}_2^\circ(\mathcal{O})$ is surjective iff
  $\bar e_{m+1} \colon \mathfrak{sl}_2(k)^2 \to \mathfrak{sl}_2(k)$ is surjective.
- `Papers.arxiv_2607_21171.corollary_largeenough_of_field_surj`: conditional surjectivity over
  $\mathfrak{sl}_2^\circ(\mathcal{O})$ from surjectivity over $\mathfrak{sl}_2(k)$.

## Source correspondence

- Section 3 (`fibers.tex`, `arXiv:2607.21171`):
  - Proposition  (lines 84–90): `prop_cyclic_nilpotent_central`.
  - Proposition  (lines 138–145):
    `prop_regular_semisimple_central`.
- Section 4 (`surj.tex`, `arXiv:2607.21171`):
  - Proposition  (lines 4–14): `prop_lifting_central_result_1`.
  - Lemma  (lines 16–21):
    `lemma_splitting_scalar_and_trace_zero`.
  - Lemma  (lines 23–39): `lemma_lift_of_zero`.
  - Theorem  (lines 42–58): `theorem_th1`, `theorem_th1_iff_forall`.
  - Lemma  (lines 61–70): `lemma_from_m2_to_trace_zero`.
  - Theorem  (lines 73–100): `theorem_th2`.
  - Corollary  (lines 101–103): `corollary_largeenough_of_field_surj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix LieAlgebra.SpecialLinear

/-! ### Private algebraic helpers -/

section Helpers

private theorem trace_map_ringHom {R S F : Type*} [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S] {n : Type*} [Fintype n]
    (f : F) (M : Matrix n n R) :
    Matrix.trace (M.map f) = f (Matrix.trace M) := by
  simp [Matrix.trace, Matrix.diag, map_sum]

private theorem exists_lift_sl_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (g : sl (Fin 2) S) :
    ∃ A : sl (Fin 2) R, A.1.map f = g.1 := by
  obtain ⟨a₀₁, ha₀₁⟩ := hf (g.1 0 1)
  obtain ⟨a₁₀, ha₁₀⟩ := hf (g.1 1 0)
  obtain ⟨a₀₀, ha₀₀⟩ := hf (g.1 0 0)
  refine ⟨(TauCeti.slFinTwoEquivFun R).symm ![a₀₁, a₁₀, a₀₀], ?_⟩
  ext i j
  have htr : g.1 1 1 = -g.1 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero g
  fin_cases i <;> fin_cases j <;> simp [ha₀₁, ha₁₀, ha₀₀, htr]

private theorem range_engelMap_eq_sl_iff (R : Type*) [CommRing R] (m : ℕ) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) R : Set (Matrix (Fin 2) (Fin 2) R)) ↔
    ∀ A : sl (Fin 2) R,
      ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) R, engelMap (m + 1) h₁ h₂ = A.1 := by
  constructor
  · intro hrange A
    have hmem : A.1 ∈ Set.range (fun p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R =>
        engelMap (m + 1) p.1 p.2) := by
      rw [hrange]
      exact A.2
    obtain ⟨⟨h₁, h₂⟩, hsol⟩ := hmem
    exact ⟨h₁, h₂, hsol⟩
  · intro hall
    ext M
    simp only [Set.mem_range, Prod.exists, SetLike.mem_coe, LieAlgebra.SpecialLinear.mem_sl_iff]
    constructor
    · rintro ⟨h₁, h₂, rfl⟩
      exact trace_engelMap_succ m h₁ h₂
    · intro hM
      exact hall ⟨M, hM⟩

end Helpers

/-! ### Lifting criteria for nonzero residue reductions -/

section CentralCriteria

/-- Any lift in $\mathfrak{sl}_2^\circ(\mathcal{O})$ of a cyclic non-regular-semisimple
element of $\mathfrak{sl}_2(k)$ lies in the image of $e_{m+1}^{\mathcal{O}}$ on
$\mathrm{M}_2(\mathcal{O})$. -/
theorem prop_cyclic_nilpotent_central {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    (m : ℕ) (g : sl (Fin 2) (IsLocalRing.ResidueField O))
    (hcyc : IsCyclicMatrixField g.1) (hnreg : ¬ IsRegularSemisimpleField g.1)
    (A : sl (Fin 2) O) (hA : A.1.map (IsLocalRing.residue O) = g.1) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O, engelMap (m + 1) h₁ h₂ = A.1 := by
  obtain ⟨α₁, α₂, heng, _, hreg⟩ :=
    exists_fiber_nilpotent_regular_semisimple_of_cyclic_not_reg hcyc hnreg (m + 1)
  have hfib : (engelMap m α₁.1 α₂.1, α₂.1) ∈ engelFiber 1 g := by
    rw [mem_engelFiber_iff, engelMap_one, ← engelMap_succ]
    exact heng
  have hZ := lemma_fiber_one hcyc hfib
  have hO := lemma_fiber_ortho hreg
  obtain ⟨h₁, h₂, _, _, hsol⟩ := prop_adelic_two m α₁.1 α₂.1 hZ hO A (hA.trans heng.symm)
  exact ⟨h₁, h₂, hsol⟩

/-- Any lift in $\mathfrak{sl}_2^\circ(\mathcal{O})$ of a regular semisimple element
$\mathbf{g} \in \mathfrak{sl}_2(k)$ lies in the image of $e_{m+1}^{\mathcal{O}}$ if and only
if $\mathbf{g}$ lies in the image of $\bar e_{m+1}$ on $\mathrm{M}_2(k)$. -/
theorem prop_regular_semisimple_central {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m) (g : sl (Fin 2) (IsLocalRing.ResidueField O))
    (hg : IsRegularSemisimpleField g.1) (A : sl (Fin 2) O)
    (hA : A.1.map (IsLocalRing.residue O) = g.1) :
    (∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O, engelMap (m + 1) h₁ h₂ = A.1) ↔
      (∃ b₁ b₂ : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O),
        engelMap (m + 1) b₁ b₂ = g.1) := by
  constructor
  · rintro ⟨h₁, h₂, hsol⟩
    refine ⟨h₁.map (IsLocalRing.residue O), h₂.map (IsLocalRing.residue O), ?_⟩
    rw [← engelMap_map, hsol, hA]
  · rintro ⟨b₁, b₂, hb⟩
    have hreg : IsRegularSemisimpleField b₂ :=
      prop_h2_regular_semisimple hg hm hb.symm
    have hcyc : IsCyclicMatrixField g.1 := isCyclicMatrixField_of_isRegularSemisimple hg
    have hfib : (engelMap m b₁ b₂, b₂) ∈ engelFiber 1 g := by
      rw [mem_engelFiber_iff, engelMap_one, ← engelMap_succ]
      exact hb
    have hZ := lemma_fiber_one hcyc hfib
    have hO := lemma_fiber_ortho hreg
    obtain ⟨h₁, h₂, _, _, hsol⟩ := prop_adelic_two m b₁ b₂ hZ hO A (hA.trans hb.symm)
    exact ⟨h₁, h₂, hsol⟩

/-- Lifting criterion: if
$A \in \mathfrak{sl}_2^\circ(\mathcal{O})$ has nonzero reduction $\bar A \neq 0$ in
$\mathfrak{sl}_2(k)$, then $A \in \mathrm{im}(e_{m+1}^{\mathcal{O}})$ on
$\mathrm{M}_2(\mathcal{O})$ if and only if $\bar A \in \mathrm{im}(\bar e_{m+1})$ on
$\mathrm{M}_2(k)$. -/
theorem prop_lifting_central_result_1 {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m) (A : sl (Fin 2) O)
    (hAne : A.1.map (IsLocalRing.residue O) ≠ 0) :
    (∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O, engelMap (m + 1) h₁ h₂ = A.1) ↔
      (∃ b₁ b₂ : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O),
        engelMap (m + 1) b₁ b₂ = A.1.map (IsLocalRing.residue O)) := by
  let Abar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
    ⟨A.1.map (IsLocalRing.residue O), by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
      have hAtr : Matrix.trace A.1 = 0 := A.2
      rw [hAtr, map_zero]⟩
  have hAbar_ne : Abar ≠ 0 := by
    intro h0
    apply hAne
    exact congrArg Subtype.val h0
  have hcyc : IsCyclicMatrixField Abar.1 := isCyclicMatrixField_of_sl_ne_zero hAbar_ne
  by_cases hreg : IsRegularSemisimpleField Abar.1
  · exact prop_regular_semisimple_central hm Abar hreg A rfl
  · constructor
    · rintro ⟨h₁, h₂, hsol⟩
      refine ⟨h₁.map (IsLocalRing.residue O), h₂.map (IsLocalRing.residue O), ?_⟩
      rw [← engelMap_map, hsol]
    · rintro _
      exact prop_cyclic_nilpotent_central m Abar hcyc hreg A rfl

end CentralCriteria

/-! ### Scalar plus trace-zero splitting and lifts of zero -/

section LiftsOfZero

/-- Any matrix $g \in \mathrm{M}_2(\mathcal{O}_\ell)$ ($\ell \ge 1$) decomposes as a scalar
matrix plus a trace-zero matrix in $\mathfrak{sl}_2^\circ(\mathcal{O}_\ell)$. -/
theorem lemma_splitting_scalar_and_trace_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [NeZero (2 : IsLocalRing.ResidueField O)] (l : ℕ) (hl : 1 ≤ l)
    (g : Matrix (Fin 2) (Fin 2) (levelRing O l)) :
    ∃ (c : levelRing O l) (β : sl (Fin 2) (levelRing O l)),
      g = c • (1 : Matrix (Fin 2) (Fin 2) (levelRing O l)) + β.1 := by
  let _ : IsLocalRing (levelRing O l) := isLocalRing_levelRing O hl
  have _ : NeZero (2 : IsLocalRing.ResidueField (levelRing O l)) :=
    neZero_two_residueField_levelRing O l hl
  exact split_scalar_add_sl g

/-- Any nonzero lift $A \in \mathfrak{sl}_2^\circ(\mathcal{O})$ of $0 \in \mathfrak{sl}_2(k)$
factors as $A = \pi^\mu X$ with $\mu \ge 1$ and $X \in \mathfrak{sl}_2^\circ(\mathcal{O})$
having nonzero residue reduction $\bar X \neq 0$. -/
theorem exists_pow_smul_sl_of_ne_zero_of_residue_eq_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [IsHausdorff (IsLocalRing.maximalIdeal O) O] {π : O}
    (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π})
    {A : sl (Fin 2) O} (hAne : A ≠ 0) (hAbar : A.1.map (IsLocalRing.residue O) = 0) :
    ∃ (μ : ℕ) (X : sl (Fin 2) O),
      1 ≤ μ ∧ X.1.map (IsLocalRing.residue O) ≠ 0 ∧ A.1 = (π ^ μ) • X.1 := by
  classical
  have hex : ∃ j : ℕ, A.1.map (levelMk O (j + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAne
    ext : 1
    apply eq_of_map_levelMk_eq
    intro j
    simp [hall j]
  let j₀ : ℕ := Nat.find hex
  have hj₀_ne : A.1.map (levelMk O (j₀ + 1)) ≠ 0 := Nat.find_spec hex
  have hlevel1 : A.1.map (levelMk O 1) = 0 := by
    ext a b
    simp only [Matrix.map_apply, Matrix.zero_apply, levelMk_eq_zero_iff, pow_one]
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b)
      hAbar
    simpa [Matrix.map_apply] using hab
  have hj₀_ne_zero : j₀ ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hj₀_ne
    exact hj₀_ne hlevel1
  have hj₀_pos : 1 ≤ j₀ := Nat.pos_of_ne_zero hj₀_ne_zero
  have hj₀_zero : A.1.map (levelMk O j₀) = 0 := by
    have hlt : j₀ - 1 < j₀ := Nat.sub_lt hj₀_pos zero_lt_one
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    rw [Nat.sub_add_cancel hj₀_pos] at hnot
    exact hnot
  have hdvd : ∀ a b : Fin 2, ∃ c : O, A.1 a b = π ^ j₀ * c := by
    intro a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j₀) => M a b) hj₀_zero
    simp only [Matrix.map_apply, Matrix.zero_apply, levelMk_eq_zero_iff] at hab
    rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_def] at hab
    exact hab
  obtain ⟨u, hu⟩ := hdvd 0 1
  obtain ⟨v, hv⟩ := hdvd 1 0
  obtain ⟨δ, hδ⟩ := hdvd 0 0
  let X : sl (Fin 2) O := (TauCeti.slFinTwoEquivFun O).symm ![u, v, δ]
  have hAX : A.1 = (π ^ j₀) • X.1 := by
    have h11 : A.1 1 1 = π ^ j₀ * (-δ) := by
      rw [TauCeti.val_one_one_eq_neg_val_zero_zero A, hδ, mul_neg]
    ext i j
    have hXval : X.1 = Matrix.of ![![δ, u], ![v, -δ]] :=
      TauCeti.slFinTwoEquivFun_symm_apply ![u, v, δ]
    fin_cases i <;> fin_cases j <;> simp [hXval, hu, hv, hδ, h11]
  have hXbar : X.1.map (IsLocalRing.residue O) ≠ 0 := by
    intro hX0
    apply hj₀_ne
    ext a b
    simp only [Matrix.map_apply, Matrix.zero_apply, levelMk_eq_zero_iff]
    have hXab :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hX0
    simp only [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff] at hXab
    rw [hπ, Ideal.mem_span_singleton, dvd_def] at hXab
    obtain ⟨y, hy⟩ := hXab
    have hAab : A.1 a b = π ^ (j₀ + 1) * y := by
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) O => M a b) hAX
      simp only [Matrix.smul_apply, smul_eq_mul] at hmul
      rw [hmul, hy, pow_succ, mul_assoc]
    rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_def]
    exact ⟨y, hAab⟩
  exact ⟨j₀, X, hj₀_pos, hXbar, hAX⟩

/-- If $\bar e_{m+1}$ has image $\mathfrak{sl}_2(k)$, then any nonzero lift
$A \in \mathfrak{sl}_2^\circ(\mathcal{O})$ of $0 \in \mathfrak{sl}_2(k)$ belongs to
$\mathrm{im}(e_{m+1}^{\mathcal{O}})$. -/
theorem lemma_lift_of_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m)
    (hsurj : ∀ g : sl (Fin 2) (IsLocalRing.ResidueField O),
      ∃ x y : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O), engelMap (m + 1) x y = g.1)
    (A : sl (Fin 2) O) (hAne : A ≠ 0) (hAbar : A.1.map (IsLocalRing.residue O) = 0) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O, engelMap (m + 1) h₁ h₂ = A.1 := by
  obtain ⟨π, hπ⟩ := exists_generator_maximalIdeal O
  obtain ⟨μ, X, _, hXbar, hAX⟩ :=
    exists_pow_smul_sl_of_ne_zero_of_residue_eq_zero hπ hAne hAbar
  let Xbar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
    ⟨X.1.map (IsLocalRing.residue O), by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
      have hXtr : Matrix.trace X.1 = 0 := X.2
      rw [hXtr, map_zero]⟩
  obtain ⟨Λ₁, Λ₂, hΛ⟩ := (prop_lifting_central_result_1 hm X hXbar).mpr (hsurj Xbar)
  refine ⟨(π ^ μ) • Λ₁, Λ₂, ?_⟩
  rw [engelMap_smul_left, hΛ, ← hAX]

end LiftsOfZero

/-! ### First main theorem -/

section FirstMainTheorem

/-- Elementwise form of the first main theorem: every element of
$\mathfrak{sl}_2^\circ(\mathcal{O})$ lies in $\mathrm{im}(e_{m+1}^{\mathcal{O}})$ on
$\mathrm{M}_2(\mathcal{O})$ if and only if every element of $\mathfrak{sl}_2(k)$ lies in
$\mathrm{im}(\bar e_{m+1})$ on $\mathrm{M}_2(k)$. -/
theorem theorem_th1_iff_forall {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ A : sl (Fin 2) O, ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O, engelMap (m + 1) h₁ h₂ = A.1) ↔
      (∀ g : sl (Fin 2) (IsLocalRing.ResidueField O),
        ∃ b₁ b₂ : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O),
          engelMap (m + 1) b₁ b₂ = g.1) := by
  constructor
  · intro hOsurj g
    obtain ⟨A, hA⟩ := exists_lift_sl_of_surjective (IsLocalRing.residue O)
      IsLocalRing.residue_surjective g
    obtain ⟨h₁, h₂, hsol⟩ := hOsurj A
    refine ⟨h₁.map (IsLocalRing.residue O), h₂.map (IsLocalRing.residue O), ?_⟩
    rw [← engelMap_map, hsol, hA]
  · intro hksurj A
    by_cases hAbar : A.1.map (IsLocalRing.residue O) = 0
    · by_cases hA0 : A = 0
      · refine ⟨0, 0, ?_⟩
        simp [hA0]
      · exact lemma_lift_of_zero hm hksurj A hA0 hAbar
    · let Abar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
        ⟨A.1.map (IsLocalRing.residue O), by
          rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
          have hAtr : Matrix.trace A.1 = 0 := A.2
          rw [hAtr, map_zero]⟩
      exact (prop_lifting_central_result_1 hm A hAbar).mpr (hksurj Abar)

/-- First main theorem: $\mathrm{im}(e_{m+1}^{\mathcal{O}}) =
\mathfrak{sl}_2^\circ(\mathcal{O})$ as subsets of $\mathrm{M}_2(\mathcal{O})$ if and only if
$\mathrm{im}(\bar e_{m+1}) = \mathfrak{sl}_2(k)$ as subsets of $\mathrm{M}_2(k)$. -/
theorem theorem_th1 {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) O × Matrix (Fin 2) (Fin 2) O =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) O : Set (Matrix (Fin 2) (Fin 2) O)) ↔
    Set.range (fun p : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) ×
        Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) (IsLocalRing.ResidueField O) :
        Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O))) := by
  rw [range_engelMap_eq_sl_iff O m, range_engelMap_eq_sl_iff (IsLocalRing.ResidueField O) m]
  exact theorem_th1_iff_forall hm

end FirstMainTheorem

/-! ### Adjusting lifted preimages to trace zero and second main theorem -/

section SecondMainTheorem

/-- Adjusting a lifted preimage pair $(s_1, s_2) \in \mathrm{M}_2(\mathcal{O}_{\ell+1})^2$ of
trace-zero matrices $(h_1, h_2) \in \mathfrak{sl}_2^\circ(\mathcal{O}_\ell)^2$ to a trace-zero
preimage pair $(\widehat{s}_1, \widehat{s}_2) \in \mathfrak{sl}_2^\circ(\mathcal{O}_{\ell+1})^2$
preserving both reductions and $e_{m+1}^{\mathcal{O}_{\ell+1}}$ (generalizing Lemma
 by omitting the redundant intermediate element
$g = e_{m+1}^{\mathcal{O}_\ell}(h_1, h_2)$, which equals the reduction of $A$ automatically). -/
theorem lemma_from_m2_to_trace_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [NeZero (2 : IsLocalRing.ResidueField O)] {m l : ℕ} (hl : 1 ≤ l)
    (h₁ h₂ : sl (Fin 2) (levelRing O l)) (A : sl (Fin 2) (levelRing O (l + 1)))
    (s₁ s₂ : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1)))
    (hs₁ : s₁.map (levelProj O l) = h₁.1) (hs₂ : s₂.map (levelProj O l) = h₂.1)
    (hs : engelMap (m + 1) s₁ s₂ = A.1) :
    ∃ shat₁ shat₂ : sl (Fin 2) (levelRing O (l + 1)),
      shat₁.1.map (levelProj O l) = h₁.1 ∧
      shat₂.1.map (levelProj O l) = h₂.1 ∧
      engelMap (m + 1) shat₁.1 shat₂.1 = A.1 := by
  obtain ⟨c₁, shat₁, hs₁_eq⟩ :=
    lemma_splitting_scalar_and_trace_zero (l + 1) (Nat.le_succ_of_le hl) s₁
  obtain ⟨c₂, shat₂, hs₂_eq⟩ :=
    lemma_splitting_scalar_and_trace_zero (l + 1) (Nat.le_succ_of_le hl) s₂
  have hproj_c_eq_zero : ∀ (c : levelRing O (l + 1)) (shat : sl (Fin 2) (levelRing O (l + 1)))
      (h : sl (Fin 2) (levelRing O l)) (s : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1))),
      s = c • (1 : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1))) + shat.1 →
      s.map (levelProj O l) = h.1 →
      levelProj O l c = 0 := by
    intro c shat h s hs_eq hs_proj
    have htr_s : levelProj O l (Matrix.trace s) = 0 := by
      rw [← trace_map_ringHom, hs_proj]
      exact h.2
    have htr_split : Matrix.trace s = 2 * c := by
      rw [hs_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        show Matrix.trace shat.1 = 0 from shat.2, add_zero, smul_eq_mul, Nat.cast_ofNat, mul_comm]
    rw [htr_split, map_mul, map_ofNat] at htr_s
    exact (isUnit_two_levelRing O l).mul_right_eq_zero.mp htr_s
  have hc₁ : levelProj O l c₁ = 0 := hproj_c_eq_zero c₁ shat₁ h₁ s₁ hs₁_eq hs₁
  have hc₂ : levelProj O l c₂ = 0 := hproj_c_eq_zero c₂ shat₂ h₂ s₂ hs₂_eq hs₂
  have hshat_proj : ∀ (c : levelRing O (l + 1)) (shat : sl (Fin 2) (levelRing O (l + 1)))
      (h : sl (Fin 2) (levelRing O l)) (s : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1))),
      s = c • (1 : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1))) + shat.1 →
      s.map (levelProj O l) = h.1 →
      levelProj O l c = 0 →
      shat.1.map (levelProj O l) = h.1 := by
    intro c shat h s hs_eq hs_proj hc0
    ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O l) => M a b) hs_proj
    have hsab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O (l + 1)) => M a b) hs_eq
    simp only [Matrix.map_apply, hsab, Matrix.add_apply, Matrix.smul_apply, map_add, map_mul,
      smul_eq_mul, hc0, zero_mul, zero_add] at hab
    exact hab
  refine ⟨shat₁, shat₂, hshat_proj c₁ shat₁ h₁ s₁ hs₁_eq hs₁ hc₁,
    hshat_proj c₂ shat₂ h₂ s₂ hs₂_eq hs₂ hc₂, ?_⟩
  rw [← hs, hs₁_eq, hs₂_eq, add_comm (c₁ • _), engelMap_add_scalar_left,
    add_comm (c₂ • _), engelMap_add_scalar_right]

/-- Second main theorem: the restricted Engel map
$e_{m+1}^{\mathcal{O}} \colon \mathfrak{sl}_2^\circ(\mathcal{O})^2 \to
\mathfrak{sl}_2^\circ(\mathcal{O})$ is surjective if and only if
$\bar e_{m+1} \colon \mathfrak{sl}_2(k)^2 \to \mathfrak{sl}_2(k)$ is surjective. -/
theorem theorem_th2 {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (fun p : sl (Fin 2) O × sl (Fin 2) O => slEngelMap m p.1 p.2) ↔
      Function.Surjective (fun p : sl (Fin 2) (IsLocalRing.ResidueField O) ×
          sl (Fin 2) (IsLocalRing.ResidueField O) => slEngelMap m p.1 p.2) := by
  constructor
  · intro hOsurj g
    obtain ⟨A, hA⟩ := exists_lift_sl_of_surjective (IsLocalRing.residue O)
      IsLocalRing.residue_surjective g
    obtain ⟨⟨h₁, h₂⟩, hsol⟩ := hOsurj A
    let h₁bar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
      ⟨h₁.1.map (IsLocalRing.residue O), by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
        have htr : Matrix.trace h₁.1 = 0 := h₁.2
        rw [htr, map_zero]⟩
    let h₂bar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
      ⟨h₂.1.map (IsLocalRing.residue O), by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
        have htr : Matrix.trace h₂.1 = 0 := h₂.2
        rw [htr, map_zero]⟩
    refine ⟨(h₁bar, h₂bar), ?_⟩
    ext : 1
    have hval := congrArg Subtype.val hsol
    simp only [val_slEngelMap] at hval ⊢
    change engelMap (m + 1) (h₁.1.map (IsLocalRing.residue O))
      (h₂.1.map (IsLocalRing.residue O)) = g.1
    rw [← engelMap_map, hval, hA]
  · intro hksurj
    have step_nz : ∀ B : sl (Fin 2) O, B.1.map (IsLocalRing.residue O) ≠ 0 →
        ∃ h₁ h₂ : sl (Fin 2) O, slEngelMap m h₁ h₂ = B := by
      intro B hBne
      let Bbar : sl (Fin 2) (IsLocalRing.ResidueField O) :=
        ⟨B.1.map (IsLocalRing.residue O), by
          rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
          have htr : Matrix.trace B.1 = 0 := B.2
          rw [htr, map_zero]⟩
      have hBbar_ne : Bbar ≠ 0 := by
        intro h0
        exact hBne (congrArg Subtype.val h0)
      have hcyc : IsCyclicMatrixField Bbar.1 := isCyclicMatrixField_of_sl_ne_zero hBbar_ne
      have hex_pair : ∃ x₁ x₂ : sl (Fin 2) (IsLocalRing.ResidueField O),
          engelMap (m + 1) x₁.1 x₂.1 = Bbar.1 ∧ IsRegularSemisimpleField x₂.1 := by
        by_cases hreg : IsRegularSemisimpleField Bbar.1
        · obtain ⟨⟨x₁, x₂⟩, hx⟩ := hksurj Bbar
          have hxval : engelMap (m + 1) x₁.1 x₂.1 = Bbar.1 := by
            simpa [val_slEngelMap] using congrArg Subtype.val hx
          exact ⟨x₁, x₂, hxval, prop_h2_regular_semisimple hreg hm hxval.symm⟩
        · obtain ⟨x₁, x₂, hx, _, hxreg⟩ :=
            exists_fiber_nilpotent_regular_semisimple_of_cyclic_not_reg hcyc hreg (m + 1)
          exact ⟨x₁, x₂, hx, hxreg⟩
      obtain ⟨x₁, x₂, hx, hx₂_reg⟩ := hex_pair
      have hfib : (engelMap m x₁.1 x₂.1, x₂.1) ∈ engelFiber 1 Bbar := by
        rw [mem_engelFiber_iff, engelMap_one, ← engelMap_succ]
        exact hx
      have hZ := lemma_fiber_one hcyc hfib
      have hO := lemma_fiber_ortho hx₂_reg
      let P : ∀ j : ℕ, Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) →
          Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) → Prop := fun j Xj Yj =>
        Matrix.trace Xj = 0 ∧ Matrix.trace Yj = 0 ∧
        Xj.map (levelToResidue O (j + 1) (Nat.le_add_left 1 j)) = x₁.1 ∧
        Yj.map (levelToResidue O (j + 1) (Nat.le_add_left 1 j)) = x₂.1
      let X₀ : Matrix (Fin 2) (Fin 2) (levelRing O 1) :=
        x₁.1.map (levelOneEquivResidueField O).symm
      let Y₀ : Matrix (Fin 2) (Fin 2) (levelRing O 1) :=
        x₂.1.map (levelOneEquivResidueField O).symm
      have hX₀_tr : Matrix.trace X₀ = 0 := by
        dsimp only [X₀]
        rw [trace_map_ringHom]
        have htr : Matrix.trace x₁.1 = 0 := x₁.2
        rw [htr, map_zero]
      have hY₀_tr : Matrix.trace Y₀ = 0 := by
        dsimp only [Y₀]
        rw [trace_map_ringHom]
        have htr : Matrix.trace x₂.1 = 0 := x₂.2
        rw [htr, map_zero]
      have hX₀_res : X₀.map (levelToResidue O 1 le_rfl) = x₁.1 := by
        ext a b
        simp [X₀, Matrix.map_apply, ← levelOneEquivResidueField_eq_levelToResidue]
      have hY₀_res : Y₀.map (levelToResidue O 1 le_rfl) = x₂.1 := by
        ext a b
        simp [Y₀, Matrix.map_apply, ← levelOneEquivResidueField_eq_levelToResidue]
      have hsol₀ : engelMap (m + 1) X₀ Y₀ = B.1.map (levelMk O 1) := by
        dsimp only [X₀, Y₀]
        change engelMap (m + 1) (x₁.1.map ((levelOneEquivResidueField O).symm : _ →+* _))
            (x₂.1.map ((levelOneEquivResidueField O).symm : _ →+* _)) =
          B.1.map (levelMk O 1)
        rw [← engelMap_map]
        ext a b
        simp only [Matrix.map_apply, RingHom.coe_coe]
        apply (levelOneEquivResidueField O).injective
        rw [RingEquiv.apply_symm_apply, levelOneEquivResidueField_levelMk]
        have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) =>
          M a b) hx
        simpa [Bbar, Matrix.map_apply] using h1
      have hstep : ∀ (j : ℕ) (Xj Yj : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1))),
          P j Xj Yj → engelMap (m + 1) Xj Yj = B.1.map (levelMk O (j + 1)) →
          ∃ X' Y' : Matrix (Fin 2) (Fin 2) (levelRing O (j + 2)),
            P (j + 1) X' Y' ∧
            X'.map (levelProj O (j + 1)) = Xj ∧
            Y'.map (levelProj O (j + 1)) = Yj ∧
            engelMap (m + 1) X' Y' = B.1.map (levelMk O (j + 2)) := by
        intro j Xj Yj ⟨htrX, htrY, hXj, hYj⟩ hsol
        have hj : 1 ≤ j + 1 := Nat.le_add_left 1 j
        let Bj : sl (Fin 2) (levelRing O (j + 1)) :=
          ⟨B.1.map (levelMk O (j + 1)), by
            rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
            have htr : Matrix.trace B.1 = 0 := B.2
            rw [htr, map_zero]⟩
        let Bj1 : sl (Fin 2) (levelRing O (j + 2)) :=
          ⟨B.1.map (levelMk O (j + 2)), by
            rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
            have htr : Matrix.trace B.1 = 0 := B.2
            rw [htr, map_zero]⟩
        have hBj_proj : Bj1.1.map (levelProj O (j + 1)) = Bj.1 := by
          ext a b
          simp [Bj, Bj1, Matrix.map_apply]
        have hsol' : engelMap (m + 1) Xj Yj = Bj1.1.map (levelProj O (j + 1)) := by
          rw [hBj_proj]
          exact hsol
        obtain ⟨C₁, C₂, hC₁, hC₂, hCsol⟩ :=
          exists_lift_engelMap_succ_level m x₁.1 x₂.1 hZ hO hj Bj1 Xj Yj hXj hYj hsol'
        obtain ⟨shat₁, shat₂, hshat₁, hshat₂, hshatsol⟩ :=
          lemma_from_m2_to_trace_zero hj ⟨Xj, htrX⟩ ⟨Yj, htrY⟩ Bj1 C₁ C₂ hC₁ hC₂ hCsol
        have hshat₁_res :
            shat₁.1.map (levelToResidue O (j + 2) (Nat.le_add_left 1 (j + 1))) = x₁.1 := by
          ext a b
          simp only [Matrix.map_apply]
          rw [← levelToResidue_comp_levelProj O (j + 1) hj]
          have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) =>
            M a b) hshat₁
          have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) =>
            M a b) hXj
          simp only [Matrix.map_apply] at hab h1
          rw [hab, h1]
        have hshat₂_res :
            shat₂.1.map (levelToResidue O (j + 2) (Nat.le_add_left 1 (j + 1))) = x₂.1 := by
          ext a b
          simp only [Matrix.map_apply]
          rw [← levelToResidue_comp_levelProj O (j + 1) hj]
          have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) =>
            M a b) hshat₂
          have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) =>
            M a b) hYj
          simp only [Matrix.map_apply] at hab h2
          rw [hab, h2]
        exact ⟨shat₁.1, shat₂.1, ⟨shat₁.2, shat₂.2, hshat₁_res, hshat₂_res⟩,
          hshat₁, hshat₂, hshatsol⟩
      obtain ⟨h₁m, h₂m, _, _, hP_all, hsol⟩ :=
        lifting_complete_level_of_step m B.1 P X₀ Y₀
          ⟨hX₀_tr, hY₀_tr, hX₀_res, hY₀_res⟩ hsol₀ hstep
      have htr₁ : Matrix.trace h₁m = 0 :=
        trace_eq_zero_of_forall_levelMk fun j => (hP_all j).1
      have htr₂ : Matrix.trace h₂m = 0 :=
        trace_eq_zero_of_forall_levelMk fun j => (hP_all j).2.1
      refine ⟨⟨h₁m, htr₁⟩, ⟨h₂m, htr₂⟩, ?_⟩
      ext : 1
      rw [val_slEngelMap]
      exact hsol
    intro A
    by_cases hA0 : A = 0
    · refine ⟨(0, 0), ?_⟩
      ext : 1
      simp [val_slEngelMap, hA0]
    · by_cases hAbar : A.1.map (IsLocalRing.residue O) = 0
      · obtain ⟨π, hπ⟩ := exists_generator_maximalIdeal O
        obtain ⟨μ, X, _, hXbar, hAX⟩ :=
          exists_pow_smul_sl_of_ne_zero_of_residue_eq_zero hπ hA0 hAbar
        obtain ⟨g₁, g₂, hg⟩ := step_nz X hXbar
        refine ⟨((π ^ μ) • g₁, g₂), ?_⟩
        ext : 1
        have hgval : engelMap (m + 1) g₁.1 g₂.1 = X.1 := by
          simpa [val_slEngelMap] using congrArg Subtype.val hg
        rw [val_slEngelMap]
        change engelMap (m + 1) ((π ^ μ) • g₁.1) g₂.1 = A.1
        rw [engelMap_smul_left, hgval, ← hAX]
      · obtain ⟨h₁, h₂, hsol⟩ := step_nz A hAbar
        exact ⟨(h₁, h₂), hsol⟩

/-- Conditional form of Corollary : whenever the residue field $k$ satisfies
surjectivity of $\bar e_{m+1} \colon \mathfrak{sl}_2(k)^2 \to \mathfrak{sl}_2(k)$ (for instance
when $k$ is sufficiently large), the $(m+1)$-th Engel map
$e_{m+1}^{\mathcal{O}} \colon \mathfrak{sl}_2^\circ(\mathcal{O})^2 \to
\mathfrak{sl}_2^\circ(\mathcal{O})$ is surjective. -/
theorem corollary_largeenough_of_field_surj {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    {m : ℕ} (hm : 1 ≤ m)
    (hsurj : Function.Surjective (fun p : sl (Fin 2) (IsLocalRing.ResidueField O) ×
        sl (Fin 2) (IsLocalRing.ResidueField O) => slEngelMap m p.1 p.2)) :
    Function.Surjective (fun p : sl (Fin 2) O × sl (Fin 2) O => slEngelMap m p.1 p.2) :=
  (theorem_th2 hm).mpr hsurj

end SecondMainTheorem

end Papers.arxiv_2607_21171
