module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.Composition

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Adversary Lower Bounds for Ordered Search and Nested Ordered Search (`§4.2`, Appendix B)

This module formalizes Section 4.2 (`main.tex:329-390`) and Appendix B (`main.tex:862-983`) of
`arXiv:2604.08223`:

1. **Lemma 15 (`hilbert_matrix_bounds`, `lem:hilbert-matrix-bounds`, `main.tex:866-879`)**:
   - Harmonic lower bound `‖A_m‖ ∈ Ω(log m)` (`Real.log m / 2 ≤ ‖A_m‖`) and interval-masked
     Hilbert matrix upper bound `‖A_m ⊙ D_i^{A_m}‖ ≤ 2π`.
2. **Lemma 5 (`hsos_lower_bound`, `lem:hsos-lower-bound`, `main.tex:369-372`, `928-946`)**:
   - `Real.log m / (4 * π) ≤ SA(HSOS_m)` (`SA(HSOS_m) ∈ Ω(log m)`).
3. **Lemma 6 (`os_lower_bound`, `lem:os-lower-bound`, `main.tex:373-376`, `948-982`)**:
   - `Real.log m / (4 * π) ≤ SA(OS_m)` (`SA(OS_m) ∈ Ω(log m)`).
4. **Lemma 7 (`nos_lower_bound`, `lem:nos-lower-bound`, `main.tex:380-390`)**:
   - `(Real.log a * Real.log b) / (16 * π ^ 2) ≤ SA(NOS_{a, b})`
     (`SA(NOS_{a, b}) ∈ Ω(log a · log b)`).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Matrix PaperLib.Matrix PaperLib.Quantum

/-! ### 1. Lemma 15: Inverse-Distance and Hilbert Matrix Bounds (`main.tex:866-924`) -/

/-- **Lemma 15** (`lem:hilbert-matrix-bounds`, `main.tex:866-879`, explicit-constant form): for
every `m : ℕ`, `Real.log m / 2 ≤ ‖A_m‖` and `‖A_m ⊙ D_i^{A_m}‖ ≤ 2π` for all `i : Fin m`. -/
theorem hilbert_matrix_bounds (m : ℕ) :
    Real.log (m : ℝ) / 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) (invDistMatrix m)‖ ∧
      ∀ i : Fin m,
        ‖toEuclideanCLM (𝕜 := ℝ) ((invDistMatrix m).hadamard (intervalMask m i))‖ ≤
          2 * Real.pi :=
  ⟨log_div_two_le_opNorm_invDistMatrix m, opNorm_invDistMatrix_hadamard_intervalMask_le m⟩

/-- Asymptotic `Ω(log m)` form of **Lemma 15** (`lem:hilbert-matrix-bounds`, `main.tex:877`). -/
theorem hilbert_matrix_bounds_omega :
    ∃ c > (0 : ℝ), ∀ m : ℕ,
      c * Real.log (m : ℝ) ≤ ‖toEuclideanCLM (𝕜 := ℝ) (invDistMatrix m)‖ ∧
        ∀ i : Fin m,
          ‖toEuclideanCLM (𝕜 := ℝ) ((invDistMatrix m).hadamard (intervalMask m i))‖ ≤
            2 * Real.pi :=
  ⟨1 / 2, by norm_num, fun m ↦ by
    have ⟨h1, h2⟩ := hilbert_matrix_bounds m
    exact ⟨by linarith, h2⟩⟩

/-! ### 2. Lemma 5: Hidden-Symbol Ordered Search Lower Bound (`main.tex:369-372`, `928-946`) -/

/-- The tile distinguisher matrix `(hsosGenSearch m).tileDistinguisher i` equals the straddling
interval mask `intervalMask m i` (`main.tex:935-942`). -/
theorem tileDistinguisher_hsosGenSearch (m : ℕ) (i : Fin m) :
    (hsosGenSearch m).tileDistinguisher i = intervalMask m i := by
  ext x y
  rw [GeneralizedSearch.tileDistinguisher_apply, intervalMask_apply]
  have hcond : (∀ σ₁ σ₂ : OSSymbol, σ₁ ≠ σ₂ →
        (hsosGenSearch m).inst (σ₁, x) i ≠ (hsosGenSearch m).inst (σ₂, y) i) ↔
      ((x ≤ i ∧ i ≤ y) ∨ (y ≤ i ∧ i ≤ x)) := by
    simp only [hsosGenSearch_inst, hsosString_apply]
    rcases lt_trichotomy i x with hix | rfl | hxi <;>
      rcases lt_trichotomy i y with hiy | rfl | hyi
    · simp only [hix, hiy, ↓reduceIte]
      exact ⟨fun h ↦ absurd rfl (h .up .down (by decide)), fun h ↦ by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd hix (not_lt.mpr h1)
        · exact absurd hiy (not_lt.mpr h1)⟩
    · simp only [hix, lt_irrefl, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inr ⟨le_rfl, hix.le⟩, fun _ _ σ₂ _ ↦ by cases σ₂ <;> decide⟩
    · simp only [hix, not_lt.mpr hyi.le, hyi.ne', ↓reduceIte]
      exact ⟨fun _ ↦ Or.inr ⟨hyi.le, hix.le⟩, fun _ _ _ _ ↦ by decide⟩
    · simp only [lt_irrefl, hiy, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inl ⟨le_rfl, hiy.le⟩, fun _ σ₁ _ _ ↦ by cases σ₁ <;> decide⟩
    · simp only [lt_irrefl, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inl ⟨le_rfl, le_rfl⟩,
        fun _ σ₁ σ₂ hne ↦ by cases σ₁ <;> cases σ₂ <;> simp_all⟩
    · simp only [lt_irrefl, not_lt.mpr hyi.le, hyi.ne', ↓reduceIte]
      exact ⟨fun _ ↦ Or.inr ⟨hyi.le, le_rfl⟩, fun _ σ₁ _ _ ↦ by cases σ₁ <;> decide⟩
    · simp only [not_lt.mpr hxi.le, hxi.ne', hiy, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inl ⟨hxi.le, hiy.le⟩, fun _ _ _ _ ↦ by decide⟩
    · simp only [not_lt.mpr hxi.le, hxi.ne', lt_irrefl, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inl ⟨hxi.le, le_rfl⟩, fun _ _ σ₂ _ ↦ by cases σ₂ <;> decide⟩
    · simp only [not_lt.mpr hxi.le, hxi.ne', not_lt.mpr hyi.le, hyi.ne', ↓reduceIte]
      exact ⟨fun h ↦ absurd rfl (h .up .down (by decide)), fun h ↦ by
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd hyi (not_lt.mpr h2)
        · exact absurd hxi (not_lt.mpr h2)⟩
  by_cases h1 : ∀ σ₁ σ₂ : OSSymbol, σ₁ ≠ σ₂ →
      (hsosGenSearch m).inst (σ₁, x) i ≠ (hsosGenSearch m).inst (σ₂, y) i
  · have h2 := hcond.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  · have h2 := mt hcond.mpr h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- **Lemma 5** (`lem:hsos-lower-bound`, `main.tex:369-372`, explicit-constant form): for every
`m : ℕ`, `Real.log m / (4 * π) ≤ SA(HSOS_m)`. -/
theorem hsos_lower_bound_explicit (m : ℕ) :
    Real.log (m : ℝ) / (4 * Real.pi) ≤ (hsosGenSearch m).spectralAdversary := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have htile := (hsosGenSearch m).le_spectralAdversary_of_tile
    (A := invDistMatrix m) (isSymm_invDistMatrix m)
    (fun a b ↦ (invDistMatrix_pos m a b).le) hpi_pos fun i ↦ by
      rw [tileDistinguisher_hsosGenSearch m i]
      exact opNorm_invDistMatrix_hadamard_intervalMask_le m i
  have hlog := log_div_two_le_opNorm_invDistMatrix m
  calc
    Real.log (m : ℝ) / (4 * Real.pi)
        = (Real.log (m : ℝ) / 2) / (2 * Real.pi) := by ring
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (invDistMatrix m)‖ / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlog hpi_pos.le
    _ ≤ (hsosGenSearch m).spectralAdversary := htile

/-- Set-domain equivalence `SA(HSOSDomain m, HSOS_m) = (hsosGenSearch m).spectralAdversary`. -/
theorem spectralAdversary_hsos_eq (m : ℕ) :
    spectralAdversary (HSOSDomain m) (hiddenSymbolOrderedSearch m) =
      (hsosGenSearch m).spectralAdversary := by
  rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary (hsosDomainEquiv m)]
  refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _) (fun _ ↦ rfl) fun p ↦ ?_
  exact (hiddenSymbolOrderedSearch_hsosDomainEquiv m p).symm

/-- **Lemma 5** (`lem:hsos-lower-bound`, `main.tex:369-372`, `Ω(log m)` form):
`SA(HSOS_m) ∈ Ω(log m)` for all `m ∈ ℕ`. -/
theorem hsos_lower_bound :
    ∃ c > (0 : ℝ), ∀ m : ℕ,
      c * Real.log (m : ℝ) ≤ spectralAdversary (HSOSDomain m) (hiddenSymbolOrderedSearch m) :=
  ⟨1 / (4 * Real.pi), by positivity, fun m ↦ by
    rw [spectralAdversary_hsos_eq m]
    simpa [div_eq_inv_mul] using hsos_lower_bound_explicit m⟩

/-! ### 3. Lemma 6: Ordered Search Lower Bound (`main.tex:373-376`, `948-982`) -/

/-- **Lemma 6** (`lem:os-lower-bound`, `main.tex:373-376`, explicit-constant form): for every
`m : ℕ`, `Real.log m / (4 * π) ≤ SA(OS_m)`. -/
theorem os_lower_bound_explicit (m : ℕ) :
    Real.log (m : ℝ) / (4 * Real.pi) ≤ spectralAdversary (OSDomain m) (orderedSearch m) := by
  rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary (osDomainEquiv m)]
  have heq_id : indexedSpectralAdversary (fun k ↦ (osDomainEquiv m k).1)
      (fun k ↦ orderedSearch m (osDomainEquiv m k)) =
      indexedSpectralAdversary (osString m) id := by
    refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _) (fun _ ↦ rfl) fun k ↦ ?_
    exact (orderedSearch_osDomainEquiv m k).symm
  rw [heq_id]
  let Γ : Matrix (Fin m) (Fin m) ℝ := invDistMatrix m - 1
  have hΓ_sym : Γ.IsSymm := by
    ext x y
    change invDistMatrix m y x - (1 : Matrix (Fin m) (Fin m) ℝ) y x =
      invDistMatrix m x y - (1 : Matrix (Fin m) (Fin m) ℝ) x y
    rw [(isSymm_invDistMatrix m).apply y x, Matrix.one_apply, Matrix.one_apply]
    by_cases h : x = y <;> simp [h, eq_comm]
  have hΓ_nn : ∀ x y, 0 ≤ Γ x y := fun x y ↦ by
    change 0 ≤ invDistMatrix m x y - (1 : Matrix (Fin m) (Fin m) ℝ) x y
    by_cases h : x = y
    · subst h; simp [invDistMatrix_apply]
    · simpa [h] using (invDistMatrix_pos m x y).le
  have hΓ_adv : IsIndexedAdversary (osString m) id Γ := fun x y hne ↦ by
    have hxy : x ≠ y := fun h ↦ hne (by
      subst h
      change invDistMatrix m x x - (1 : Matrix (Fin m) (Fin m) ℝ) x x = 0
      simp [invDistMatrix_apply])
    exact ⟨fun h ↦ hxy (osString_injective m h), hxy⟩
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hmax_le : maxDistinguisherNorm (osString m) Γ ≤ 2 * Real.pi := by
    rw [maxDistinguisherNorm_le_iff hpi_pos.le]
    intro i
    have hmono : ‖toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (distinguisherMatrix (osString m) i))‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) ((invDistMatrix m).hadamard (intervalMask m i))‖ := by
      refine opNorm_toEuclideanCLM_mono_of_nonneg
        (fun x y ↦ by
          rw [hadamard_apply, distinguisherMatrix_apply]
          split_ifs <;> simp [hΓ_nn x y])
        fun x y ↦ ?_
      rw [hadamard_apply, hadamard_apply, distinguisherMatrix_apply, intervalMask_apply]
      by_cases hxy : x = y
      · subst hxy
        have hΓ0 : Γ x x = 0 := by
          change invDistMatrix m x x - (1 : Matrix (Fin m) (Fin m) ℝ) x x = 0
          simp [invDistMatrix_apply]
        rw [hΓ0, zero_mul]
        split_ifs
        · exact mul_nonneg (invDistMatrix_pos m x x).le zero_le_one
        · simp
      · have hΓ_eq : Γ x y = invDistMatrix m x y := by
          change invDistMatrix m x y - (1 : Matrix (Fin m) (Fin m) ℝ) x y = invDistMatrix m x y
          simp [hxy]
        rw [hΓ_eq]
        by_cases hne_str : osString m x i ≠ osString m y i
        · have hstrad : (x ≤ i ∧ i ≤ y) ∨ (y ≤ i ∧ i ≤ x) := by
            rcases lt_trichotomy i x with hix | rfl | hxi <;>
              rcases lt_trichotomy i y with hiy | rfl | hyi
            · exact absurd (by simp [osString_apply, hix, hiy]) hne_str
            · exact Or.inr ⟨le_rfl, hix.le⟩
            · exact Or.inr ⟨hyi.le, hix.le⟩
            · exact Or.inl ⟨le_rfl, hiy.le⟩
            · exact Or.inl ⟨le_rfl, le_rfl⟩
            · exact Or.inr ⟨hyi.le, le_rfl⟩
            · exact Or.inl ⟨hxi.le, hiy.le⟩
            · exact Or.inl ⟨hxi.le, le_rfl⟩
            · exact absurd (by
                simp [osString_apply, not_lt.mpr hxi.le, hxi.ne', not_lt.mpr hyi.le, hyi.ne'])
                hne_str
          simp [hne_str, hstrad]
        · simp only [hne_str, ↓reduceIte, mul_zero]
          split_ifs
          · exact mul_nonneg (invDistMatrix_pos m x y).le zero_le_one
          · simp
    exact hmono.trans (opNorm_invDistMatrix_hadamard_intervalMask_le m i)
  have hle_sa := le_indexedSpectralAdversary hΓ_sym hΓ_nn hΓ_adv
  have hlog := log_div_two_le_opNorm_invDistMatrix_sub_one m
  rcases (maxDistinguisherNorm_nonneg (osString m) Γ).eq_or_lt with h0 | hpos
  · have hΓ0 := eq_zero_of_maxDistinguisherNorm_eq_zero hΓ_adv h0.symm
    have hnorm0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ = 0 := by simp [hΓ0]
    have hlog0 : Real.log (m : ℝ) / 2 ≤ 0 := hlog.trans_eq hnorm0
    have hdiv0 : Real.log (m : ℝ) / (4 * Real.pi) ≤ 0 := by
      have : Real.log (m : ℝ) / (4 * Real.pi) = (Real.log (m : ℝ) / 2) / (2 * Real.pi) := by ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg hlog0 hpi_pos.le
    exact hdiv0.trans (indexedSpectralAdversary_nonneg _ _)
  · calc
      Real.log (m : ℝ) / (4 * Real.pi)
          = (Real.log (m : ℝ) / 2) / (2 * Real.pi) := by ring
      _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hlog hpi_pos.le
      _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDistinguisherNorm (osString m) Γ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hpos hmax_le
      _ ≤ indexedSpectralAdversary (osString m) id := hle_sa

/-- **Lemma 6** (`lem:os-lower-bound`, `main.tex:373-376`, `Ω(log m)` form):
`SA(OS_m) ∈ Ω(log m)` for all `m ∈ ℕ`. -/
theorem os_lower_bound :
    ∃ c > (0 : ℝ), ∀ m : ℕ,
      c * Real.log (m : ℝ) ≤ spectralAdversary (OSDomain m) (orderedSearch m) :=
  ⟨1 / (4 * Real.pi), by positivity, fun m ↦ by
    simpa [div_eq_inv_mul] using os_lower_bound_explicit m⟩

/-! ### 4. Lemma 7: Nested Ordered Search Lower Bound (`main.tex:380-390`) -/

/-- Parameterized `NOS_{a, b}` valuation on `Fin a × (Fin a → Fin b)` (`a` outer coordinates, each
an inner `HSOS_b` block of length `b`). -/
@[expose] def nosParamVal (a b : ℕ) :
    (Fin a × (Fin a → Fin b)) → (Sigma fun _ : Fin a ↦ Fin b) → HSOSSymbol :=
  compVal (osString a) (fun _ ↦ hsosGenSearch b)

/-- Coordinate evaluation of `nosParamVal a b (ℓ, C)` at `⟨i, j⟩`. -/
theorem nosParamVal_apply {a b : ℕ} (ℓ : Fin a) (C : Fin a → Fin b) (i : Fin a) (j : Fin b) :
    nosParamVal a b (ℓ, C) ⟨i, j⟩ =
      if j < C i then HSOSSymbol.rightArrow
      else if j = C i then
        if i < ℓ then HSOSSymbol.up
        else if i = ℓ then HSOSSymbol.star
        else HSOSSymbol.down
      else HSOSSymbol.leftArrow := by
  change hsosString b (osString a ℓ i, C i) j = _
  rw [hsosString_apply, osString_apply]
  split_ifs <;> simp

/-- Parameterized `NOS_{a, b}` answer map `(ℓ, C) ↦ ℓ` on `Fin a × (Fin a → Fin b)`. -/
@[expose] def nosParamFun (a b : ℕ) : (Fin a × (Fin a → Fin b)) → Fin a :=
  compFun id

/-- Membership equivalence identifying `compositeDomain` of `(hsosGenSearch b).domain` with
`NOSDomain a b`. -/
theorem mem_compositeDomain_iff_mem_nosDomain (a b : ℕ)
    (s : (Sigma fun _ : Fin a ↦ Fin b) → HSOSSymbol) :
    s ∈ compositeDomain (OSDomain a) (fun _ ↦ (hsosGenSearch b).domain)
        (fun _ x ↦ (x.2.choose).1) ↔
      s ∈ NOSDomain a b := by
  have hfn : ∀ hmem : ∀ p : Fin a, (fun q ↦ s ⟨p, q⟩) ∈ (hsosGenSearch b).domain,
      (fun p : Fin a ↦ ((hmem p).choose).1) =
        (fun p : Fin a ↦ hiddenSymbolOrderedSearch b ⟨fun q ↦ s ⟨p, q⟩, hmem p⟩) := by
    intro hmem
    funext p
    let sub : HSOSDomain b := ⟨fun q ↦ s ⟨p, q⟩, hmem p⟩
    have hspec : hsosString b ((hmem p).choose) = sub.1 := (hmem p).choose_spec
    have heq_pair : (hsosDomainEquiv b).symm sub = (hmem p).choose :=
      (hsosDomainEquiv b).injective
        ((hsosDomainEquiv b).apply_symm_apply sub |>.trans (Subtype.ext hspec.symm))
    exact (congrArg Prod.fst heq_pair).symm
  exact ⟨fun ⟨hmem, hos⟩ ↦ ⟨hmem, hfn hmem ▸ hos⟩,
    fun ⟨hmem, hos⟩ ↦ ⟨hmem, (hfn hmem).symm ▸ hos⟩⟩

/-- Bijection `(Fin a × (Fin a → Fin b)) ≃ NOSDomain a b` identifying parameterized and set-based
nested ordered search. -/
@[expose] noncomputable def nosParamEquiv (a b : ℕ) :
    (Fin a × (Fin a → Fin b)) ≃ NOSDomain a b :=
  ((osDomainEquiv a).prodCongr (Equiv.refl (Fin a → Fin b))).trans
    ((compositeParamEquiv (OSDomain a) (fun _ ↦ hsosGenSearch b)).trans
      (Equiv.subtypeEquivRight (mem_compositeDomain_iff_mem_nosDomain a b)))

/-- Equivalence `SA(NOSDomain a b, NOS_{a, b}) =
indexedSpectralAdversary (nosParamVal a b) (nosParamFun a b)`. -/
theorem spectralAdversary_nos_eq_param (a b : ℕ) :
    spectralAdversary (NOSDomain a b) (nestedOrderedSearch a b) =
      indexedSpectralAdversary (nosParamVal a b) (nosParamFun a b) := by
  rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary (nosParamEquiv a b)]
  refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _)
    (fun _ ↦ rfl) fun ⟨ℓ, w⟩ ↦ ?_
  let s := nosParamEquiv a b (ℓ, w)
  rw [Equiv.refl_apply]
  change ℓ = nestedOrderedSearch a b s
  rw [nestedOrderedSearch_apply]
  have hinner : (⟨fun p : Fin a ↦
      hiddenSymbolOrderedSearch b ⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩, s.2.choose_spec⟩ :
      OSDomain a) = osDomainEquiv a ℓ := by
    ext p
    have hs_val : (fun q ↦ s.1 ⟨p, q⟩) = hsosString b (osString a ℓ p, w p) := rfl
    have heq_sub : (⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩ : HSOSDomain b) =
        hsosDomainEquiv b (osString a ℓ p, w p) :=
      Subtype.ext hs_val
    change hiddenSymbolOrderedSearch b ⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩ = osString a ℓ p
    rw [heq_sub, hiddenSymbolOrderedSearch_hsosDomainEquiv]
  rw [hinner, orderedSearch_osDomainEquiv]

/-- **Lemma 7** (`lem:nos-lower-bound`, `main.tex:380-390`, explicit-constant form): for all
`a, b : ℕ`, `(Real.log a * Real.log b) / (16 * π ^ 2) ≤ SA(NOS_{a, b})`. -/
theorem nos_lower_bound_explicit (a b : ℕ) :
    (Real.log (a : ℝ) * Real.log (b : ℝ)) / (16 * Real.pi ^ 2) ≤
      spectralAdversary (NOSDomain a b) (nestedOrderedSearch a b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Real.log_zero, valueSpectralAdversary_nonneg]
  · rw [spectralAdversary_nos_eq_param a b]
    have hκ : (univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, mem_univ _⟩
    have hcomp := composition_with_generalized_search hκ (osString a) id
      (fun _ : Fin a ↦ hsosGenSearch b)
    have hinf_eq : (univ.inf' hκ fun _ : Fin a ↦ (hsosGenSearch b).spectralAdversary) =
        (hsosGenSearch b).spectralAdversary := by
      simp
    rw [hinf_eq] at hcomp
    have hos_eq : indexedSpectralAdversary (osString a) id =
        spectralAdversary (OSDomain a) (orderedSearch a) := by
      rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary (osDomainEquiv a)]
      refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _) (fun _ ↦ rfl) fun k ↦ ?_
      exact orderedSearch_osDomainEquiv a k
    rw [hos_eq] at hcomp
    have hos := os_lower_bound_explicit a
    have hhsos := hsos_lower_bound_explicit b
    have hlog_a_nn : 0 ≤ Real.log (a : ℝ) / (4 * Real.pi) :=
      div_nonneg (Real.log_natCast_nonneg a) (by positivity)
    have hlog_b_nn : 0 ≤ Real.log (b : ℝ) / (4 * Real.pi) :=
      div_nonneg (Real.log_natCast_nonneg b) (by positivity)
    calc
      (Real.log (a : ℝ) * Real.log (b : ℝ)) / (16 * Real.pi ^ 2)
          = (Real.log (a : ℝ) / (4 * Real.pi)) *
              (Real.log (b : ℝ) / (4 * Real.pi)) := by ring
      _ ≤ spectralAdversary (OSDomain a) (orderedSearch a) *
            (hsosGenSearch b).spectralAdversary :=
            mul_le_mul hos hhsos hlog_b_nn (valueSpectralAdversary_nonneg _ _)
      _ ≤ indexedSpectralAdversary (nosParamVal a b) (nosParamFun a b) := hcomp

/-- **Lemma 7** (`lem:nos-lower-bound`, `main.tex:380-390`, `Ω(log a · log b)` form):
`SA(NOS_{a, b}) ∈ Ω(log a · log b)` for all `a, b ∈ ℕ`. -/
theorem nos_lower_bound :
    ∃ c > (0 : ℝ), ∀ a b : ℕ,
      c * (Real.log (a : ℝ) * Real.log (b : ℝ)) ≤
        spectralAdversary (NOSDomain a b) (nestedOrderedSearch a b) :=
  ⟨1 / (16 * Real.pi ^ 2), by positivity, fun a b ↦ by
    simpa [div_eq_inv_mul] using nos_lower_bound_explicit a b⟩

end Papers.arxiv_2604_08223
