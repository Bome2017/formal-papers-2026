module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.LPVSystem

import Mathlib.Data.Fintype.BigOperators

/-!
# Realization, Minimality, and Isomorphism of LPV-SSAs via Associated SLSs

Establishes the one-to-one correspondence between `LPVSSA` realizations of a response map `H`
over an admissible scheduling set `P` and `SLS` realizations of `lpvAssocΨ S_sub`, preserving
span-reachability, observability, minimality, and isomorphism, together with the finite Hankel-rank
realizability criterion.

## Main declarations

- `Papers.arxiv_2607_03849.LPVSSA.realizes_iff_assocSLS`,
  `Papers.arxiv_2607_03849.lpvAssocΨ_eq_of_isIRRWith`: bidirectional realization bridge and
  uniqueness of `lpvAssocΨ S_sub`.
- `Papers.arxiv_2607_03849.LPVSSA.isSpanReachable_iff_assocSLS`,
  `Papers.arxiv_2607_03849.LPVSSA.isObservable_iff_assocSLS`,
  `Papers.arxiv_2607_03849.LPVSSA.isMinimal_iff_assocSLS`,
  `Papers.arxiv_2607_03849.LPVSSA.isIsomorphic_iff_assocSLS`: preservation of structural
  realization properties.
- `Papers.arxiv_2607_03849.realizes_lpv_iff_isIRRWith_finite_hankelSpace`,
  `Papers.arxiv_2607_03849.realizes_lpv_iff_finite_hankelSpace`: Hankel-rank realizability.
- `Papers.arxiv_2607_03849.isMinimal_lpv_iff`,
  `Papers.arxiv_2607_03849.minimal_lpv_isomorphic`: minimality and isomorphism up to state
  dimension.

## Source correspondence

Corresponds to Section 4.2 (LPV-SSA/SLS realization, span-reachability, observability, minimality,
and isomorphism results following \cite{Petreczky2016}) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

section RealizationCorrespondence

/-- An `LPVSSA` `S` realizes `H` over `P` if and only if `S.lpvAssocSLS` realizes
`lpvAssocΨ S_sub`, assuming `IsIRRWith P H S_sub` and `∀ i, Pi.single i 1 ∈ P`. -/
theorem LPVSSA.realizes_iff_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) :
    S.Realizes P H ↔ S.lpvAssocSLS.Realizes (lpvAssocΨ S_sub) := by
  constructor
  · intro hreal ⟨q₁, l⟩ v; ext row
    obtain ⟨⟨q₂, r⟩, rfl⟩ := finProdFinEquiv.surjective row; rw [lpvAssocΨ_apply]
    let t := v.length + 2
    let p : Fin t → ↥P := fun i ↦ ⟨Pi.single (irrBasisWord q₁ q₂ v i) 1, hP _⟩
    let u : Fin t → Fin m → ℝ := fun i ↦ if i.1 = 0 then Pi.single l (1 : ℝ) else 0
    rw [isIRRWith_def] at hIRR
    rw [LPVSSA.realizes_def, SSR.realizesGen_def] at hreal
    have hH1 := congrFun (hIRR t (by omega) p u) r
    have hH2 := congrFun (hreal () (seqPrefix t p u) (seqLast t p u (by omega))) r
    rw [LPVSSA.toSSR_B, lpv_toSSR_output_eq_impulse S P S.subMarkov
      (fun a b w ↦ S.subMarkov_word a b w) t (by omega) p u] at hH2
    rw [eval_irr_basis_single hP q₁ q₂ v l S_sub] at hH1
    rw [eval_irr_basis_single hP q₁ q₂ v l S.subMarkov, S.subMarkov_word] at hH2
    have hcol : S_sub ([q₁] ++ v ++ [q₂]) r l =
        (S.C q₂ * wordProd S.A v * S.B q₁) r l := by
      simpa [Matrix.mulVec_single] using hH1.symm.trans hH2
    rw [hcol, lpvAssocSLS_eval_entry]
  · exact fun hSLS ↦ S.realizes_of_assocSLS P H S_sub hIRR hSLS

/-- `lpvAssocΨ S_sub` depends only on `H` whenever `∀ i, Pi.single i 1 ∈ P`. -/
theorem lpvAssocΨ_eq_of_isIRRWith {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    {S₁ S₂ : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ}
    (h₁ : IsIRRWith P H S₁) (h₂ : IsIRRWith P H S₂) :
    lpvAssocΨ S₁ = lpvAssocΨ S₂ := by
  rw [isIRRWith_def] at h₁ h₂
  ext ⟨q₁, l⟩ v row; obtain ⟨⟨q₂, r⟩, rfl⟩ := finProdFinEquiv.surjective row
  rw [lpvAssocΨ_apply, lpvAssocΨ_apply]
  let t := v.length + 2
  let p : Fin t → ↥P := fun i ↦ ⟨Pi.single (irrBasisWord q₁ q₂ v i) 1, hP _⟩
  let u : Fin t → Fin m → ℝ := fun i ↦ if i.1 = 0 then Pi.single l (1 : ℝ) else 0
  have heq := congrFun ((h₁ t (by omega) p u).symm.trans (h₂ t (by omega) p u)) r
  rw [eval_irr_basis_single hP q₁ q₂ v l S₁, eval_irr_basis_single hP q₁ q₂ v l S₂] at heq
  simpa [Matrix.mulVec_single] using heq

/-- Correspondence `S ↔ S.lpvAssocSLS` preserves span-reachability whenever `P` contains all
standard unit vectors. -/
theorem LPVSSA.isSpanReachable_iff_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P) :
    (S.toSSR P).IsSpanReachable ↔ S.lpvAssocSLS.toSSR.IsSpanReachable := by
  rw [SSR.isSpanReachable_def, SLS.isSpanReachable_iff]; simp only [LPVSSA.toSSR_B]
  let S_lpv : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {x | ∃ (_u : Unit) (w : List (↥P × (Fin m → ℝ))),
      x = (S.toSSR P).state 0 w}
  let S_sls : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {x | ∃ (j : Fin np × Fin m) (w : List (Fin np)),
      x = wordProd S.lpvAssocSLS.A w *ᵥ S.lpvAssocSLS.B j}
  change S_lpv = ⊤ ↔ S_sls = ⊤
  have heq : S_lpv = S_sls := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨_, w, rfl⟩
      have hw_span : ∀ (w' : List (↥P × (Fin m → ℝ))) (x : Fin n → ℝ),
          x ∈ S_sls → (S.toSSR P).state x w' ∈ S_sls := fun w' ↦ by
        induction w' with
        | nil => intro x hx; simpa using hx
        | cons u w' ih =>
          intro x hx; rw [SSR.state_cons, LPVSSA.toSSR_f]; apply ih; apply Submodule.add_mem
          · rw [LPVSSA.evalA_def, Matrix.sum_mulVec]
            refine Submodule.sum_mem _ fun q _ ↦ ?_
            rw [Matrix.smul_mulVec]; refine Submodule.smul_mem _ _ ?_
            clear ih w'
            induction hx using Submodule.span_induction with
            | mem y hy =>
              obtain ⟨j, v, rfl⟩ := hy
              rw [Matrix.mulVec_mulVec, ← LPVSSA.lpvAssocSLS_A S q,
                ← wordProd_concat S.lpvAssocSLS.A]
              exact Submodule.subset_span ⟨j, v ++ [q], rfl⟩
            | zero => simp
            | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
            | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ ha
          · rw [LPVSSA.evalB_def, Matrix.sum_mulVec]
            refine Submodule.sum_mem _ fun q _ ↦ ?_
            rw [Matrix.smul_mulVec]; refine Submodule.smul_mem _ _ ?_
            have hv : S.B q *ᵥ u.2 = ∑ l : Fin m, u.2 l • (S.lpvAssocSLS.B (q, l)) := by
              ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, LPVSSA.lpvAssocSLS_B]
              exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
            rw [hv]; refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
            have hmem : wordProd S.lpvAssocSLS.A [] *ᵥ S.lpvAssocSLS.B (q, l) ∈ S_sls :=
              Submodule.subset_span ⟨(q, l), [], rfl⟩
            simpa [wordProd_nil] using hmem
      exact hw_span w 0 (Submodule.zero_mem S_sls)
    · rw [Submodule.span_le]; rintro _ ⟨⟨q, l⟩, w, rfl⟩
      let w0 : List (↥P × (Fin m → ℝ)) := (⟨Pi.single q (1 : ℝ), hP q⟩, Pi.single l (1 : ℝ)) ::
        w.map (fun a ↦ (⟨Pi.single a (1 : ℝ), hP a⟩, 0))
      have hw_eval : ∀ (v : List (Fin np)) (x : Fin n → ℝ),
          (S.toSSR P).state x (v.map fun a ↦ (⟨Pi.single a (1 : ℝ), hP a⟩, 0)) =
            wordProd S.lpvAssocSLS.A v *ᵥ x := fun v ↦ by
        induction v with
        | nil => intro x; simp [wordProd_nil]
        | cons a v ih =>
          intro x; rw [List.map_cons, SSR.state_cons, LPVSSA.toSSR_f, LPVSSA.evalA_single,
            Matrix.mulVec_zero, add_zero, ih, wordProd_cons, LPVSSA.lpvAssocSLS_A,
            Matrix.mulVec_mulVec]
      have hstate : (S.toSSR P).state 0 w0 =
          wordProd S.lpvAssocSLS.A w *ᵥ S.lpvAssocSLS.B (q, l) := by
        rw [show w0 = _ from rfl, SSR.state_cons, LPVSSA.toSSR_f, LPVSSA.evalB_single,
          Matrix.mulVec_zero, zero_add, hw_eval]
        congr 1; ext i; simp [Matrix.mulVec_single, LPVSSA.lpvAssocSLS_B]
      rw [← hstate]; exact Submodule.subset_span ⟨(), w0, rfl⟩
  rw [heq]

/-- Correspondence `S ↔ S.lpvAssocSLS` preserves observability when `[NeZero np]` and `P`
contains all standard unit vectors. -/
theorem LPVSSA.isObservable_iff_assocSLS {np m n ny : ℕ} [NeZero np] (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P) :
    (S.toSSR P).IsObservable ↔ S.lpvAssocSLS.toSSR.IsObservable := by
  rw [SSR.isObservable_def, SLS.isObservable_iff]; constructor
  · intro hobs x hx; by_contra hx0
    obtain ⟨w, ⟨p, v⟩, hne⟩ := hobs x 0 hx0; apply hne
    rw [SSR.output_def, SSR.output_def, LPVSSA.toSSR_h, LPVSSA.toSSR_h,
      lpv_toSSR_state_affine S P x w, lpv_toSSR_state_affine S P 0 w,
      Matrix.mulVec_zero, zero_add, Matrix.mulVec_add, LPVSSA.evalC_def, Matrix.sum_mulVec]
    have hword : ∀ (σ : Fin np) (u : List ↥P) (y : Fin n → ℝ),
        (∀ w' : List (Fin np),
          S.lpvAssocSLS.C *ᵥ (wordProd S.lpvAssocSLS.A w' *ᵥ y) = 0) →
        S.C σ *ᵥ (wordProd (fun z : ↥P ↦ S.evalA z.1) u *ᵥ y) = 0 := fun σ u ↦ by
      induction u with
      | nil =>
        intro y hy; have h0 := hy []; rw [wordProd_nil, Matrix.one_mulVec] at h0 ⊢
        ext r; simpa [Matrix.mulVec, dotProduct, LPVSSA.lpvAssocSLS_C_apply] using
          congrFun h0 (finProdFinEquiv (σ, r))
      | cons z u ih =>
        intro y hy
        rw [wordProd_cons, ← Matrix.mulVec_mulVec, LPVSSA.evalA_def, Matrix.sum_mulVec,
          Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact smul_eq_zero_of_right _ (ih (S.A q *ᵥ y) fun w' ↦ by
          rw [show wordProd S.lpvAssocSLS.A w' *ᵥ (S.A q *ᵥ y) =
            wordProd S.lpvAssocSLS.A (q :: w') *ᵥ y by
            rw [wordProd_cons, LPVSSA.lpvAssocSLS_A, Matrix.mulVec_mulVec]]
          exact hy (q :: w'))
    rw [Finset.sum_eq_zero fun σ _ ↦ by
      rw [Matrix.smul_mulVec]; exact smul_eq_zero_of_right _ (hword σ (w.map Prod.fst) x hx),
      zero_add]
  · intro hker x₀ x₁ hne
    have hnot : ¬ ∀ w : List (Fin np),
        S.lpvAssocSLS.C *ᵥ (wordProd S.lpvAssocSLS.A w *ᵥ (x₀ - x₁)) = 0 :=
      fun h ↦ sub_ne_zero.mpr hne (hker (x₀ - x₁) h)
    push Not at hnot; obtain ⟨w', hw'⟩ := hnot
    have hex : ∃ σ : Fin np, S.C σ *ᵥ (wordProd S.A w' *ᵥ (x₀ - x₁)) ≠ 0 := by
      by_contra hall; push Not at hall; apply hw'; ext row
      obtain ⟨⟨σ, r⟩, rfl⟩ := finProdFinEquiv.surjective row
      rw [LPVSSA.lpvAssocSLS_A_eq]
      simpa [Matrix.mulVec, dotProduct, LPVSSA.lpvAssocSLS_C_apply] using congrFun (hall σ) r
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨w'.map (fun a ↦ (⟨Pi.single a (1 : ℝ), hP a⟩, 0)),
      (⟨Pi.single σ (1 : ℝ), hP σ⟩, 0), fun heq ↦ hσ ?_⟩
    have hw_eval : ∀ v : List (Fin np), wordProd (fun y : ↥P ↦ S.evalA y.1)
        ((v.map (fun a ↦ (⟨Pi.single a (1 : ℝ), hP a⟩, (0 : Fin m → ℝ)))).map Prod.fst) =
        wordProd S.A v := fun v ↦ by
      induction v with
      | nil => simp [wordProd_nil]
      | cons a v ih =>
        rw [List.map_cons, List.map_cons, wordProd_cons, LPVSSA.evalA_single, ih, wordProd_cons]
    rw [SSR.output_def, SSR.output_def, LPVSSA.toSSR_h, LPVSSA.toSSR_h, LPVSSA.evalC_single,
      lpv_toSSR_state_affine S P x₀, lpv_toSSR_state_affine S P x₁, hw_eval w',
      Matrix.mulVec_add, Matrix.mulVec_add] at heq
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, add_right_cancel heq, sub_self]

/-- Correspondence `S ↔ S.lpvAssocSLS` preserves minimality whenever `IsIRRWith P H S_sub` and
`∀ i, Pi.single i 1 ∈ P`. -/
theorem LPVSSA.isMinimal_iff_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub) :
    S.IsMinimal P H ↔ S.lpvAssocSLS.IsMinimal (lpvAssocΨ S_sub) := by
  rw [LPVSSA.isMinimal_def, SLS.isMinimal_def, S.realizes_iff_assocSLS hP H S_sub hIRR]
  refine and_congr Iff.rfl ⟨fun h {n'} R' hR' ↦ h (lpvOfSLS R')
    (by rwa [(lpvOfSLS R').realizes_iff_assocSLS hP H S_sub hIRR, lpvAssocSLS_lpvOfSLS]),
    fun h {n'} S' hS' ↦ h S'.lpvAssocSLS
      ((S'.realizes_iff_assocSLS hP H S_sub hIRR).mp hS')⟩

/-- Correspondence `S ↔ S.lpvAssocSLS` preserves linear isomorphism. -/
theorem LPVSSA.isIsomorphic_iff_assocSLS {np m n ny : ℕ} (S₁ S₂ : LPVSSA np m n ny) :
    S₁.IsIsomorphic S₂ ↔ S₁.lpvAssocSLS.IsIsomorphic S₂.lpvAssocSLS := by
  rw [LPVSSA.isIsomorphic_def, SLS.isIsomorphic_def]
  simp only [LPVSSA.lpvAssocSLS_A_eq]
  refine exists_congr fun T ↦ and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine ⟨fun hB ⟨q, l⟩ ↦ ?_, fun hB q ↦ ?_⟩
    · ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, LPVSSA.lpvAssocSLS_B] using
        congrFun (congrFun (hB q) i) l
    · ext i l; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, LPVSSA.lpvAssocSLS_B] using
        congrFun (hB (q, l)) i
  · refine ⟨fun hC ↦ ?_, fun hC σ ↦ ?_⟩
    · ext row c; obtain ⟨⟨σ, r⟩, rfl⟩ := finProdFinEquiv.surjective row
      simpa [Matrix.mul_apply, LPVSSA.lpvAssocSLS_C_apply] using congrFun (congrFun (hC σ) r) c
    · ext r c; simpa [Matrix.mul_apply, LPVSSA.lpvAssocSLS_C_apply] using
        congrFun (congrFun hC (finProdFinEquiv (σ, r))) c

/-- Existence of an `LPVSSA` realization of `H` over `P` is equivalent to `H` admitting an IRR
whose associated SLS response family `lpvAssocΨ S_sub` has finite Hankel rank. -/
theorem realizes_lpv_iff_isIRRWith_finite_hankelSpace {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : LPVSSA np m n ny), S.Realizes P H) ↔
      ∃ S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ,
        IsIRRWith P H S_sub ∧ Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)) := by
  constructor
  · rintro ⟨n, S, hreal⟩
    refine ⟨S.subMarkov, S.realizes_subMarkov P H hreal,
      (realizes_sls_iff_finite_hankelSpace (lpvAssocΨ S.subMarkov)).mp ⟨n, S.lpvAssocSLS, ?_⟩⟩
    rw [SLS.realizes_def]
    rintro ⟨q₁, l⟩ v; ext row; obtain ⟨⟨q₂, r⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [lpvAssocΨ_apply, S.subMarkov_word, lpvAssocSLS_eval_entry]
  · rintro ⟨S_sub, hIRR, hfin⟩
    obtain ⟨n, R, hR⟩ := (realizes_sls_iff_finite_hankelSpace (lpvAssocΨ S_sub)).mpr hfin
    refine ⟨n, lpvOfSLS R, (lpvOfSLS R).realizes_of_assocSLS P H S_sub hIRR ?_⟩
    rwa [lpvAssocSLS_lpvOfSLS]

/-- Fixed-`S_sub` form of LPV realizability when `IsIRRWith P H S_sub` and
`∀ i, Pi.single i 1 ∈ P`. -/
theorem realizes_lpv_iff_finite_hankelSpace {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub) :
    (∃ (n : ℕ) (S : LPVSSA np m n ny), S.Realizes P H) ↔
      Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)) := by
  refine ⟨fun ⟨n, S, hreal⟩ ↦ (realizes_sls_iff_finite_hankelSpace (lpvAssocΨ S_sub)).mp
    ⟨n, S.lpvAssocSLS, (S.realizes_iff_assocSLS hP H S_sub hIRR).mp hreal⟩, fun hfin ↦ ?_⟩
  obtain ⟨n, R, hR⟩ := (realizes_sls_iff_finite_hankelSpace (lpvAssocΨ S_sub)).mpr hfin
  exact ⟨n, lpvOfSLS R, by rwa [(lpvOfSLS R).realizes_iff_assocSLS hP H S_sub hIRR,
    lpvAssocSLS_lpvOfSLS]⟩

/-- An `LPVSSA` realization `S` of `H` over `P` is minimal if and only if `(S.toSSR P)` is
span-reachable and observable. -/
theorem isMinimal_lpv_iff {np m ny : ℕ} [NeZero np] {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P) {n : ℕ} (S : LPVSSA np m n ny)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (hreal : S.Realizes P H) :
    S.IsMinimal P H ↔ (S.toSSR P).IsSpanReachable ∧ (S.toSSR P).IsObservable := by
  have hIRR : IsIRRWith P H S.subMarkov := S.realizes_subMarkov P H hreal
  rw [S.isMinimal_iff_assocSLS hP H S.subMarkov hIRR, isMinimal_sls_iff S.lpvAssocSLS
    (lpvAssocΨ S.subMarkov) ((S.realizes_iff_assocSLS hP H S.subMarkov hIRR).mp hreal),
    S.isSpanReachable_iff_assocSLS hP, S.isObservable_iff_assocSLS hP]

/-- Any two minimal `LPVSSA` realizations of `H` over `P` have the same state dimension and are
isomorphic. -/
theorem minimal_lpv_isomorphic {np m ny : ℕ} [NeZero np] {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    {n₁ n₂ : ℕ} (S₁ : LPVSSA np m n₁ ny) (S₂ : LPVSSA np m n₂ ny)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (h₁ : S₁.IsMinimal P H) (h₂ : S₂.IsMinimal P H) :
    ∃ hdim : n₁ = n₂, S₁.IsIsomorphic (hdim ▸ S₂) := by
  have hIRR : IsIRRWith P H S₁.subMarkov := S₁.realizes_subMarkov P H h₁.realizes
  obtain ⟨hdim, hiso⟩ := minimal_sls_isomorphic S₁.lpvAssocSLS S₂.lpvAssocSLS
    (lpvAssocΨ S₁.subMarkov) ((S₁.isMinimal_iff_assocSLS hP H S₁.subMarkov hIRR).mp h₁)
    ((S₂.isMinimal_iff_assocSLS hP H S₁.subMarkov hIRR).mp h₂)
  refine ⟨hdim, ?_⟩; subst hdim; exact (S₁.isIsomorphic_iff_assocSLS S₂).mpr hiso

end RealizationCorrespondence

end

end Papers.arxiv_2607_03849
