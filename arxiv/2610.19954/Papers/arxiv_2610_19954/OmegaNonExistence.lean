module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19954.OmegaDecomposition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Orbit Intersections, Invariant Subspaces, and Non-Existence of Positively Expansive Operators

This module formalizes the first half of Section 2 (through Theorem 2.5) of Antoni López-Martínez
and Quentin Menet, *Expansive operators on Fréchet spaces without continuous norm*
(`arXiv:2610.19954`):

- Helper infrastructure on closed finite-codimensional subspaces of `ω = ℕ → 𝕜` (including the
  seminorm kernels `omegaKer 𝕜 k = {x | omegaSeminorm 𝕜 k x = 0}`), preimages, finite
  intersections, and non-triviality (`E ≠ ⊥`).
- The shared finite-dimensional stabilization decomposition (`stabilize_iterPreimage_decomp`) for
  an injective operator `T : ω →L[𝕜] ω` and closed finite-codimensional `E ≤ ω` whose
  iterated preimage chain `E_n = ⋂_{k < n} T^{-k}(E)` is strictly decreasing.
- **Remark 2.3 (`\label{Rem:injectivity}`)**:
  `iInf_succ_comap_pow_eq_comap_iInf` and `iInf_succ_comap_pow_ne_bot_iff`.
- **Theorem 2.2 (`\label{The:intersect-n>=1}`)**:
  `iInf_comap_pow_ne_bot_of_injective` and `iInf_succ_comap_pow_ne_bot`.
- **Corollary 2.4** (and the general non-injective kernel remark):
  `exists_nontrivial_closed_invariant_submodule_le_of_injective` and
  `exists_nontrivial_closed_invariant_submodule`.
- **Theorem 2.5 (`\label{The:no.pos-exp.omega}`)**:
  `not_isPositivelyExpansive_pi_nat`, showing that no continuous linear operator `T : ω →L[𝕜] ω`
  is metrically positively expansive with respect to **any** pseudometric inducing the canonical
  topology of `ω`.

## Source correspondence

Corresponds to Section 2 (`\label{The:intersect-n>=1}`, `\label{Rem:injectivity}`, Corollary 2.4,
and `\label{The:no.pos-exp.omega}`) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Topology
open scoped NNReal ENat

section FiniteCodimHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The Fréchet space `ω = ℕ → 𝕜` is infinite-dimensional. -/
theorem not_finiteDimensional_pi_nat : ¬ FiniteDimensional 𝕜 (ℕ → 𝕜) := by
  classical
  intro hfin
  let n : ℕ := Module.finrank 𝕜 (ℕ → 𝕜) + 1
  have hli : LinearIndependent 𝕜 (fun i : Fin n ↦ (Pi.single (i : ℕ) (1 : 𝕜) : ℕ → 𝕜)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hi := congrFun hc (i : ℕ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
      simp [hne]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  have hcard : n ≤ Module.finrank 𝕜 (ℕ → 𝕜) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- Any submodule of `ω = ℕ → 𝕜` with finite-dimensional quotient is nonzero (`E ≠ ⊥`). -/
theorem ne_bot_of_finiteDimensional_quotient {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) : E ≠ ⊥ := by
  intro hbot
  have hfin : FiniteDimensional 𝕜 (ℕ → 𝕜) :=
    (Submodule.quotEquivOfEqBot E hbot).finiteDimensional
  exact not_finiteDimensional_pi_nat hfin

/-- The preimage of a finite-codimensional submodule of `ω` under a linear endomorphism is also
finite-codimensional. -/
theorem finiteDimensional_quotient_comap {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) (f : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) :
    FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E.comap f) := by
  let ψ : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜) ⧸ E := E.mkQ.comp f
  have hker : E.comap f ≤ LinearMap.ker ψ := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero E).mpr hx
  let q : (ℕ → 𝕜) ⧸ E.comap f →ₗ[𝕜] (ℕ → 𝕜) ⧸ E := (E.comap f).liftQ ψ hker
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    change E.mkQ (f x) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hz
  exact FiniteDimensional.of_injective q hq_inj

/-- The intersection of two finite-codimensional submodules of `ω` is finite-codimensional. -/
theorem finiteDimensional_quotient_inf {A B : Submodule 𝕜 (ℕ → 𝕜)}
    (hA : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ A)) (hB : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ B)) :
    FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ (A ⊓ B)) := by
  let ψ : (ℕ → 𝕜) →ₗ[𝕜] ((ℕ → 𝕜) ⧸ A) × ((ℕ → 𝕜) ⧸ B) := LinearMap.prod A.mkQ B.mkQ
  have hker : A ⊓ B ≤ LinearMap.ker ψ := fun x ⟨hxA, hxB⟩ ↦ by
    rw [LinearMap.mem_ker, LinearMap.prod_apply]
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero A).mpr hxA)
      ((Submodule.Quotient.mk_eq_zero B).mpr hxB)
  let q : (ℕ → 𝕜) ⧸ (A ⊓ B) →ₗ[𝕜] ((ℕ → 𝕜) ⧸ A) × ((ℕ → 𝕜) ⧸ B) := (A ⊓ B).liftQ ψ hker
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    change (A.mkQ x, B.mkQ x) = (0, 0) at hz
    have hxA : x ∈ A := (Submodule.Quotient.mk_eq_zero A).mp (congrArg Prod.fst hz)
    have hxB : x ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (congrArg Prod.snd hz)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨hxA, hxB⟩
  exact FiniteDimensional.of_injective q hq_inj

/-- If `E ≤ ω` is finite-codimensional, then `M ⧸ E.comap M.subtype` is finite-dimensional for
any submodule `M ≤ ω`. -/
theorem finiteDimensional_submodule_quotient_comap {M E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) :
    FiniteDimensional 𝕜 (M ⧸ E.comap M.subtype) := by
  let ψ : M →ₗ[𝕜] (ℕ → 𝕜) ⧸ E := E.mkQ.comp M.subtype
  have hker : E.comap M.subtype ≤ LinearMap.ker ψ := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero E).mpr hx
  let q : M ⧸ E.comap M.subtype →ₗ[𝕜] (ℕ → 𝕜) ⧸ E := (E.comap M.subtype).liftQ ψ hker
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    change E.mkQ (x : ℕ → 𝕜) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hz
  exact FiniteDimensional.of_injective q hq_inj

/-- The kernel `ker (omegaSeminorm 𝕜 k) = {x : ℕ → 𝕜 | ∀ j ≤ k, x j = 0}` as a closed
finite-codimensional submodule of `ω = ℕ → 𝕜`. -/
def omegaKer (𝕜 : Type*) [Semiring 𝕜] (k : ℕ) : Submodule 𝕜 (ℕ → 𝕜) where
  carrier := {x : ℕ → 𝕜 | ∀ j ≤ k, x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' c x hx j hj := by simp [hx j hj]

/-- Membership in `omegaKer 𝕜 k` means vanishing on coordinates `0 ≤ j ≤ k`. -/
@[simp]
lemma mem_omegaKer_iff {k : ℕ} {x : ℕ → 𝕜} :
    x ∈ omegaKer 𝕜 k ↔ ∀ j ≤ k, x j = 0 := Iff.rfl

/-- `x ∈ omegaKer 𝕜 k` if and only if `omegaSeminorm 𝕜 k x = 0`. -/
lemma mem_omegaKer_iff_omegaSeminorm_eq_zero {k : ℕ} {x : ℕ → 𝕜} :
    x ∈ omegaKer 𝕜 k ↔ omegaSeminorm 𝕜 k x = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ (apply_nonneg _ _), fun h j hj ↦ ?_⟩
  · refine (omegaSeminorm_apply_le_iff 𝕜 le_rfl).mpr fun j hj ↦ ?_
    rw [mem_omegaKer_iff.mp h j hj, norm_zero]
  · exact norm_le_zero_iff.mp ((omegaSeminorm_apply_le_iff 𝕜 le_rfl).mp h.le j hj)

/-- `omegaKer 𝕜 k` is closed in `ω = ℕ → 𝕜`. -/
theorem isClosed_omegaKer (k : ℕ) : IsClosed (omegaKer 𝕜 k : Set (ℕ → 𝕜)) := by
  have heq : (omegaKer 𝕜 k : Set (ℕ → 𝕜)) =
      ⋂ j ∈ Finset.range (k + 1), {x : ℕ → 𝕜 | x j = 0} := by
    ext x
    simp
  rw [heq]
  exact isClosed_biInter fun j _ ↦ isClosed_eq (continuous_apply j) continuous_const

/-- `omegaKer 𝕜 k` has finite codimension in `ω = ℕ → 𝕜`. -/
theorem finiteDimensional_quotient_omegaKer (k : ℕ) :
    FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ omegaKer 𝕜 k) := by
  let ψ : (ℕ → 𝕜) →ₗ[𝕜] (Fin (k + 1) → 𝕜) :=
    { toFun := fun x j ↦ x (j : ℕ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : omegaKer 𝕜 k ≤ LinearMap.ker ψ := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    ext j
    exact mem_omegaKer_iff.mp hx j (Nat.lt_succ_iff.mp j.2)
  let q : (ℕ → 𝕜) ⧸ omegaKer 𝕜 k →ₗ[𝕜] (Fin (k + 1) → 𝕜) := (omegaKer 𝕜 k).liftQ ψ hker
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    change ψ x = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_omegaKer_iff]
    intro j hj
    exact congrFun hz ⟨j, Nat.lt_succ_of_le hj⟩
  exact FiniteDimensional.of_injective q hq_inj

/-- `omegaKer 𝕜 k` is a proper submodule of `ω = ℕ → 𝕜`. -/
theorem omegaKer_ne_top (k : ℕ) : omegaKer 𝕜 k ≠ ⊤ := by
  classical
  intro htop
  have hmem : (Pi.single 0 (1 : 𝕜) : ℕ → 𝕜) ∈ omegaKer 𝕜 k := htop ▸ Submodule.mem_top
  have h0 := mem_omegaKer_iff.mp hmem 0 (Nat.zero_le k)
  simp at h0

end FiniteCodimHelpers

section IteratedPreimage

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Finite iterated preimage `E_n = ⋂_{j < n} T^{-j}(E)` for `T : ω →L[𝕜] ω` and `E ≤ ω`,
defined recursively so `iterPreimage T E 0 = ⊤`. -/
def iterPreimage (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (E : Submodule 𝕜 (ℕ → 𝕜)) :
    ℕ → Submodule 𝕜 (ℕ → 𝕜)
  | 0 => ⊤
  | n + 1 => iterPreimage T E n ⊓
      E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))

@[simp]
lemma iterPreimage_zero (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (E : Submodule 𝕜 (ℕ → 𝕜)) :
    iterPreimage T E 0 = ⊤ := rfl

lemma iterPreimage_succ (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (E : Submodule 𝕜 (ℕ → 𝕜)) (n : ℕ) :
    iterPreimage T E (n + 1) = iterPreimage T E n ⊓
      E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := rfl

lemma mem_iterPreimage_iff {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)} {E : Submodule 𝕜 (ℕ → 𝕜)}
    {n : ℕ} {x : ℕ → 𝕜} :
    x ∈ iterPreimage T E n ↔ ∀ j < n, (T ^ j) x ∈ E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterPreimage_succ, Submodule.mem_inf, ih, Submodule.mem_comap]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_,
      fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

lemma antitone_iterPreimage (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (E : Submodule 𝕜 (ℕ → 𝕜)) :
    Antitone (iterPreimage T E) :=
  antitone_nat_of_succ_le fun n ↦ by rw [iterPreimage_succ]; exact inf_le_left

lemma isClosed_iterPreimage {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)} {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE_closed : IsClosed (E : Set (ℕ → 𝕜))) (n : ℕ) :
    IsClosed (iterPreimage T E n : Set (ℕ → 𝕜)) := by
  induction n with
  | zero => simp [isClosed_univ]
  | succ n ih =>
    rw [iterPreimage_succ, Submodule.coe_inf]
    refine ih.inter (hE_closed.preimage (T ^ n).continuous)

lemma finiteDimensional_quotient_iterPreimage {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)}
    {E : Submodule 𝕜 (ℕ → 𝕜)} (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) (n : ℕ) :
    FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ iterPreimage T E n) := by
  induction n with
  | zero =>
    change FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ (⊤ : Submodule 𝕜 (ℕ → 𝕜)))
    infer_instance
  | succ n ih =>
    rw [iterPreimage_succ]
    exact finiteDimensional_quotient_inf ih (finiteDimensional_quotient_comap hE_cofin _)

lemma iInf_iterPreimage_eq {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)} (E : Submodule 𝕜 (ℕ → 𝕜)) :
    (⨅ n : ℕ, iterPreimage T E (n + 1)) =
      ⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
  ext x
  simp only [Submodule.mem_iInf, mem_iterPreimage_iff, Submodule.mem_comap]
  exact ⟨fun h j ↦ h j j (Nat.lt_succ_self j), fun h n j _ ↦ h j⟩

lemma iInf_iterPreimage_eq' {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)} (E : Submodule 𝕜 (ℕ → 𝕜)) :
    (⨅ n : ℕ, iterPreimage T E n) =
      ⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
  rw [← iInf_iterPreimage_eq]
  refine le_antisymm (le_iInf fun n ↦ iInf_le _ (n + 1)) (le_iInf fun n ↦ ?_)
  cases n with
  | zero => exact le_top
  | succ m => exact iInf_le _ m

lemma iterPreimage_stabilize_of_eq {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)} {E : Submodule 𝕜 (ℕ → 𝕜)}
    {n : ℕ} (heq : iterPreimage T E n = iterPreimage T E (n + 1)) :
    (⨅ k : ℕ, E.comap ((T ^ k : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) =
      iterPreimage T E n := by
  have hle : ∀ k : ℕ, n ≤ k → iterPreimage T E k = iterPreimage T E n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      refine le_antisymm (antitone_iterPreimage T E (Nat.le_succ_of_le hm)) ?_
      rw [← ih]
      intro x hx
      rw [iterPreimage_succ, Submodule.mem_inf]
      refine ⟨hx, ?_⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hshift : (T ^ (m - n)) x ∈ iterPreimage T E n := by
        rw [mem_iterPreimage_iff]
        intro j hj
        have h1 := mem_iterPreimage_iff.mp hx (j + (m - n)) (by omega)
        have hpow : (T ^ (j + (m - n))) x = (T ^ j) ((T ^ (m - n)) x) := by
          rw [pow_add]; rfl
        rwa [← hpow]
      have hshift1 : (T ^ (m - n)) x ∈ iterPreimage T E (n + 1) := heq ▸ hshift
      have hres := mem_iterPreimage_iff.mp hshift1 n (Nat.lt_succ_self n)
      have hpow : (T ^ n) ((T ^ (m - n)) x) = (T ^ m) x := by
        calc (T ^ n) ((T ^ (m - n)) x) = (T ^ n * T ^ (m - n)) x := rfl
          _ = (T ^ (n + (m - n))) x := by rw [← pow_add]
          _ = (T ^ m) x := by rw [Nat.add_sub_of_le hm]
      rwa [hpow] at hres
  rw [← iInf_iterPreimage_eq']
  refine le_antisymm (iInf_le _ n) (le_iInf fun k ↦ ?_)
  rcases le_total n k with hnk | hkn
  · rw [hle k hnk]
  · exact antitone_iterPreimage T E hkn

private lemma finrank_map_mkQ_eq {M₀ E₁ F₀ : Submodule 𝕜 (ℕ → 𝕜)}
    (hF_le : F₀ ≤ M₀) (hsup : F₀ ⊔ E₁ = M₀) (hdisj : Disjoint F₀ E₁) :
    (F₀.map E₁.mkQ = M₀.map E₁.mkQ) ∧
      Module.finrank 𝕜 (M₀.map E₁.mkQ) = Module.finrank 𝕜 F₀ := by
  have hmap : F₀.map E₁.mkQ = M₀.map E₁.mkQ := by
    refine le_antisymm (Submodule.map_mono hF_le) ?_
    intro q hq
    obtain ⟨x, hxM, rfl⟩ := hq
    have hx_sup : x ∈ F₀ ⊔ E₁ := hsup.symm ▸ hxM
    rw [Submodule.mem_sup] at hx_sup
    obtain ⟨f, hf, e, he, rfl⟩ := hx_sup
    refine ⟨f, hf, ?_⟩
    have he0 : E₁.mkQ e = 0 :=
      (Submodule.mkQ_apply E₁ e).trans ((Submodule.Quotient.mk_eq_zero (p := E₁)).mpr he)
    simp only [map_add, he0, add_zero]
  have hinj : Function.Injective (E₁.mkQ.comp F₀.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨f, hf⟩ hf0
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hf0
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj f hf hf0)
  have hfr : Module.finrank 𝕜 (F₀.map E₁.mkQ) = Module.finrank 𝕜 F₀ := by
    have hrange : (E₁.mkQ.comp F₀.subtype).range = F₀.map E₁.mkQ := by
      ext q; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  exact ⟨hmap, hmap ▸ hfr⟩

/-- Shared stabilization decomposition for an injective operator `T : ω →L[𝕜] ω` and closed
finite-codimensional `E ≤ ω` when `iterPreimage T E` is strictly decreasing: yields complements
`F_n` of `E_{n+1}` in `E_n` (with `F_n ≠ ⊥`) and `N : ℕ` such that every `x ∈ E_n` (`n ≥ N`)
decomposes as `x = T s + m` with `s ∈ E_{n+1}` and `m ∈ ⨅ k, T^{-k}(E)`. -/
theorem stabilize_iterPreimage_decomp {T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)}
    (hT_inj : Function.Injective T) {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE_closed : IsClosed (E : Set (ℕ → 𝕜)))
    (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E))
    (hstrict : ∀ n : ℕ, iterPreimage T E n ≠ iterPreimage T E (n + 1)) :
    ∃ (F : ℕ → Submodule 𝕜 (ℕ → 𝕜)) (N : ℕ),
      (∀ n : ℕ, FiniteDimensional 𝕜 (F n)) ∧
      (∀ n : ℕ, F n ≤ iterPreimage T E n) ∧
      (∀ n : ℕ, F n ⊔ iterPreimage T E (n + 1) = iterPreimage T E n) ∧
      (∀ n : ℕ, Disjoint (F n) (iterPreimage T E (n + 1))) ∧
      (∀ n : ℕ, 0 < Module.finrank 𝕜 (F n)) ∧
      (∀ n ≥ N, ∀ x ∈ iterPreimage T E n, ∃ s ∈ iterPreimage T E (n + 1),
        ∃ m ∈ ⨅ k : ℕ, E.comap ((T ^ k : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)),
          x = T s + m) := by
  classical
  let E1 : ℕ → Submodule 𝕜 (ℕ → 𝕜) := fun n ↦ iterPreimage T E (n + 1)
  have hE1_anti : Antitone E1 := fun m n hmn ↦ antitone_iterPreimage T E (Nat.succ_le_succ hmn)
  have hE1_closed : ∀ n : ℕ, IsClosed (E1 n : Set (ℕ → 𝕜)) :=
    fun n ↦ isClosed_iterPreimage hE_closed (n + 1)
  have hE1_cofin : ∀ n : ℕ,
      FiniteDimensional 𝕜 (↥(⊤ : Submodule 𝕜 (ℕ → 𝕜)) ⧸
        (E1 n).comap (⊤ : Submodule 𝕜 (ℕ → 𝕜)).subtype) := fun n ↦
    finiteDimensional_submodule_quotient_comap
      (finiteDimensional_quotient_iterPreimage hE_cofin (n + 1))
  obtain ⟨F, hF_fin, hF0, hFn, hF_tend, _⟩ :=
    exists_finDim_compl_seq_of_antitone_finiteCodim (⊤ : Submodule 𝕜 (ℕ → 𝕜)) isClosed_univ E1
      (fun _ ↦ le_top) hE1_anti hE1_closed hE1_cofin
  have hF_le : ∀ n : ℕ, F n ≤ iterPreimage T E n := fun n ↦ by
    cases n with
    | zero => exact hF0.1
    | succ m => exact (hFn m).1
  have hF_sup : ∀ n : ℕ, F n ⊔ iterPreimage T E (n + 1) = iterPreimage T E n := fun n ↦ by
    cases n with
    | zero => exact hF0.2.1
    | succ m => exact (hFn m).2.1
  have hF_disj : ∀ n : ℕ, Disjoint (F n) (iterPreimage T E (n + 1)) := fun n ↦ by
    cases n with
    | zero => exact hF0.2.2
    | succ m => exact (hFn m).2.2
  have hF_pos : ∀ n : ℕ, 0 < Module.finrank 𝕜 (F n) := by
    intro n
    have hne : F n ≠ ⊥ := by
      intro hbot
      have heq := hF_sup n
      rw [hbot, bot_sup_eq] at heq
      exact hstrict n heq.symm
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : Nontrivial (F n) := ⟨⟨⟨v, hv⟩, 0, Subtype.coe_ne_coe.mp hv0⟩⟩
    have := hF_fin n
    exact Module.finrank_pos
  have hTF_le : ∀ n : ℕ, (F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) ≤ iterPreimage T E n := by
    intro n y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_iterPreimage_iff]
    intro j hj
    have h1 := mem_iterPreimage_iff.mp (hF_le (n + 1) hx) (j + 1) (Nat.succ_lt_succ hj)
    have hpow : (T ^ (j + 1)) x = (T ^ j) (T x) := by rw [pow_succ]; rfl
    change (T ^ j) (T x) ∈ E
    rwa [← hpow]
  have hTF_disj : ∀ n : ℕ,
      Disjoint ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) (iterPreimage T E (n + 1)) := by
    intro n
    rw [Submodule.disjoint_def]
    intro y hy_map hy
    obtain ⟨x, hx, rfl⟩ := hy_map
    have hx_mem : x ∈ iterPreimage T E (n + 2) := by
      rw [mem_iterPreimage_iff]
      intro j hj
      cases j with
      | zero => exact mem_iterPreimage_iff.mp (hF_le (n + 1) hx) 0 (Nat.zero_lt_succ _)
      | succ k =>
        have hk := mem_iterPreimage_iff.mp hy k (Nat.lt_of_succ_lt_succ hj)
        have hpow : (T ^ (k + 1)) x = (T ^ k) (T x) := by rw [pow_succ]; rfl
        rw [hpow]
        exact hk
    have hx0 : x = 0 := Submodule.disjoint_def.mp (hF_disj (n + 1)) x hx hx_mem
    simp [hx0]
  have hTF_finrank : ∀ n : ℕ,
      Module.finrank 𝕜 ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) =
        Module.finrank 𝕜 (F (n + 1)) := by
    intro n
    have := hF_fin (n + 1)
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) hT_inj (F (n + 1))).symm
  have hdim_anti : ∀ n : ℕ, Module.finrank 𝕜 (F (n + 1)) ≤ Module.finrank 𝕜 (F n) := by
    intro n
    let q := (iterPreimage T E (n + 1)).mkQ
    have := hF_fin n
    have := hF_fin (n + 1)
    have ⟨_, hfr⟩ := finrank_map_mkQ_eq (hF_le n) (hF_sup n) (hF_disj n)
    have hsub_map : ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q ≤
        (iterPreimage T E n).map q := Submodule.map_mono (hTF_le n)
    have hinj_q : Function.Injective
        (q.comp ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨y, hy⟩ hy0
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy0
      exact Subtype.ext (Submodule.disjoint_def.mp (hTF_disj n) y hy hy0)
    have hrange_eq : (q.comp ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).subtype).range =
        ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q := by
      ext z; simp [LinearMap.mem_range, Submodule.mem_map]
    have : FiniteDimensional 𝕜 ((iterPreimage T E n).map q) :=
      .of_finrank_pos (by rw [hfr]; exact hF_pos n)
    have hfr_lhs : Module.finrank 𝕜 (((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q) =
        Module.finrank 𝕜 (F (n + 1)) := by
      rw [← hrange_eq, LinearMap.finrank_range_of_inj hinj_q, hTF_finrank n]
    rw [← hfr_lhs, ← hfr]
    exact Submodule.finrank_mono hsub_map
  have hex_min : ∃ d : ℕ, d ∈ Set.range (fun n : ℕ ↦ Module.finrank 𝕜 (F n)) :=
    ⟨_, 0, rfl⟩
  let d : ℕ := Nat.find hex_min
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, Module.finrank 𝕜 (F N) = d := Nat.find_spec hex_min
  have hdim_stab : ∀ n ≥ N, Module.finrank 𝕜 (F n) = Module.finrank 𝕜 (F N) := by
    intro n hn
    have hanti_fn : Antitone (fun m : ℕ ↦ Module.finrank 𝕜 (F m)) :=
      antitone_nat_of_succ_le hdim_anti
    have hle : Module.finrank 𝕜 (F n) ≤ Module.finrank 𝕜 (F N) := hanti_fn hn
    have hge : d ≤ Module.finrank 𝕜 (F n) := Nat.find_min' hex_min ⟨n, rfl⟩
    omega
  have hstep_lift : ∀ n ≥ N, ∀ x ∈ iterPreimage T E n,
      ∃ f ∈ F (n + 1), x - T f ∈ iterPreimage T E (n + 1) := by
    intro n hn x hx
    let q := (iterPreimage T E (n + 1)).mkQ
    have := hF_fin n
    have := hF_fin (n + 1)
    have ⟨_, hfr⟩ := finrank_map_mkQ_eq (hF_le n) (hF_sup n) (hF_disj n)
    have hsub_map : ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q ≤
        (iterPreimage T E n).map q := Submodule.map_mono (hTF_le n)
    have hinj_q : Function.Injective
        (q.comp ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨y, hy⟩ hy0
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy0
      exact Subtype.ext (Submodule.disjoint_def.mp (hTF_disj n) y hy hy0)
    have hrange_eq : (q.comp ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).subtype).range =
        ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q := by
      ext z; simp [LinearMap.mem_range, Submodule.mem_map]
    have : FiniteDimensional 𝕜 ((iterPreimage T E n).map q) :=
      .of_finrank_pos (by rw [hfr]; exact hF_pos n)
    have hfr_eq : Module.finrank 𝕜 (((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q) =
        Module.finrank 𝕜 ((iterPreimage T E n).map q) := by
      rw [← hrange_eq, LinearMap.finrank_range_of_inj hinj_q, hTF_finrank n, hfr,
        hdim_stab n hn, hdim_stab (n + 1) (by omega)]
    have heq_map : ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q =
        (iterPreimage T E n).map q :=
      Submodule.eq_of_le_of_finrank_eq hsub_map hfr_eq
    have hqx : q x ∈ ((F (n + 1)).map (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).map q :=
      heq_map.symm ▸ Submodule.mem_map_of_mem hx
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := hqx
    refine ⟨f, hf, ?_⟩
    have hsub0 : q (x - T f) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hy.symm
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub0
  refine ⟨F, N, hF_fin, hF_le, hF_sup, hF_disj, hF_pos, fun n hn x hx ↦ ?_⟩
  have hstep_choice : ∀ (k : ℕ) (y : iterPreimage T E (n + k)),
      ∃ p : F (n + k + 1) × iterPreimage T E (n + k + 1),
        (y : ℕ → 𝕜) = T (p.1 : ℕ → 𝕜) + (p.2 : ℕ → 𝕜) := by
    intro k y
    obtain ⟨f, hf, hsub⟩ := hstep_lift (n + k) (by omega) y.1 y.2
    exact ⟨⟨⟨f, hf⟩, ⟨y.1 - T f, hsub⟩⟩, by dsimp only; abel⟩
  let recPair : ∀ k : ℕ, F (n + k + 1) × iterPreimage T E (n + k + 1) :=
    Nat.rec (hstep_choice 0 ⟨x, hx⟩).choose fun k prev ↦
      (hstep_choice (k + 1) prev.2).choose
  let fSeq : ∀ k : ℕ, F (n + k + 1) := fun k ↦ (recPair k).1
  let eSeq : ∀ k : ℕ, iterPreimage T E (n + k + 1) := fun k ↦ (recPair k).2
  have heSeq0 : x = T (fSeq 0 : ℕ → 𝕜) + (eSeq 0 : ℕ → 𝕜) :=
    (hstep_choice 0 ⟨x, hx⟩).choose_spec
  have heSeq_succ : ∀ k : ℕ,
      (eSeq k : ℕ → 𝕜) = T (fSeq (k + 1) : ℕ → 𝕜) + (eSeq (k + 1) : ℕ → 𝕜) :=
    fun k ↦ (hstep_choice (k + 1) (eSeq k)).choose_spec
  have hpart : ∀ K : ℕ,
      x = T (∑ k ∈ Finset.range (K + 1), (fSeq k : ℕ → 𝕜)) + (eSeq K : ℕ → 𝕜) := by
    intro K
    induction K with
    | zero => simpa using heSeq0
    | succ K ih =>
      rw [Finset.sum_range_succ, map_add, add_assoc, ← heSeq_succ K, ← ih]
  have hfSeq_summable : Summable (fun k : ℕ ↦ (fSeq k : ℕ → 𝕜)) := by
    refine summable_of_tendsto_valVec_top ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt] at hF_tend ⊢
    intro m
    filter_upwards [(tendsto_add_atTop_nat (n + 1)).eventually (hF_tend m)] with k hk
    have hk' : valSubmodule (F (n + k + 1)) = valSubmodule (F (k + (n + 1))) := by
      congr 2; omega
    exact lt_of_lt_of_le hk (hk' ▸ valSubmodule_le_valVec (fSeq k).2)
  let s : ℕ → 𝕜 := ∑' k : ℕ, (fSeq k : ℕ → 𝕜)
  have hs_mem : s ∈ iterPreimage T E (n + 1) := by
    refine tsum_mem_of_isClosed (isClosed_iterPreimage hE_closed (n + 1)) hfSeq_summable fun k ↦ ?_
    exact antitone_iterPreimage T E (by omega) (hF_le (n + k + 1) (fSeq k).2)
  let m : ℕ → 𝕜 := x - T s
  have hT_tend : Tendsto (fun K : ℕ ↦ T (∑ k ∈ Finset.range (K + 1), (fSeq k : ℕ → 𝕜)))
      atTop (𝓝 (T s)) :=
    T.continuous.continuousAt.tendsto.comp
      (hfSeq_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hm_tend : Tendsto (fun K : ℕ ↦ (eSeq K : ℕ → 𝕜)) atTop (𝓝 m) := by
    have heq : (fun K : ℕ ↦ (eSeq K : ℕ → 𝕜)) =
        fun K : ℕ ↦ x - T (∑ k ∈ Finset.range (K + 1), (fSeq k : ℕ → 𝕜)) := by
      funext K
      exact eq_sub_of_add_eq' (hpart K).symm
    rw [heq]
    exact tendsto_const_nhds.sub hT_tend
  have hm_mem : m ∈ ⨅ k : ℕ,
      E.comap ((T ^ k : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
    rw [← iInf_iterPreimage_eq', Submodule.mem_iInf]
    intro k
    refine (isClosed_iterPreimage hE_closed k).mem_of_tendsto hm_tend ?_
    rw [Filter.eventually_atTop]
    refine ⟨k, fun K hK ↦ antitone_iterPreimage T E (by omega) (eSeq K).2⟩
  refine ⟨s, hs_mem, m, hm_mem, ?_⟩
  dsimp only [m]
  abel

end IteratedPreimage

section Section2Part1

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Remark 2.3 (`\label{Rem:injectivity}`, identity)**:
`⋂_{n ≥ 1} T^{-n}(E) = T^{-1}(⋂_{n ≥ 0} T^{-n}(E))`. -/
theorem iInf_succ_comap_pow_eq_comap_iInf (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
    (E : Submodule 𝕜 (ℕ → 𝕜)) :
    (⨅ n : ℕ, E.comap ((T ^ (n + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) =
      (⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).comap
        (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  refine forall_congr' fun n ↦ ?_
  rw [pow_succ]
  rfl

/-- **Remark 2.3 (`\label{Rem:injectivity}`, equivalence)**:
`⋂_{n ≥ 1} T^{-n}(E) ≠ {0}` if and only if either `T` is not injective or
`⋂_{n ≥ 0} T^{-n}(E) ≠ {0}`. -/
theorem iInf_succ_comap_pow_ne_bot_iff (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
    (E : Submodule 𝕜 (ℕ → 𝕜)) :
    (⨅ n : ℕ, E.comap ((T ^ (n + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≠ ⊥ ↔
      ¬ Function.Injective T ∨
        (⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≠ ⊥ := by
  constructor
  · intro hne
    by_cases hinj : Function.Injective T
    · right
      rw [iInf_succ_comap_pow_eq_comap_iInf] at hne
      intro hbot
      apply hne
      rw [hbot, Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_comap, Submodule.mem_bot, ContinuousLinearMap.coe_coe] at hx
      exact hinj (hx.trans (map_zero T).symm)
    · exact Or.inl hinj
  · rintro (hninj | hne)
    · rw [iInf_succ_comap_pow_eq_comap_iInf]
      intro hbot
      apply hninj
      have hker_ne : LinearMap.ker (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) ≠ ⊥ := by
        rwa [ne_eq, LinearMap.ker_eq_bot]
      intro x y hxy
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hTz : T z = 0 := LinearMap.mem_ker.mp hz
      have hz_mem : z ∈ (⨅ n : ℕ,
          E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))).comap
            (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hTz]
        exact Submodule.zero_mem _
      rw [hbot, Submodule.mem_bot] at hz_mem
      exact absurd hz_mem hz0
    · refine fun hbot ↦ hne ?_
      have hle : (⨅ n : ℕ,
            E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≤
          ⨅ n : ℕ,
            E.comap ((T ^ (n + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) :=
        le_iInf fun n ↦ iInf_le _ (n + 1)
      exact le_bot_iff.mp (hle.trans hbot.le)

/-- Finite supremum `F 0 ⊔ F 1 ⊔ ... ⊔ F (k - 1)` of a sequence of submodules. -/
def prefixSup {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (F : ℕ → Submodule 𝕜 E) : ℕ → Submodule 𝕜 E
  | 0 => ⊥
  | k + 1 => prefixSup F k ⊔ F k

/-- Each finite supremum `prefixSup F k` of finite-dimensional submodules is finite-dimensional. -/
lemma finiteDimensional_prefixSup {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (F : ℕ → Submodule 𝕜 E) (hF : ∀ n : ℕ, FiniteDimensional 𝕜 (F n)) (k : ℕ) :
    FiniteDimensional 𝕜 (prefixSup F k) := by
  induction k with
  | zero => exact inferInstanceAs (FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 E))
  | succ k ih =>
    have := hF k
    exact Submodule.finiteDimensional_sup (prefixSup F k) (F k)

/-- **Theorem 2.2 (injective case)**: for every injective continuous linear operator
`T : ω →L[𝕜] ω` and every closed finite-codimensional subspace `E ≤ ω`,
`⋂_{n ≥ 0} T^{-n}(E) ≠ {0}`. -/
theorem iInf_comap_pow_ne_bot_of_injective (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
    (hT_inj : Function.Injective T) {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE_closed : IsClosed (E : Set (ℕ → 𝕜)))
    (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) :
    (⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≠ ⊥ := by
  by_cases hstab : ∃ n : ℕ, iterPreimage T E n = iterPreimage T E (n + 1)
  · obtain ⟨n, hn⟩ := hstab
    rw [iterPreimage_stabilize_of_eq hn]
    exact ne_bot_of_finiteDimensional_quotient (finiteDimensional_quotient_iterPreimage hE_cofin n)
  · push Not at hstab
    obtain ⟨F, N, hF_fin, hF_le, hF_sup, hF_disj, hF_pos, hdecomp⟩ :=
      stabilize_iterPreimage_decomp hT_inj hE_closed hE_cofin hstab
    intro hM_bot
    have hE_surj : ∀ x ∈ iterPreimage T E N, ∃ s ∈ iterPreimage T E (N + 1), T s = x := by
      intro x hx
      obtain ⟨s, hs, m, hm, hxeq⟩ := hdecomp N le_rfl x hx
      rw [hM_bot, Submodule.mem_bot] at hm
      exact ⟨s, hs, by rw [hxeq, hm, add_zero]⟩
    have hS_compl : ∀ k : ℕ, IsCompl (prefixSup F k) (iterPreimage T E k) := by
      intro k
      induction k with
      | zero => simpa [prefixSup, iterPreimage_zero] using isCompl_bot_top
      | succ k ih =>
        change IsCompl (prefixSup F k ⊔ F k) (iterPreimage T E (k + 1))
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          intro z ⟨hz_sup, hz_ek1⟩
          rw [SetLike.mem_coe] at hz_sup hz_ek1
          rw [Submodule.mem_sup] at hz_sup
          obtain ⟨a, ha, b, hb, rfl⟩ := hz_sup
          have ha_ek : a ∈ iterPreimage T E k := by
            have hsum_ek : a + b ∈ iterPreimage T E k :=
              antitone_iterPreimage T E (Nat.le_succ k) hz_ek1
            have hb_ek : b ∈ iterPreimage T E k := hF_le k hb
            simpa only [add_sub_cancel_right] using (iterPreimage T E k).sub_mem hsum_ek hb_ek
          have ha0 : a = 0 := Submodule.disjoint_def.mp ih.disjoint a ha ha_ek
          rw [ha0, zero_add] at hz_ek1 ⊢
          exact Submodule.disjoint_def.mp (hF_disj k) b hb hz_ek1
        · rw [codisjoint_iff, sup_assoc, hF_sup k]
          exact ih.sup_eq_top
    let S_N : Submodule 𝕜 (ℕ → 𝕜) := prefixSup F N
    have : FiniteDimensional 𝕜 S_N := finiteDimensional_prefixSup F hF_fin N
    have hcomplN : IsCompl S_N (iterPreimage T E N) := hS_compl N
    let PN : (ℕ → 𝕜) →ₗ[𝕜] S_N := S_N.projectionOnto (iterPreimage T E N) hcomplN
    have hPN_ker : ∀ y : ℕ → 𝕜, PN y = 0 ↔ y ∈ iterPreimage T E N := fun y ↦
      S_N.projectionOnto_apply_eq_zero_iff hcomplN
    let TN : S_N →ₗ[𝕜] S_N := PN.comp ((T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)).comp S_N.subtype)
    by_cases hTN_inj : Function.Injective TN
    · have hTN_surj : Function.Surjective TN :=
        LinearMap.injective_iff_surjective.mp hTN_inj
      have hFN_ne : F N ≠ ⊥ := by
        intro hbot
        have hfr := hF_pos N
        rw [hbot, finrank_bot] at hfr
        omega
      obtain ⟨x, hxFN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFN_ne
      obtain ⟨a, ha⟩ := hTN_surj (PN (T x))
      have hdiff_ker : PN (T x - T (a : ℕ → 𝕜)) = 0 := by
        rw [map_sub]
        have ha' : PN (T (a : ℕ → 𝕜)) = PN (T x) := ha
        rw [ha', sub_self]
      have hdiff_mem : T x - T (a : ℕ → 𝕜) ∈ iterPreimage T E N := (hPN_ker _).mp hdiff_ker
      obtain ⟨e', he', heq⟩ := hE_surj _ hdiff_mem
      have hTeq : T x = T ((a : ℕ → 𝕜) + e') := by
        rw [map_add]
        linear_combination heq.symm
      have hx_eq : x = (a : ℕ → 𝕜) + e' := hT_inj hTeq
      have ha_eq : (a : ℕ → 𝕜) = x - e' := eq_sub_of_add_eq hx_eq.symm
      have ha_EN : (a : ℕ → 𝕜) ∈ iterPreimage T E N := by
        rw [ha_eq]
        exact (iterPreimage T E N).sub_mem (hF_le N hxFN)
          (antitone_iterPreimage T E (Nat.le_succ N) he')
      have ha0 : (a : ℕ → 𝕜) = 0 := Submodule.disjoint_def.mp hcomplN.disjoint a a.2 ha_EN
      have hx_e : x = e' := by rw [hx_eq, ha0, zero_add]
      have hx_bot : x = 0 :=
        Submodule.disjoint_def.mp (hF_disj N) x hxFN (hx_e ▸ he')
      exact hx0 hx_bot
    · have hnot_ker : LinearMap.ker TN ≠ ⊥ := by
        rwa [ne_eq, LinearMap.ker_eq_bot]
      obtain ⟨a, ha_ker, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_ker
      have ha_EN : T (a : ℕ → 𝕜) ∈ iterPreimage T E N := (hPN_ker _).mp ha_ker
      obtain ⟨e', he', heq⟩ := hE_surj _ ha_EN
      have ha_eq : (a : ℕ → 𝕜) = e' := hT_inj heq.symm
      have ha_in_EN : (a : ℕ → 𝕜) ∈ iterPreimage T E N :=
        ha_eq ▸ antitone_iterPreimage T E (Nat.le_succ N) he'
      have ha_zero : (a : ℕ → 𝕜) = 0 :=
        Submodule.disjoint_def.mp hcomplN.disjoint a a.2 ha_in_EN
      exact ha0 (Subtype.ext ha_zero)

/-- **Theorem 2.2 (`\label{The:intersect-n>=1}`)**: for every continuous linear operator
`T : ω →L[𝕜] ω` and every closed finite-codimensional subspace `E ≤ ω`,
`⋂_{n ≥ 1} T^{-n}(E) ≠ {0}`. -/
theorem iInf_succ_comap_pow_ne_bot (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) {E : Submodule 𝕜 (ℕ → 𝕜)}
    (hE_closed : IsClosed (E : Set (ℕ → 𝕜)))
    (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) :
    (⨅ n : ℕ, E.comap ((T ^ (n + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≠ ⊥ := by
  rw [iInf_succ_comap_pow_ne_bot_iff]
  by_cases hT_inj : Function.Injective T
  · exact Or.inr (iInf_comap_pow_ne_bot_of_injective T hT_inj hE_closed hE_cofin)
  · exact Or.inl hT_inj

/-- **Corollary 2.4**: every injective continuous linear operator `T : ω →L[𝕜] ω` admits a
nontrivial closed `T`-invariant subspace contained in any closed finite-codimensional subspace
`E ≤ ω`. -/
theorem exists_nontrivial_closed_invariant_submodule_le_of_injective
    (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (hT_inj : Function.Injective T)
    {E : Submodule 𝕜 (ℕ → 𝕜)} (hE_closed : IsClosed (E : Set (ℕ → 𝕜)))
    (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) :
    ∃ M : Submodule 𝕜 (ℕ → 𝕜),
      IsClosed (M : Set (ℕ → 𝕜)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ M ≤ E ∧
        (∀ x ∈ M, T x ∈ M) := by
  by_cases hE_top : E = ⊤
  · let E' : Submodule 𝕜 (ℕ → 𝕜) := omegaKer 𝕜 0
    let M : Submodule 𝕜 (ℕ → 𝕜) :=
      ⨅ n : ℕ, E'.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))
    refine ⟨M, ?_, iInf_comap_pow_ne_bot_of_injective T hT_inj
      (isClosed_omegaKer 0) (finiteDimensional_quotient_omegaKer 0),
      ?_, hE_top ▸ le_top, fun x hx ↦ ?_⟩
    · rw [Submodule.coe_iInf]
      exact isClosed_iInter fun n ↦ (isClosed_omegaKer 0).preimage (T ^ n).continuous
    · intro hM_top
      have hle : M ≤ E' := iInf_le (fun n ↦
        E'.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) 0
      rw [hM_top, top_le_iff] at hle
      exact omegaKer_ne_top 0 hle
    · rw [Submodule.mem_iInf] at hx ⊢
      intro n
      have h1 := hx (n + 1)
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at h1 ⊢
      rw [pow_succ] at h1
      exact h1
  · let M : Submodule 𝕜 (ℕ → 𝕜) :=
      ⨅ n : ℕ, E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))
    refine ⟨M, ?_, iInf_comap_pow_ne_bot_of_injective T hT_inj hE_closed hE_cofin,
      ?_, ?_, fun x hx ↦ ?_⟩
    · rw [Submodule.coe_iInf]
      exact isClosed_iInter fun n ↦ hE_closed.preimage (T ^ n).continuous
    · intro hM_top
      have hle : M ≤ E := iInf_le (fun n ↦
        E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) 0
      rw [hM_top, top_le_iff] at hle
      exact hE_top hle
    · exact iInf_le (fun n ↦
        E.comap ((T ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) 0
    · rw [Submodule.mem_iInf] at hx ⊢
      intro n
      have h1 := hx (n + 1)
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at h1 ⊢
      rw [pow_succ] at h1
      exact h1

/-- Every continuous linear operator `T : ω →L[𝕜] ω` admits a nontrivial closed `T`-invariant
subspace (Section 2 remark following Corollary 2.4). -/
theorem exists_nontrivial_closed_invariant_submodule (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) :
    ∃ M : Submodule 𝕜 (ℕ → 𝕜),
      IsClosed (M : Set (ℕ → 𝕜)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ x ∈ M, T x ∈ M) := by
  by_cases hT_inj : Function.Injective T
  · obtain ⟨M, hclosed, hbot, htop, _, hinv⟩ :=
      exists_nontrivial_closed_invariant_submodule_le_of_injective T hT_inj
        (isClosed_omegaKer 0) (finiteDimensional_quotient_omegaKer 0)
    exact ⟨M, hclosed, hbot, htop, hinv⟩
  · by_cases hT0 : T = 0
    · refine ⟨omegaKer 𝕜 0, isClosed_omegaKer 0,
        ne_bot_of_finiteDimensional_quotient (finiteDimensional_quotient_omegaKer 0),
        omegaKer_ne_top 0, fun x _ ↦ ?_⟩
      simp [hT0]
    · refine ⟨LinearMap.ker (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)),
        (isClosed_singleton.preimage T.continuous), ?_, ?_, fun x hx ↦ ?_⟩
      · rwa [ne_eq, LinearMap.ker_eq_bot]
      · intro hker
        apply hT0
        ext x
        have hx_mem : x ∈ LinearMap.ker (T : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := hker ▸ Submodule.mem_top
        exact congrFun (LinearMap.mem_ker.mp hx_mem) _
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hx, map_zero]

/-- **Theorem 2.5 (`\label{The:no.pos-exp.omega}`)**: there is no metrically positively expansive
continuous linear operator `T : ω →L[𝕜] ω` with respect to **any** pseudometric on `ω` inducing
the canonical product topology `Pi.topologicalSpace`. -/
theorem not_isPositivelyExpansive_pi_nat (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
    (pm : PseudoMetricSpace (ℕ → 𝕜))
    (htop : pm.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    ¬ @Dynamics.IsPositivelyExpansive (ℕ → 𝕜) pm ⇑T := by
  let _ : PseudoMetricSpace (ℕ → 𝕜) := pm
  intro ⟨c, hexp⟩
  obtain ⟨hc, hsep⟩ := Dynamics.isPositivelyExpansiveWith_iff_exists_gt.mp hexp
  have hball_nhds : Metric.ball (0 : ℕ → 𝕜) c ∈ @nhds (ℕ → 𝕜) Pi.topologicalSpace 0 := by
    rw [← htop]
    exact Metric.ball_mem_nhds 0 hc
  let ms : MetricSpace (ℕ → 𝕜) := frechetMetricSpace (withSeminorms_omegaSeminorm 𝕜)
  have hms_top : ms.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
    frechetMetricSpace_toTopologicalSpace (withSeminorms_omegaSeminorm 𝕜)
  rw [← hms_top, @Metric.mem_nhds_iff (ℕ → 𝕜) ms.toPseudoMetricSpace] at hball_nhds
  obtain ⟨ε, hε, hsub⟩ := hball_nhds
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hne := iInf_succ_comap_pow_ne_bot T (isClosed_omegaKer k)
    (finiteDimensional_quotient_omegaKer k)
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx₀_pow : ∀ m : ℕ, ((T ^ (m + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) x₀) ∈ omegaKer 𝕜 k := by
    intro m
    rw [Submodule.mem_iInf] at hx₀_mem
    exact hx₀_mem m
  let B : ℝ := omegaSeminorm 𝕜 k x₀
  have hB : 0 ≤ B := apply_nonneg _ _
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨lam, hlam_pos, hlam_lt⟩ :=
    NormedField.exists_norm_lt 𝕜 (div_pos hhalf_pos (by positivity : 0 < B + 1))
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  let x : ℕ → 𝕜 := lam • x₀
  have hx_ne : x ≠ 0 := smul_ne_zero hlam_ne hx₀_ne
  obtain ⟨n, hn⟩ := hsep (y := 0) hx_ne
  have hdist_frechet : ∀ m : ℕ,
      frechetDist (omegaSeminorm 𝕜) ((⇑T)^[m] x) 0 < ε := by
    intro m
    have hm_dist : frechetDist (omegaSeminorm 𝕜) ((⇑T)^[m] x) 0 ≤
        omegaSeminorm 𝕜 k ((⇑T)^[m] x) + (1 / 2 : ℝ) ^ (k + 1) := by
      refine frechetDist_le_of_forall_lt_le (omegaSeminorm 𝕜) ((⇑T)^[m] x) (k + 1)
        (apply_nonneg _ _) fun j hj ↦ ?_
      exact monotone_omegaSeminorm 𝕜 (Nat.lt_succ_iff.mp hj) _
    cases m with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hm_dist ⊢
      have h0 : omegaSeminorm 𝕜 k x < (1 / 2 : ℝ) ^ (k + 1) := by
        calc omegaSeminorm 𝕜 k (lam • x₀) = ‖lam‖ * B := map_smul_eq_mul _ _ _
          _ ≤ ‖lam‖ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
          _ < ((1 / 2 : ℝ) ^ (k + 1) / (B + 1)) * (B + 1) :=
              mul_lt_mul_of_pos_right hlam_lt (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) := div_mul_cancel₀ _ (by positivity)
      have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; ring
      linarith [hm_dist]
    | succ m =>
      have hm_ker : (⇑T)^[m + 1] x ∈ omegaKer 𝕜 k := by
        rw [← Dynamics.clm_pow_apply_eq_iterate, map_smul]
        exact (omegaKer 𝕜 k).smul_mem lam (hx₀_pow m)
      have hm0 : omegaSeminorm 𝕜 k ((⇑T)^[m + 1] x) = 0 :=
        mem_omegaKer_iff_omegaSeminorm_eq_zero.mp hm_ker
      have hm_le : frechetDist (omegaSeminorm 𝕜) ((⇑T)^[m + 1] x) 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        linarith [hm_dist]
      have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hpow_lt : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; linarith
      linarith
  have hmem : (⇑T)^[n] x ∈ Metric.ball (0 : ℕ → 𝕜) c := by
    refine hsub ?_
    change frechetDist (omegaSeminorm 𝕜) ((⇑T)^[n] x) 0 < ε
    exact hdist_frechet n
  rw [Metric.mem_ball] at hmem
  have hiter0 : (⇑T)^[n] (0 : ℕ → 𝕜) = 0 := by
    rw [← Dynamics.clm_pow_apply_eq_iterate, map_zero]
  rw [hiter0] at hn
  linarith

end Section2Part1

end Papers.arxiv_2610_19954
