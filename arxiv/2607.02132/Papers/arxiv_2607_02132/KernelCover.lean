module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.WeightedDefs
public import Mathlib.Algebra.DirectSum.Basic

import Mathlib.GroupTheory.CosetCover
import Mathlib.Tactic.TFAE

/-!
# Kernel Coverings, Weighted Davenport Constant, and Theorem B

Formalizes induced universal homomorphisms, the canonical kernel cover family
$\mathcal{K}_n(\Psi)$, Theorem 4.1, Proposition 4.2, Lemma 4.7, and Theorem B of Guoqing Wang,
*The universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
(`arXiv:2607.02132v1`), under standard Lean axioms. All declarations live strictly inside
`Papers.arxiv_2607_02132`.

## Main declarations

* **Induced universal homomorphisms**: `indDirectSum`, `indDirectSum_def`, `indDirectSum_of`,
  `indDirectSum_comp_of`, `indDirectSum_unique`, `indHom`, `indHom_def`, `indHom_apply`,
  `indHom_zero`, `indHom_injective`, `indHom_ne_zero_of_ne_zero`, `indHom_eq_zero_iff`.
* **Canonical kernel cover family $\mathcal{K}_n(\Psi)$ and Theorem 4.1**: `kernelCoverSet`,
  `kernelCoverSet_def`, `mem_kernelCoverSet`, `kernelCoverSet_zero`, `kernelCoverSet_empty`,
  `kernelCoverSet_mono`, `iUnion_kernelCoverSet_eq_univ_iff`,
  `weightedDavenportConstant_le_iff_kernelCover`, `weightedDavenportConstant_eq_sInf_kernelCover`,
  `weightedDavenportConstant_eq_sInf_kernelCover'`.
* **Proposition 4.2, Lemma 4.7, and Theorem B**:
  `exists_finite_leftCoset_cover_ker_of_kernelCover`,
  `weightedDavenportConstant_le_davenportConstant_quotient_ker`,
  `weightedDavenportConstant_le_card_quotient_ker`,
  `weightedDavenportConstant_lt_top_of_finite_quotient_ker`,
  `weightedDavenportConstant_lt_top_tfae_of_finite`.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`):
* Section 1, Theorem B — `weightedDavenportConstant_lt_top_tfae_of_finite`.
* Section 4, `\eqref{equation universal map}` and `\eqref{eq:induced-explicit}` —
  `indDirectSum`, `indDirectSum_comp_of`, `indDirectSum_unique`, `indHom`, `indHom_apply`,
  `indHom_ne_zero_of_ne_zero`.
* Section 4, Theorem 4.1 —
  `weightedDavenportConstant_le_iff_kernelCover`, `weightedDavenportConstant_eq_sInf_kernelCover`,
  `weightedDavenportConstant_eq_sInf_kernelCover'`.
* Section 4, Proposition 4.2 —
  `exists_finite_leftCoset_cover_ker_of_kernelCover`.
* Section 4, Definition 4.5 (kernel cover family $\mathcal{K}_n(\Psi)$) — `kernelCoverSet`.
* Section 4, Lemma 4.7 —
  `weightedDavenportConstant_le_davenportConstant_quotient_ker`,
  `weightedDavenportConstant_le_card_quotient_ker`,
  `weightedDavenportConstant_lt_top_of_finite_quotient_ker`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup
open scoped DirectSum Pointwise

/-! ### 1. Induced universal homomorphisms -/

section InducedHom

/-- The universal homomorphism $\bigoplus_{i \in \iota} F_i \to+ G$ induced by a family of
additive group homomorphisms $\psi_i : F_i \to+ G$. -/
def indDirectSum {ι : Type*} (F : ι → Type*) {G : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (F i)] [AddCommGroup G] (ψ : ∀ i, F i →+ G) :
    (⨁ i, F i) →+ G :=
  DirectSum.toAddMonoid ψ

theorem indDirectSum_def {ι : Type*} (F : ι → Type*) {G : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (F i)] [AddCommGroup G] (ψ : ∀ i, F i →+ G) :
    indDirectSum F ψ = DirectSum.toAddMonoid ψ := by rfl

@[simp]
theorem indDirectSum_of {ι : Type*} (F : ι → Type*) {G : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (F i)] [AddCommGroup G] (ψ : ∀ i, F i →+ G) (i : ι) (x : F i) :
    indDirectSum F ψ (DirectSum.of F i x) = ψ i x :=
  DirectSum.toAddMonoid_of ψ i x

/-- Compatibility with canonical direct-sum injections:
$\mathrm{ind}[\{\psi_i\}] \circ \iota_i = \psi_i$. -/
theorem indDirectSum_comp_of {ι : Type*} (F : ι → Type*) {G : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (F i)] [AddCommGroup G] (ψ : ∀ i, F i →+ G) (i : ι) :
    (indDirectSum F ψ).comp (DirectSum.of F i) = ψ i :=
  AddMonoidHom.ext fun x ↦ indDirectSum_of F ψ i x

/-- Uniqueness in the universal property of `indDirectSum`: any homomorphism satisfying
$f \circ \iota_i = \psi_i$ for every $i$ equals `indDirectSum F ψ`. -/
theorem indDirectSum_unique {ι : Type*} (F : ι → Type*) {G : Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (F i)] [AddCommGroup G] (ψ : ∀ i, F i →+ G)
    {f : (⨁ i, F i) →+ G} (hf : ∀ i, f.comp (DirectSum.of F i) = ψ i) :
    f = indDirectSum F ψ :=
  DirectSum.addHom_ext' fun i ↦ (hf i).trans (indDirectSum_comp_of F ψ i).symm

/-- The universal homomorphism $\mathrm{ind}[\boldsymbol{\eta}] : F^n \to+ G$ induced by a
tuple $\boldsymbol{\eta} : \mathrm{Fin}\,n \to (F \to+ G)$ via the identification
$\bigoplus_{i=1}^n F \simeq_+ F^n$. -/
def indHom {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ}
    (η : Fin n → F →+ G) : (Fin n → F) →+ G :=
  (DirectSum.toAddMonoid η).comp
    (DirectSum.addEquivProd (fun _ : Fin n ↦ F)).symm.toAddMonoidHom

theorem indHom_def {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ}
    (η : Fin n → F →+ G) :
    indHom η =
      (DirectSum.toAddMonoid η).comp
        (DirectSum.addEquivProd (fun _ : Fin n ↦ F)).symm.toAddMonoidHom := by rfl

/-- Explicit evaluation formula $\mathrm{ind}[\boldsymbol{\eta}](x) = \sum_i \eta_i(x_i)$. -/
@[simp, grind =]
theorem indHom_apply {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ}
    (η : Fin n → F →+ G) (x : Fin n → F) :
    indHom η x = ∑ i : Fin n, η i (x i) := by
  let e : (⨁ _ : Fin n, F) ≃+ (Fin n → F) := DirectSum.addEquivProd (fun _ : Fin n ↦ F)
  have he_coord : ∀ i : Fin n, (e.symm x) i = x i := fun i ↦
    congrFun (e.apply_symm_apply x) i
  have hdecomp : e.symm x = ∑ i : Fin n, DirectSum.of (fun _ : Fin n ↦ F) i (x i) := by
    conv_lhs => rw [← DirectSum.sum_univ_of (e.symm x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_coord i]
  rw [indHom_def, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change DirectSum.toAddMonoid η (e.symm x) = _
  rw [hdecomp, map_sum]
  simp

@[simp]
theorem indHom_zero {F G : Type*} [AddCommGroup F] [AddCommGroup G] (n : ℕ) :
    indHom (0 : Fin n → F →+ G) = 0 := by
  ext x; simp

/-- Injectivity of $\boldsymbol{\eta} \mapsto \mathrm{ind}[\boldsymbol{\eta}]$. -/
theorem indHom_injective {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ} :
    Function.Injective (indHom (F := F) (G := G) (n := n)) := by
  classical
  intro η₁ η₂ h
  ext i x
  let x₀ : Fin n → F := fun j ↦ if j = i then x else 0
  have hx := DFunLike.congr_fun h x₀
  simpa [x₀, apply_ite] using hx

/-- If $\boldsymbol{\eta} \neq \mathbf{0}$, then $\mathrm{ind}[\boldsymbol{\eta}] \neq \mathbf{0}$.
-/
theorem indHom_ne_zero_of_ne_zero {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ}
    {η : Fin n → F →+ G} (hη : η ≠ 0) : indHom η ≠ 0 := by
  intro h0
  exact hη (indHom_injective (h0.trans (indHom_zero n).symm))

@[simp]
theorem indHom_eq_zero_iff {F G : Type*} [AddCommGroup F] [AddCommGroup G] {n : ℕ}
    {η : Fin n → F →+ G} : indHom η = 0 ↔ η = 0 :=
  ⟨fun h ↦ indHom_injective (h.trans (indHom_zero n).symm), fun h ↦ h ▸ indHom_zero n⟩

end InducedHom

/-! ### 2. Canonical kernel cover family $\mathcal{K}_n(\Psi)$ and Theorem 4.1 -/

section KernelCoverThm

/-- The canonical kernel cover family $\mathcal{K}_n(\Psi)$ of subsets of $F^n$, consisting of
the kernels $\ker(\mathrm{ind}[\boldsymbol{\eta}])$ for nonzero tuples
$\boldsymbol{\eta} \in (\Psi \cup \{0\})^n \setminus \{0\}$. -/
def kernelCoverSet {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) : Set (Set (Fin n → F)) :=
  {S | ∃ η : Fin n → F →+ G, (∀ i, η i ∈ insert 0 Ψ) ∧ η ≠ 0 ∧
    S = ((indHom η).ker : Set (Fin n → F))}

theorem kernelCoverSet_def {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) :
    kernelCoverSet Ψ n =
      {S | ∃ η : Fin n → F →+ G, (∀ i, η i ∈ insert 0 Ψ) ∧ η ≠ 0 ∧
        S = ((indHom η).ker : Set (Fin n → F))} := by rfl

@[simp, grind =]
theorem mem_kernelCoverSet {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {n : ℕ} {S : Set (Fin n → F)} :
    S ∈ kernelCoverSet Ψ n ↔
      ∃ η : Fin n → F →+ G, (∀ i, η i ∈ insert 0 Ψ) ∧ η ≠ 0 ∧
        S = ((indHom η).ker : Set (Fin n → F)) := by rfl

@[simp]
theorem kernelCoverSet_zero {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) : kernelCoverSet Ψ 0 = ∅ := by
  ext S
  simp only [mem_kernelCoverSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro η _ hη _
  exact hη (Subsingleton.elim η 0)

@[simp]
theorem kernelCoverSet_empty {F G : Type*} [AddCommGroup F] [AddCommGroup G] (n : ℕ) :
    kernelCoverSet (∅ : Set (F →+ G)) n = ∅ := by
  ext S
  simp only [mem_kernelCoverSet, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
    iff_false, not_exists, not_and]
  intro η hη hne _
  exact hne (funext hη)

/-- Monotonicity of $\mathcal{K}_n(\Psi)$ under enlarging the weight set $\Psi$. -/
theorem kernelCoverSet_mono {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ₁ Ψ₂ : Set (F →+ G)} (h : Ψ₁ ⊆ Ψ₂) (n : ℕ) :
    kernelCoverSet Ψ₁ n ⊆ kernelCoverSet Ψ₂ n := by
  rintro S ⟨η, hη, hne, rfl⟩
  exact ⟨η, fun i ↦ Set.insert_subset_insert h (hη i), hne, rfl⟩

/-- Pointwise description of when $\mathcal{K}_n(\Psi)$ covers $F^n$. -/
theorem iUnion_kernelCoverSet_eq_univ_iff {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {n : ℕ} :
    (⋃ S ∈ kernelCoverSet Ψ n, S) = Set.univ ↔
      ∀ x : Fin n → F, ∃ η : Fin n → F →+ G,
        (∀ i, η i ∈ insert 0 Ψ) ∧ η ≠ 0 ∧ ∑ i : Fin n, η i (x i) = 0 := by
  simp only [Set.eq_univ_iff_forall, Set.mem_iUnion, mem_kernelCoverSet, exists_prop]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨S, ⟨η, hη, hne, rfl⟩, hxS⟩ := h x
    exact ⟨η, hη, hne, by simpa [AddMonoidHom.mem_ker] using hxS⟩
  · obtain ⟨η, hη, hne, hsum⟩ := h x
    exact ⟨((indHom η).ker : Set (Fin n → F)), ⟨η, hη, hne, rfl⟩,
      by simpa [AddMonoidHom.mem_ker] using hsum⟩

/-- **Theorem 4.1 (`thm:kernel-cover`)**: when $0 \notin \Psi$ and $n > 0$,
$\mathrm{D}_{\Psi}(G) \le n$ if and only if $F^n$ is covered by $\mathcal{K}_n(\Psi)$. -/
theorem weightedDavenportConstant_le_iff_kernelCover {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (h0 : (0 : F →+ G) ∉ Ψ)
    {n : ℕ} (hn : 0 < n) :
    weightedDavenportConstant Ψ ≤ (n : ℕ∞) ↔
      ⋃ S ∈ kernelCoverSet Ψ n, S = Set.univ := by
  classical
  rw [weightedDavenportConstant_le_natCast_iff_ofFn hn, iUnion_kernelCoverSet_eq_univ_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨I, ⟨i₀, hi₀⟩, ψ, hψ, hsum⟩ := not_isWeightedZeroSumFree_ofFn_iff.mp (h x)
    let η : Fin n → F →+ G := fun i ↦ if i ∈ I then ψ i else 0
    refine ⟨η, fun i ↦ ?_, fun hη0 ↦ ?_, ?_⟩
    · by_cases hi : i ∈ I
      · simp [η, hi, hψ i hi]
      · simp [η, hi]
    · have hηi₀ : η i₀ = 0 := congrFun hη0 i₀
      have hψi₀ : ψ i₀ = 0 := by simpa [η, hi₀] using hηi₀
      exact h0 (hψi₀ ▸ hψ i₀ hi₀)
    · have hsum_eq : ∑ i : Fin n, η i (x i) = ∑ i ∈ I, ψ i (x i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ I), η i (x i) = ∑ i ∈ I, ψ i (x i) := by
          have hf : Finset.univ.filter (fun i ↦ i ∈ I) = I := by ext i; simp
          rw [hf]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [η, hi]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ I), η i (x i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hni : i ∉ I := (Finset.mem_filter.mp hi).2
            simp [η, hni]
        rw [h1, h2, add_zero]
      exact hsum_eq.trans hsum
  · obtain ⟨η, hη, hne, hsum⟩ := h x
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ η i ≠ 0)
    have hJne : J.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    refine not_isWeightedZeroSumFree_ofFn_iff.mpr ⟨J, hJne, η, fun i hi ↦ ?_, ?_⟩
    · have hmem := hη i
      have hni : η i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact (Set.mem_insert_iff.mp hmem).resolve_left hni
    · have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ η i ≠ 0)
        (fun i ↦ η i (x i))
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ η i ≠ 0), η i (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have heq : η i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [heq]
      rw [hzero, add_zero] at hsplit
      exact hsplit.trans hsum

/-- **Theorem 4.1 (`eq:D-minimum`, positive-index infimum)**: for $0 \notin \Psi$,
$\mathrm{D}_{\Psi}(G)$ is the least $n > 0$ for which $\mathcal{K}_n(\Psi)$ covers $F^n$. -/
theorem weightedDavenportConstant_eq_sInf_kernelCover {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (h0 : (0 : F →+ G) ∉ Ψ) :
    weightedDavenportConstant Ψ =
      sInf {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        ⋃ S ∈ kernelCoverSet Ψ n, S = Set.univ} := by
  let Scov : Set ℕ∞ :=
    {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧ ⋃ S ∈ kernelCoverSet Ψ n, S = Set.univ}
  have hS : Scov =
      {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        weightedDavenportConstant Ψ ≤ (n : ℕ∞)} := by
    ext ℓ
    exact exists_congr fun n ↦ and_congr_right fun hn ↦ and_congr_right fun _ ↦
      (weightedDavenportConstant_le_iff_kernelCover h0 hn).symm
  change weightedDavenportConstant Ψ = sInf Scov
  rw [hS]
  by_cases htop : weightedDavenportConstant Ψ = ⊤
  · have hempty : {(ℓ : ℕ∞) | ∃ n : ℕ, 0 < n ∧ ℓ = (n : ℕ∞) ∧
        weightedDavenportConstant Ψ ≤ (n : ℕ∞)} = ∅ := by
      ext ℓ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro n _ _ hle
      exact (ENat.natCast_ne_top n) (top_le_iff.mp (htop ▸ hle))
    rw [hempty, sInf_empty, htop]
  · let m : ℕ := (weightedDavenportConstant Ψ).toNat
    have hm : (m : ℕ∞) = weightedDavenportConstant Ψ := ENat.natCast_toNat htop
    have hmpos : 0 < m := Nat.one_le_cast.mp (hm.symm ▸ one_le_weightedDavenportConstant Ψ)
    refine le_antisymm (le_sInf fun ℓ ⟨n, _, hℓ, hle⟩ ↦ hℓ ▸ hle) ?_
    rw [← hm]
    exact sInf_le ⟨m, hmpos, rfl, le_rfl⟩

/-- **Theorem 4.1 (`eq:D-minimum`, unrestricted $n \in \mathbb{N}$ form)**: including $n = 0$
does not change the infimum because $\mathcal{K}_0(\Psi) = \varnothing$ fails to cover
$F^0$. -/
theorem weightedDavenportConstant_eq_sInf_kernelCover' {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (h0 : (0 : F →+ G) ∉ Ψ) :
    weightedDavenportConstant Ψ =
      sInf {(ℓ : ℕ∞) | ∃ n : ℕ, ℓ = (n : ℕ∞) ∧ ⋃ S ∈ kernelCoverSet Ψ n, S = Set.univ} := by
  rw [weightedDavenportConstant_eq_sInf_kernelCover h0]
  congr 1
  ext ℓ
  refine exists_congr fun n ↦ ⟨fun ⟨_, hℓ, hcov⟩ ↦ ⟨hℓ, hcov⟩, fun ⟨hℓ, hcov⟩ ↦ ?_⟩
  refine ⟨?_, hℓ, hcov⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    rw [kernelCoverSet_zero, Set.biUnion_empty] at hcov
    exact Set.empty_ne_univ hcov
  · exact hn

end KernelCoverThm

/-! ### 3. Proposition 4.2, Lemma 4.7, and Theorem B -/

section Prop42Lemma47TheoremB

/-- **Proposition 4.2 (`cor:finite-coset-cover`)**: if $\Psi$ is finite and $\mathcal{K}_n(\Psi)$
covers $F^n$ for some $n > 0$, then $F$ admits a finite cover by left cosets of $\ker(\tau)$ with
$\tau \in \Psi$. -/
theorem exists_finite_leftCoset_cover_ker_of_kernelCover {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (hΨfin : Ψ.Finite)
    (hcov : ∃ n : ℕ, 0 < n ∧ ⋃ S ∈ kernelCoverSet Ψ n, S = Set.univ) :
    ∃ (k : ℕ) (τ : Fin k → F →+ G) (a : Fin k → F),
      (∀ j, τ j ∈ Ψ) ∧ (⋃ j, a j +ᵥ ((τ j).ker : Set F)) = Set.univ := by
  classical
  by_cases h0 : (0 : F →+ G) ∈ Ψ
  · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ h0, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_vadd_set, SetLike.mem_coe, AddMonoidHom.mem_ker,
      AddMonoidHom.zero_apply, vadd_eq_add, zero_add, exists_eq_right, Set.mem_univ, iff_true]
    exact ⟨0, trivial⟩
  · obtain ⟨n, hn, hcovn⟩ := hcov
    have hle : weightedDavenportConstant Ψ ≤ (n : ℕ∞) :=
      (weightedDavenportConstant_le_iff_kernelCover h0 hn).mpr hcovn
    have hntop : weightedDavenportConstant Ψ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    let d : ℕ := (weightedDavenportConstant Ψ).toNat
    have hd_eq : (d : ℕ∞) = weightedDavenportConstant Ψ := ENat.natCast_toNat hntop
    have hd_pos : 0 < d := Nat.one_le_cast.mp (hd_eq.symm ▸ one_le_weightedDavenportConstant Ψ)
    let m : ℕ := d - 1
    have hm_succ : m + 1 = d := Nat.sub_add_cancel hd_pos
    have hlt : (m : ℕ∞) < weightedDavenportConstant Ψ := by
      rw [← hd_eq]; exact Nat.cast_lt.mpr (Nat.sub_lt hd_pos zero_lt_one)
    obtain ⟨b, hb⟩ := lt_weightedDavenportConstant_iff_ofFn.mp hlt
    have hcovd : ⋃ S ∈ kernelCoverSet Ψ (m + 1), S = Set.univ := by
      rw [hm_succ]
      exact (weightedDavenportConstant_le_iff_kernelCover h0 hd_pos).mp hd_eq.symm.le
    let W : Set (Fin m → F →+ G) := {φ | ∀ i, φ i ∈ insert 0 Ψ}
    have hWfin : W.Finite := Set.Finite.pi' fun _ ↦ hΨfin.insert 0
    let S : Set G := (fun φ : Fin m → F →+ G ↦ ∑ i : Fin m, φ i (b i)) '' W
    have hSfin : S.Finite := hWfin.image _
    let P : Set ((F →+ G) × G) := {p | p.1 ∈ Ψ ∧ p.2 ∈ S ∧ ∃ a : F, p.1 a = -p.2}
    have hPfin : P.Finite := (hΨfin.prod hSfin).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
    let FP : Finset ((F →+ G) × G) := hPfin.toFinset
    let e : Fin FP.card ≃ FP := FP.equivFin.symm
    have he_mem : ∀ j : Fin FP.card, (e j).1 ∈ P := fun j ↦
      hPfin.mem_toFinset.mp (e j).2
    let τ : Fin FP.card → F →+ G := fun j ↦ (e j).1.1
    let a : Fin FP.card → F := fun j ↦ Classical.choose (he_mem j).2.2
    refine ⟨FP.card, τ, a, fun j ↦ (he_mem j).1, ?_⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [iUnion_kernelCoverSet_eq_univ_iff] at hcovd
    obtain ⟨η, hη, hne, hsum⟩ := hcovd (Fin.cons x b)
    have hsum' : η 0 x + ∑ i : Fin m, η i.succ (b i) = 0 := by
      simpa [Fin.sum_univ_succ] using hsum
    have hη0_ne : η 0 ≠ 0 := by
      intro hη0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin m, i₀ = j₀.succ :=
        Fin.cases (fun h ↦ absurd hη0 h) (fun j h ↦ ⟨j, rfl⟩) i₀ hi₀
      let I : Finset (Fin m) := Finset.univ.filter fun i ↦ η i.succ ≠ 0
      have hIne : I.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hi₀⟩⟩
      have hsumI : ∑ i ∈ I, η i.succ (b i) = 0 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ η i.succ ≠ 0)
          (fun i ↦ η i.succ (b i))
        have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ η i.succ ≠ 0), η i.succ (b i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have heq : η i.succ = 0 := not_not.mp (Finset.mem_filter.mp hi).2
            simp [heq]
        have hrem : ∑ i : Fin m, η i.succ (b i) = 0 := by simpa [hη0] using hsum'
        rw [hzero, add_zero] at hsplit
        exact hsplit.trans hrem
      exact (not_isWeightedZeroSumFree_ofFn_iff.mpr
        ⟨I, hIne, fun i ↦ η i.succ, fun i hi ↦
          (Set.mem_insert_iff.mp (hη i.succ)).resolve_left (Finset.mem_filter.mp hi).2,
          hsumI⟩) hb
    have hη0_mem : η 0 ∈ Ψ := (Set.mem_insert_iff.mp (hη 0)).resolve_left hη0_ne
    let s : G := ∑ i : Fin m, η i.succ (b i)
    have hs_mem : s ∈ S := ⟨fun i ↦ η i.succ, fun i ↦ hη i.succ, rfl⟩
    have hx_eq : η 0 x = -s := eq_neg_of_add_eq_zero_left hsum'
    have hp_mem : (η 0, s) ∈ FP :=
      hPfin.mem_toFinset.mpr ⟨hη0_mem, hs_mem, x, hx_eq⟩
    let j : Fin FP.card := e.symm ⟨(η 0, s), hp_mem⟩
    have hej : (e j).1 = (η 0, s) := by simp [j]
    have hτj : τ j = η 0 := congrArg Prod.fst hej
    have haj : τ j (a j) = -s := by
      have hspec := Classical.choose_spec (he_mem j).2.2
      change τ j (a j) = -(e j).1.2 at hspec
      rw [hspec, hej]
    rw [Set.mem_iUnion]
    refine ⟨j, Set.mem_vadd_set.mpr ⟨-a j + x, ?_, by simp⟩⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_neg, hτj, hx_eq, ← hτj, haj]
    simp

/-- **Lemma 4.7 (`lemma:sometau`)**: if $\tau \in \Psi$ and $F / \ker(\tau)$ is finite, then
$\mathrm{D}_{\Psi}(G) \le \mathrm{D}(F / \ker(\tau))$. -/
theorem weightedDavenportConstant_le_davenportConstant_quotient_ker {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} {τ : F →+ G}
    (hτ : τ ∈ Ψ) [Finite (F ⧸ τ.ker)] :
    weightedDavenportConstant Ψ ≤ (davenportConstant (F ⧸ τ.ker) : ℕ∞) := by
  let d : ℕ := davenportConstant (F ⧸ τ.ker)
  have hd : 0 < d := davenportConstant_pos (F ⧸ τ.ker)
  rw [weightedDavenportConstant_le_natCast_iff_ofFn hd]
  intro x
  rw [not_isWeightedZeroSumFree_ofFn_iff]
  let π : F →+ F ⧸ τ.ker := QuotientAddGroup.mk' τ.ker
  obtain ⟨I, hIne, hsum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp
    (not_isZeroSumFree_of_davenportConstant_le le_rfl (π ∘ x))
  refine ⟨I, hIne, fun _ ↦ τ, fun _ _ ↦ hτ, ?_⟩
  have hker : ∑ i ∈ I, x i ∈ τ.ker := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simpa [π, map_sum] using hsum
  simpa [map_sum] using hker

/-- Pigeonhole corollary of Lemma 4.7: $\mathrm{D}_{\Psi}(G) \le |F / \ker(\tau)|$ when
$\tau \in \Psi$ and $F / \ker(\tau)$ is finite. -/
theorem weightedDavenportConstant_le_card_quotient_ker {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} {τ : F →+ G}
    (hτ : τ ∈ Ψ) [Finite (F ⧸ τ.ker)] :
    weightedDavenportConstant Ψ ≤ (Nat.card (F ⧸ τ.ker) : ℕ∞) :=
  (weightedDavenportConstant_le_davenportConstant_quotient_ker hτ).trans
    (Nat.cast_le.mpr (davenportConstant_le_card (F ⧸ τ.ker)))

/-- Finiteness corollary of Lemma 4.7: if $\tau \in \Psi$ and $F / \ker(\tau)$ is finite, then
$\mathrm{D}_{\Psi}(G) < \infty$. -/
theorem weightedDavenportConstant_lt_top_of_finite_quotient_ker {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} {τ : F →+ G}
    (hτ : τ ∈ Ψ) [Finite (F ⧸ τ.ker)] :
    weightedDavenportConstant Ψ < ⊤ :=
  lt_of_le_of_lt (weightedDavenportConstant_le_davenportConstant_quotient_ker hτ)
    (ENat.natCast_lt_top _)

/-- **Theorem B**: for any finite subset $\Psi \subseteq \mathrm{Hom}(F, G)$, the following are
equivalent:
1. $\mathrm{D}_{\Psi}(G) < \infty$;
2. $F$ can be covered by finitely many left cosets of $\ker(\psi)$ ($\psi \in \Psi$);
3. $\mathrm{Im}(\tau)$ is finite for some $\tau \in \Psi$. -/
theorem weightedDavenportConstant_lt_top_tfae_of_finite {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] (Ψ : Finset (F →+ G)) :
    List.TFAE
      [weightedDavenportConstant (Ψ : Set (F →+ G)) < ⊤,
        ∃ (k : ℕ) (τ : Fin k → F →+ G) (a : Fin k → F),
          (∀ j, τ j ∈ Ψ) ∧ (⋃ j, a j +ᵥ ((τ j).ker : Set F)) = Set.univ,
        ∃ τ ∈ Ψ, Finite τ.range] := by
  tfae_have 1 → 2 := by
    intro hlt
    by_cases h0 : (0 : F →+ G) ∈ Ψ
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ h0, ?_⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_vadd_set, SetLike.mem_coe, AddMonoidHom.mem_ker,
        AddMonoidHom.zero_apply, vadd_eq_add, zero_add, exists_eq_right, Set.mem_univ, iff_true]
      exact ⟨0, trivial⟩
    · have h0' : (0 : F →+ G) ∉ (Ψ : Set (F →+ G)) := by simpa using h0
      let n : ℕ := (weightedDavenportConstant (Ψ : Set (F →+ G))).toNat
      have hn_eq : (n : ℕ∞) = weightedDavenportConstant (Ψ : Set (F →+ G)) :=
        ENat.natCast_toNat hlt.ne
      have hn_pos : 0 < n :=
        Nat.one_le_cast.mp (hn_eq.symm ▸ one_le_weightedDavenportConstant _)
      have hcov : ⋃ S ∈ kernelCoverSet (Ψ : Set (F →+ G)) n, S = Set.univ :=
        (weightedDavenportConstant_le_iff_kernelCover h0' hn_pos).mp hn_eq.symm.le
      simpa using exists_finite_leftCoset_cover_ker_of_kernelCover Ψ.finite_toSet ⟨n, hn_pos, hcov⟩
  tfae_have 2 → 3 := by
    rintro ⟨k, τ, a, hτ, hcov⟩
    have hcov' : ⋃ j ∈ (Finset.univ : Finset (Fin k)), a j +ᵥ ((τ j).ker : Set F) = Set.univ := by
      simpa using hcov
    obtain ⟨j, -, hj⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcov'
    have hfin_quot : Finite (F ⧸ (τ j).ker) := AddSubgroup.finite_quotient_of_finiteIndex
    exact ⟨τ j, hτ j, Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (τ j)).toEquiv⟩
  tfae_have 3 → 1 := by
    rintro ⟨τ, hτ, hfin⟩
    have hfin_quot : Finite (F ⧸ τ.ker) :=
      Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange τ).toEquiv.symm
    exact weightedDavenportConstant_lt_top_of_finite_quotient_ker (Finset.mem_coe.mpr hτ)
  tfae_finish

end Prop42Lemma47TheoremB

end Papers.arxiv_2607_02132
