module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.LocalColoring
public import Papers.arxiv_2607_20135.PeriodicExtension

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Approximately Invariant Measures, Periodic Towers, and Polynomial Markers

Approximate shift invariance of probability measures on the full shift $X = \{0, 1\}^{\mathbb{Z}}$
(`ℤ → Bool`), coverings of approximately periodic cylinder sets $X_{\mathrm{per}}^\ell(t)$ by
pairwise disjoint $\delta$-closed clopen towers up to an $\ell$-defined error set, and polynomial-
locality clopen marker sets for $K$-defined subsets of $X_{\mathrm{aper}}^\ell(t)$, following
Alon Dogon and Thomas Vidick, *Polynomial Hilbert-Schmidt stability of the lamplighter group*,
`arXiv:2607.20135v1`.

## Main declarations

* `IsApproxInvariantMeasure`: $(M, \eta)$-invariance of a probability measure on `ℤ → Bool` under
  a homeomorphism $\alpha$, with downward $M$-monotonicity (`IsApproxInvariantMeasure.anti`) and
  the $M$-defined disjoint sum inequality
  (`IsApproxInvariantMeasure.sum_abs_measureReal_image_sub_le`).
* `IsApproxInvariantMeasure.sum_abs_measureReal_zpow_sub_le`,
  `IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_le`,
  `IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_mul_le`: iterated shift and
  symmetric-difference bounds for pairwise disjoint $k$-defined families under `cantorShift`.
* `exists_extOrRestrict_measureReal_le_or_isDeltaClosedTower`, `exists_periodic_tower_covering`:
  periodic cylinder dichotomy and covering of $X_{\mathrm{per}}^\ell(t)$ by pairwise disjoint
  $\delta$-closed clopen towers and an error set $E$ with $\mu(E) < \upsilon$.
* `symmWindowGrp`, `isGroupIndep_symmWindowGrp_iff`,
  `isWindowDefined_of_isSetDefinedWrtMap_windowProj`, `exists_polynomial_marker`:
  `Multiplicative ℤ` definability bridge and polynomial-locality clopen marker theorem on the full
  shift.

## Source correspondence

* `arXiv:2607.20135v1`, Section 2.1 (`\label{def:approx_inv_meas}`):
  `IsApproxInvariantMeasure`, `IsApproxInvariantMeasure.anti`,
  `IsApproxInvariantMeasure.sum_abs_measureReal_image_sub_le`.
* `arXiv:2607.20135v1`, Section 6.2.2 (`\label{lem:approx_inv_measures}`):
  `IsApproxInvariantMeasure.sum_abs_measureReal_zpow_sub_le`,
  `IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_le`,
  `IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_mul_le`.
* `arXiv:2607.20135v1`, Section 6.1.2 (`\label{claim:62}`, `\label{lem:covering_per_seq}`):
  `exists_extOrRestrict_measureReal_le_or_isDeltaClosedTower`,
  `exists_periodic_tower_covering`.
* `arXiv:2607.20135v1`, Section 6.2.1 (`\label{prop:marker}`):
  `isGroupIndep_symmWindowGrp_iff`, `isWindowDefined_of_isSetDefinedWrtMap_windowProj`,
  `exists_polynomial_marker`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

open Function MeasureTheory Set TopologicalSpace
open scoped Pointwise

/-! ### 1. Approximately invariant probability measures and shift-invariance bounds -/

/-- A probability measure $\mu$ on `ℤ → Bool` is *$(M, \eta)$-invariant* under a homeomorphism
$\alpha$ if
$\sum_{x \in 2^{F_M}} |\mu(\alpha \llbracket x \rrbracket) - \mu(\llbracket x \rrbracket)|
\le \eta$. -/
def IsApproxInvariantMeasure (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (M : ℕ) (η : ℝ)
    (μ : Measure (ℤ → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∑ x : symmWindow M → Bool, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| ≤ η

lemma isApproxInvariantMeasure_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (M : ℕ) (η : ℝ)
    (μ : Measure (ℤ → Bool)) :
    IsApproxInvariantMeasure α M η μ =
      (IsProbabilityMeasure μ ∧
        ∑ x : symmWindow M → Bool, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| ≤ η) := rfl

@[simp, grind =]
lemma isApproxInvariantMeasure_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ}
    {μ : Measure (ℤ → Bool)} :
    IsApproxInvariantMeasure α M η μ ↔
      IsProbabilityMeasure μ ∧
        ∑ x : symmWindow M → Bool, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| ≤ η :=
  Iff.rfl

/-- Every $(M, \eta)$-invariant measure on `ℤ → Bool` is a probability measure. -/
theorem IsApproxInvariantMeasure.isProbabilityMeasure
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure α M η μ) : IsProbabilityMeasure μ := hμ.1

/-- The defect parameter $\eta$ of an $(M, \eta)$-invariant measure is nonnegative. -/
theorem IsApproxInvariantMeasure.nonneg
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure α M η μ) : 0 ≤ η :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hμ.2

/-- Upward monotonicity in the defect parameter $\eta$ for `IsApproxInvariantMeasure`. -/
theorem IsApproxInvariantMeasure.mono_eta
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η₁ η₂ : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure α M η₁ μ) (hη : η₁ ≤ η₂) :
    IsApproxInvariantMeasure α M η₂ μ := ⟨hμ.1, hμ.2.trans hη⟩

private lemma measurableSet_homeomorph_image (α : (ℤ → Bool) ≃ₜ (ℤ → Bool))
    {s : Set (ℤ → Bool)} (hs : IsClopen s) : MeasurableSet (α '' s) := by
  rw [← α.preimage_symm]; exact (hs.preimage α.symm.continuous).isOpen.measurableSet

private lemma one_homeomorph_image (s : Set (ℤ → Bool)) :
    ((1 : (ℤ → Bool) ≃ₜ (ℤ → Bool)) : (ℤ → Bool) → (ℤ → Bool)) '' s = s := by ext x; simp

private lemma zpow_add_image (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (a b : ℤ) (s : Set (ℤ → Bool)) :
    (α ^ (a + b)) '' s = (α ^ a) '' ((α ^ b) '' s) := by
  rw [zpow_add]; ext x; simp [Homeomorph.mul_apply]

/-- Disjoint $M$-defined sum bound: for any $(M, \eta)$-invariant measure $\mu$ under $\alpha$ and
any finite pairwise disjoint family $b$ of $M$-defined subsets of `ℤ → Bool`,
$\sum_i |\mu(\alpha(b_i)) - \mu(b_i)| \le \eta$. -/
theorem IsApproxInvariantMeasure.sum_abs_measureReal_image_sub_le
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure α M η μ) {ι : Type*} [Fintype ι]
    {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined M (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂)) :
    ∑ i : ι, |μ.real (α '' b i) - μ.real (b i)| ≤ η := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  let P : ι → Finset (symmWindow M → Bool) := fun i ↦ (windowProj M '' b i).toFinset
  have hP_disj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint P := fun i₁ _ i₂ _ hne ↦ by
    change Disjoint (P i₁) (P i₂)
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact (hb_def i₁).disjoint_image_windowProj (hb_disj hne)
  have hterm : ∀ i : ι, |μ.real (α '' b i) - μ.real (b i)| ≤
      ∑ x ∈ P i, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| := fun i ↦ by
    have hb_eq : b i = ⋃ x ∈ P i, windowCyl x := by
      simpa [P] using (hb_def i).eq_biUnion_windowCyl
    have h1 : μ.real (b i) = ∑ x ∈ P i, μ.real (windowCyl x) := by
      rw [hb_eq]
      exact measureReal_biUnion_finset
        (fun _ _ _ _ hne ↦ disjoint_windowCyl_of_ne hne) (fun x _ ↦ measurableSet_windowCyl x)
    have h2 : μ.real (α '' b i) = ∑ x ∈ P i, μ.real (α '' windowCyl x) := by
      rw [hb_eq, image_iUnion₂]
      exact measureReal_biUnion_finset
        (fun _ _ _ _ hne ↦ (Set.disjoint_image_iff α.injective).mpr (disjoint_windowCyl_of_ne hne))
        (fun x _ ↦ measurableSet_homeomorph_image α (isClopen_windowCyl x))
    rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ i : ι, |μ.real (α '' b i) - μ.real (b i)|
      ≤ ∑ x ∈ Finset.univ.biUnion P, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| :=
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.sum_biUnion hP_disj).symm
    _ ≤ ∑ x : symmWindow M → Bool, |μ.real (α '' windowCyl x) - μ.real (windowCyl x)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ η := hμ.2

/-- Downward monotonicity in the window radius $M$: if $M_1 \le M_2$ and $\mu$ is
$(M_2, \eta)$-invariant under $\alpha$, then $\mu$ is $(M_1, \eta)$-invariant under $\alpha$. -/
theorem IsApproxInvariantMeasure.anti
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M₁ M₂ : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hM : M₁ ≤ M₂) (hμ : IsApproxInvariantMeasure α M₂ η μ) :
    IsApproxInvariantMeasure α M₁ η μ :=
  ⟨hμ.1, hμ.sum_abs_measureReal_image_sub_le (fun x ↦ (isWindowDefined_windowCyl x).mono hM)
    (fun _ _ hne ↦ disjoint_windowCyl_of_ne hne)⟩

private lemma sum_abs_measureReal_zpow_sub_le_of_step
    {M : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {ι : Type*} [Fintype ι]
    {F : ι → Set (ℤ → Bool)} (hF_disj : Pairwise fun i₁ i₂ ↦ Disjoint (F i₁) (F i₂)) {q : ℤ}
    (hpos : 0 ≤ q → ∀ n < q.natAbs, ∀ i, IsWindowDefined M ((cantorShift ^ (n : ℤ)) '' F i))
    (hneg : q < 0 →
      ∀ n < q.natAbs, ∀ i, IsWindowDefined M ((cantorShift ^ (-((n + 1 : ℕ) : ℤ))) '' F i)) :
    ∑ i : ι, |μ.real ((cantorShift ^ q) '' F i) - μ.real (F i)| ≤ (q.natAbs : ℝ) * η := by
  rcases le_or_gt 0 q with hq0 | hq0
  · have hq_eq : q = (q.natAbs : ℤ) := (Int.natAbs_of_nonneg hq0).symm
    have hind : ∀ n ≤ q.natAbs,
        ∑ i : ι, |μ.real ((cantorShift ^ (n : ℤ)) '' F i) - μ.real (F i)| ≤ (n : ℝ) * η := by
      intro n; induction n with
      | zero => intro _; simp [one_homeomorph_image]
      | succ n ih =>
        intro hn
        let G : ι → Set (ℤ → Bool) := fun i ↦ (cantorShift ^ (n : ℤ)) '' F i
        have hG_disj : Pairwise fun i₁ i₂ ↦ Disjoint (G i₁) (G i₂) := fun _ _ hne ↦
          (Set.disjoint_image_iff (cantorShift ^ (n : ℤ)).injective).mpr (hF_disj hne)
        have hstep : ∀ i, (cantorShift ^ ((n + 1 : ℕ) : ℤ)) '' F i = cantorShift '' G i :=
          fun i ↦ by rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, zpow_add_image, zpow_one]
        calc ∑ i : ι, |μ.real ((cantorShift ^ ((n + 1 : ℕ) : ℤ)) '' F i) - μ.real (F i)|
            ≤ (∑ i : ι, |μ.real (cantorShift '' G i) - μ.real (G i)|) +
                ∑ i : ι, |μ.real (G i) - μ.real (F i)| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ ↦ by rw [hstep i]; exact abs_sub_le _ _ _
          _ ≤ η + (n : ℝ) * η :=
              add_le_add (hμ.sum_abs_measureReal_image_sub_le (hpos hq0 n (by omega)) hG_disj)
                (ih (by omega))
          _ = ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring
    conv_lhs => rw [hq_eq]
    exact hind q.natAbs le_rfl
  · have hq_eq : q = -(q.natAbs : ℤ) := by omega
    have hind : ∀ n ≤ q.natAbs,
        ∑ i : ι, |μ.real ((cantorShift ^ (-(n : ℤ))) '' F i) - μ.real (F i)| ≤ (n : ℝ) * η := by
      intro n; induction n with
      | zero => intro _; simp [one_homeomorph_image]
      | succ n ih =>
        intro hn
        let G : ι → Set (ℤ → Bool) := fun i ↦ (cantorShift ^ (-((n + 1 : ℕ) : ℤ))) '' F i
        have hG_disj : Pairwise fun i₁ i₂ ↦ Disjoint (G i₁) (G i₂) := fun _ _ hne ↦
          (Set.disjoint_image_iff (cantorShift ^ (-((n + 1 : ℕ) : ℤ))).injective).mpr (hF_disj hne)
        have hstep : ∀ i, cantorShift '' G i = (cantorShift ^ (-(n : ℤ))) '' F i := fun i ↦ by
          dsimp only [G]; nth_rw 1 [← zpow_one cantorShift]; rw [← zpow_add_image]
          exact congr_arg (fun m : ℤ ↦ (cantorShift ^ m) '' F i) (by omega)
        calc ∑ i : ι, |μ.real (G i) - μ.real (F i)|
            ≤ (∑ i : ι, |μ.real (cantorShift '' G i) - μ.real (G i)|) +
                ∑ i : ι, |μ.real ((cantorShift ^ (-(n : ℤ))) '' F i) - μ.real (F i)| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ ↦ by
                rw [abs_sub_comm (μ.real (cantorShift '' G i)), hstep i]; exact abs_sub_le _ _ _
          _ ≤ η + (n : ℝ) * η :=
              add_le_add (hμ.sum_abs_measureReal_image_sub_le (hneg hq0 n (by omega)) hG_disj)
                (ih (by omega))
          _ = ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring
    conv_lhs => rw [hq_eq]
    exact hind q.natAbs le_rfl

/-- Iterated shift total-variation bound: if $\mu$ is $(M, \eta)$-invariant under `cantorShift`,
$|q| + k \le M$, and $\{b_i\}$ is a finite pairwise disjoint family of $k$-defined subsets, then
$\sum_i |\mu(L^q b_i) - \mu(b_i)| \le |q| \eta$. -/
theorem IsApproxInvariantMeasure.sum_abs_measureReal_zpow_sub_le
    {M k : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {q : ℤ} (hq : q.natAbs + k ≤ M)
    {ι : Type*} [Fintype ι] {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined k (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂)) :
    ∑ i : ι, |μ.real ((cantorShift ^ q) '' b i) - μ.real (b i)| ≤ (q.natAbs : ℝ) * η :=
  sum_abs_measureReal_zpow_sub_le_of_step hμ hb_disj
    (fun _ n hn i ↦ ((hb_def i).image_cantorShift_zpow (n : ℤ)).mono
      (by rw [Int.natAbs_natCast]; omega))
    (fun _ n hn i ↦ ((hb_def i).image_cantorShift_zpow (-((n + 1 : ℕ) : ℤ))).mono
      (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega))

/-- Single-set specialization of `IsApproxInvariantMeasure.sum_abs_measureReal_zpow_sub_le`:
if $b$ is $k$-defined and $|q| + k \le M$, then $|\mu(L^q b) - \mu(b)| \le |q| \eta$. -/
theorem IsApproxInvariantMeasure.abs_measureReal_zpow_sub_le
    {M k : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {q : ℤ} (hq : q.natAbs + k ≤ M)
    {s : Set (ℤ → Bool)} (hs : IsWindowDefined k s) :
    |μ.real ((cantorShift ^ q) '' s) - μ.real s| ≤ (q.natAbs : ℝ) * η := by
  simpa using hμ.sum_abs_measureReal_zpow_sub_le hq (ι := Unit) (b := fun _ ↦ s)
    (fun _ ↦ hs) (fun _ _ hne ↦ (hne rfl).elim)

private lemma measureReal_symmDiff_eq_add_sub_two_inter {μ : Measure (ℤ → Bool)}
    [IsFiniteMeasure μ] {s t : Set (ℤ → Bool)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (symmDiff s t) = μ.real s + μ.real t - 2 * μ.real (s ∩ t) := by
  have h1 := measureReal_inter_add_sdiff (μ := μ) (s := s) ht
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := t) hs
  have h3 := measureReal_symmDiff_eq (μ := μ) hs ht
  rw [inter_comm t s] at h2; linarith

/-- Symmetric-difference bound for an approximately $L^q$-closed disjoint family of $k$-defined
sets: if $\sum_i \mu(L^q b_i \cap b_i) \ge (1 - \delta) \mu(\bigcup_i b_i)$ and $|q| + k \le M$,
then $\sum_i \mu(L^q b_i \triangle b_i) \le 2 \delta \mu(\bigcup_i b_i) + |q| \eta$. -/
theorem IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_le
    {M k : ℕ} {η δ : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {q : ℤ} (hq : q.natAbs + k ≤ M)
    {ι : Type*} [Fintype ι] {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined k (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂))
    (hclosed : (1 - δ) * μ.real (⋃ i, b i) ≤ ∑ i, μ.real (((cantorShift ^ q) '' b i) ∩ b i)) :
    ∑ i : ι, μ.real (symmDiff ((cantorShift ^ q) '' b i) (b i)) ≤
      2 * δ * μ.real (⋃ i, b i) + (q.natAbs : ℝ) * η := by
  have : IsProbabilityMeasure μ := hμ.1
  have hb_sum := (measureReal_iUnion_fintype (μ := μ) hb_disj fun i ↦ (hb_def i).measurableSet).symm
  have hpt : ∀ i : ι, μ.real (symmDiff ((cantorShift ^ q) '' b i) (b i)) ≤
      |μ.real ((cantorShift ^ q) '' b i) - μ.real (b i)| +
        2 * (μ.real (b i) - μ.real (((cantorShift ^ q) '' b i) ∩ b i)) := fun i ↦ by
    have hsd := measureReal_symmDiff_eq_add_sub_two_inter (μ := μ)
      (((hb_def i).image_cantorShift_zpow q).measurableSet) (hb_def i).measurableSet
    linarith [le_abs_self (μ.real ((cantorShift ^ q) '' b i) - μ.real (b i))]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hb_sum] at hsum_le
  linarith [hμ.sum_abs_measureReal_zpow_sub_le hq hb_def hb_disj]

private lemma sum_measureReal_symmDiff_neg_zpow_le
    {M k : ℕ} {η δ : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {q : ℤ} (hq : q.natAbs + k ≤ M)
    {ι : Type*} [Fintype ι] {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined k (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂))
    (hclosed : (1 - δ) * μ.real (⋃ i, b i) ≤ ∑ i, μ.real (((cantorShift ^ q) '' b i) ∩ b i)) :
    ∑ i : ι, μ.real (symmDiff ((cantorShift ^ (-q)) '' b i) (b i)) ≤
      2 * δ * μ.real (⋃ i, b i) + (q.natAbs : ℝ) * η := by
  have : IsProbabilityMeasure μ := hμ.1
  let A : ι → Set (ℤ → Bool) := fun i ↦ b i ∩ ((cantorShift ^ q) '' b i)
  let D : ι → Set (ℤ → Bool) := fun i ↦ b i \ ((cantorShift ^ q) '' b i)
  let F : ι ⊕ ι → Set (ℤ → Bool) := Sum.elim A D
  have hF_disj : Pairwise fun z₁ z₂ ↦ Disjoint (F z₁) (F z₂) := by
    rintro (i₁ | i₁) (i₂ | i₂) hne
    · exact (hb_disj fun h ↦ hne (congrArg Sum.inl h)).mono inter_subset_left inter_subset_left
    · by_cases hi : i₁ = i₂
      · subst hi; exact disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right
      · exact (hb_disj hi).mono inter_subset_left sdiff_subset
    · by_cases hi : i₁ = i₂
      · subst hi; exact (disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right).symm
      · exact (hb_disj hi).mono sdiff_subset inter_subset_left
    · exact (hb_disj fun h ↦ hne (congrArg Sum.inr h)).mono sdiff_subset sdiff_subset
  have hF_shift_def : ∀ (r : ℤ), r.natAbs + k ≤ M → (r + q).natAbs + k ≤ M →
      ∀ z : ι ⊕ ι, IsWindowDefined M ((cantorShift ^ r) '' F z) := by
    rintro r hr hrq (i | i)
    · dsimp only [F, Sum.elim_inl, A]
      rw [image_inter (cantorShift ^ r).injective, ← zpow_add_image]
      exact (((hb_def i).image_cantorShift_zpow r).mono (by omega)).inter
        (((hb_def i).image_cantorShift_zpow (r + q)).mono (by omega))
    · dsimp only [F, Sum.elim_inr, D]
      rw [image_sdiff (cantorShift ^ r).injective, ← zpow_add_image]
      exact (((hb_def i).image_cantorShift_zpow r).mono (by omega)).sdiff
        (((hb_def i).image_cantorShift_zpow (r + q)).mono (by omega))
  have hF_tv : ∑ z : ι ⊕ ι, |μ.real ((cantorShift ^ (-q)) '' F z) - μ.real (F z)| ≤
      (q.natAbs : ℝ) * η := by
    rw [← Int.natAbs_neg q]
    refine sum_abs_measureReal_zpow_sub_le_of_step hμ hF_disj (fun _ n hn z ↦ ?_)
      (fun _ n hn z ↦ ?_)
    · rw [Int.natAbs_neg] at hn
      refine hF_shift_def (n : ℤ) (by rw [Int.natAbs_natCast]; omega) ?_ z
      have : (n : ℤ) + q = -((q.natAbs - n : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]; omega
    · rw [Int.natAbs_neg] at hn
      refine hF_shift_def (-((n + 1 : ℕ) : ℤ))
        (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega) ?_ z
      have : -((n + 1 : ℕ) : ℤ) + q = ((q.natAbs - (n + 1) : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast]; omega
  have hb_sum := (measureReal_iUnion_fintype (μ := μ) hb_disj fun i ↦ (hb_def i).measurableSet).symm
  have hpt : ∀ i : ι, μ.real (symmDiff ((cantorShift ^ (-q)) '' b i) (b i)) ≤
      2 * (μ.real (b i) - μ.real (((cantorShift ^ q) '' b i) ∩ b i)) +
        |μ.real ((cantorShift ^ (-q)) '' A i) - μ.real (A i)| +
        |μ.real ((cantorShift ^ (-q)) '' D i) - μ.real (D i)| := fun i ↦ by
    have hA_eq : (cantorShift ^ (-q)) '' A i = ((cantorShift ^ (-q)) '' b i) ∩ b i := by
      dsimp only [A]; rw [image_inter (cantorShift ^ (-q)).injective, ← zpow_add_image,
        neg_add_cancel, zpow_zero, one_homeomorph_image, inter_comm]
    have hsd := measureReal_symmDiff_eq_add_sub_two_inter (μ := μ)
      (((hb_def i).image_cantorShift_zpow (-q)).measurableSet) (hb_def i).measurableSet
    have hb_part : b i = A i ∪ D i := (inter_union_sdiff _ _).symm
    have hAD_disj : Disjoint (A i) (D i) :=
      disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right
    have hD_clopen : IsClopen (D i) :=
      (((hb_def i).mono (Nat.le_add_right _ _)).sdiff
        ((hb_def i).image_cantorShift_zpow q)).isClopen
    have hmb : μ.real (b i) = μ.real (A i) + μ.real (D i) := by
      conv_lhs => rw [hb_part]; exact measureReal_union hAD_disj hD_clopen.isOpen.measurableSet
    have hmb_shift : μ.real ((cantorShift ^ (-q)) '' b i) =
        μ.real ((cantorShift ^ (-q)) '' A i) + μ.real ((cantorShift ^ (-q)) '' D i) := by
      rw [show (cantorShift ^ (-q)) '' b i = ((cantorShift ^ (-q)) '' A i) ∪
          ((cantorShift ^ (-q)) '' D i) by conv_lhs => rw [hb_part]; exact image_union _ _ _]
      exact measureReal_union
        ((Set.disjoint_image_iff (cantorShift ^ (-q)).injective).mpr hAD_disj)
        (measurableSet_homeomorph_image (cantorShift ^ (-q)) hD_clopen)
    have habsA := le_abs_self (μ.real (A i) - μ.real ((cantorShift ^ (-q)) '' A i))
    rw [abs_sub_comm] at habsA
    rw [← hA_eq] at hsd; rw [inter_comm ((cantorShift ^ q) '' b i) (b i)]
    linarith [le_abs_self (μ.real ((cantorShift ^ (-q)) '' D i) - μ.real (D i))]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hb_sum] at hsum_le
  rw [Fintype.sum_sum_type] at hF_tv; simp only [F, Sum.elim_inl, Sum.elim_inr] at hF_tv; linarith

private lemma sum_measureReal_symmDiff_zpow_mul_nat_le
    {M k : ℕ} {η δ : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {r : ℤ}
    {ι : Type*} [Fintype ι] {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined k (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂)) :
    ∀ n : ℕ, r.natAbs * n + k ≤ M →
      (1 ≤ n → ∑ i : ι, μ.real (symmDiff ((cantorShift ^ r) '' b i) (b i)) ≤
        2 * δ * μ.real (⋃ i, b i) + (r.natAbs : ℝ) * η) →
      ∑ i : ι, μ.real (symmDiff ((cantorShift ^ (r * (n : ℤ))) '' b i) (b i)) ≤
        2 * ((n : ℝ) * δ * μ.real (⋃ i, b i) + (r.natAbs : ℝ) * (n : ℝ) ^ 2 * η)
  | 0, _, _ => by simp [one_homeomorph_image]
  | n + 1, hn, hbase => by
    have : IsProbabilityMeasure μ := hμ.1
    have hη_nn : 0 ≤ η := hμ.nonneg
    have h1 := hbase (by omega)
    have hmul_le : r.natAbs * n + k ≤ M := by
      have := Nat.mul_le_mul_left r.natAbs (show n ≤ n + 1 by omega); omega
    have hih := sum_measureReal_symmDiff_zpow_mul_nat_le hμ hb_def hb_disj n hmul_le fun _ ↦ h1
    let D₁ : ι → Set (ℤ → Bool) := fun i ↦ ((cantorShift ^ r) '' b i) \ b i
    let D₂ : ι → Set (ℤ → Bool) := fun i ↦ b i \ ((cantorShift ^ r) '' b i)
    have hD₁_def : ∀ i, IsWindowDefined (k + r.natAbs) (D₁ i) := fun i ↦
      ((hb_def i).image_cantorShift_zpow r).sdiff ((hb_def i).mono (by omega))
    have hD₂_def : ∀ i, IsWindowDefined (k + r.natAbs) (D₂ i) := fun i ↦
      ((hb_def i).mono (by omega)).sdiff ((hb_def i).image_cantorShift_zpow r)
    have hqm : (r * (n : ℤ)).natAbs + (k + r.natAbs) ≤ M := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have : r.natAbs * n + r.natAbs = r.natAbs * (n + 1) := by ring
      omega
    have htv₁ := hμ.sum_abs_measureReal_zpow_sub_le hqm hD₁_def fun _ _ hne ↦
      ((Set.disjoint_image_iff (cantorShift ^ r).injective).mpr (hb_disj hne)).mono
        sdiff_subset sdiff_subset
    have htv₂ := hμ.sum_abs_measureReal_zpow_sub_le hqm hD₂_def fun _ _ hne ↦
      (hb_disj hne).mono sdiff_subset sdiff_subset
    have hpt : ∀ i : ι,
        μ.real (symmDiff ((cantorShift ^ (r * ((n + 1 : ℕ) : ℤ))) '' b i)
          ((cantorShift ^ (r * (n : ℤ))) '' b i)) ≤
        μ.real (symmDiff ((cantorShift ^ r) '' b i) (b i)) +
          |μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₁ i) - μ.real (D₁ i)| +
          |μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₂ i) - μ.real (D₂ i)| := fun i ↦ by
      have hmul : (cantorShift ^ (r * ((n + 1 : ℕ) : ℤ))) '' b i =
          (cantorShift ^ (r * (n : ℤ))) '' ((cantorShift ^ r) '' b i) := by
        rw [← zpow_add_image]
        exact congr_arg (fun m : ℤ ↦ (cantorShift ^ m) '' b i) (by push_cast; ring)
      have hm1 : μ.real (symmDiff ((cantorShift ^ (r * ((n + 1 : ℕ) : ℤ))) '' b i)
          ((cantorShift ^ (r * (n : ℤ))) '' b i)) =
          μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₁ i) +
            μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₂ i) := by
        rw [hmul, symmDiff_def, ← image_sdiff (cantorShift ^ (r * (n : ℤ))).injective,
          ← image_sdiff (cantorShift ^ (r * (n : ℤ))).injective]
        exact measureReal_union
          ((Set.disjoint_image_iff (cantorShift ^ (r * (n : ℤ))).injective).mpr
            disjoint_sdiff_sdiff)
          (((hD₂_def i).image_cantorShift_zpow (r * (n : ℤ))).measurableSet)
      have hm2 := measureReal_symmDiff_eq (μ := μ)
        (((hb_def i).image_cantorShift_zpow r).measurableSet) (hb_def i).measurableSet
      linarith [le_abs_self (μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₁ i) - μ.real (D₁ i)),
        le_abs_self (μ.real ((cantorShift ^ (r * (n : ℤ))) '' D₂ i) - μ.real (D₂ i))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hstep_sum : ∑ i : ι, μ.real
        (symmDiff ((cantorShift ^ (r * ((n + 1 : ℕ) : ℤ))) '' b i)
          ((cantorShift ^ (r * (n : ℤ))) '' b i)) ≤
        (2 * δ * μ.real (⋃ i, b i) + (r.natAbs : ℝ) * η) +
          2 * ((r.natAbs : ℝ) * (n : ℝ)) * η := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at htv₁ htv₂; linarith
    have hsum_tri := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      measureReal_symmDiff_le (μ := μ)
        (s := (cantorShift ^ (r * ((n + 1 : ℕ) : ℤ))) '' b i)
        (t := (cantorShift ^ (r * (n : ℤ))) '' b i) (b i)
    rw [Finset.sum_add_distrib] at hsum_tri
    have hquad : (2 * δ * μ.real (⋃ i, b i) + (r.natAbs : ℝ) * η +
        2 * ((r.natAbs : ℝ) * (n : ℝ)) * η) +
        2 * ((n : ℝ) * δ * μ.real (⋃ i, b i) + (r.natAbs : ℝ) * (n : ℝ) ^ 2 * η) ≤
        2 * (((n + 1 : ℕ) : ℝ) * δ * μ.real (⋃ i, b i) +
          (r.natAbs : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * η) := by
      push_cast
      nlinarith [show (0 : ℝ) ≤ (r.natAbs : ℝ) * η by positivity, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact hsum_tri.trans ((add_le_add hstep_sum hih).trans hquad)

/-- Iterated multiple symmetric-difference bound: for any $(M, \eta)$-invariant measure $\mu$
under `cantorShift`, any finite pairwise disjoint family $\{b_i\}$ of $k$-defined sets satisfying
$\sum_i \mu(L^q b_i \cap b_i) \ge (1 - \delta) \mu(\bigcup_i b_i)$, and any $m \in \mathbb{Z}$
with $|q m| + k \le M$,
$\sum_i \mu(L^{q m} b_i \triangle b_i) \le 2 (|m| \delta \mu(\bigcup_i b_i) + |q| m^2 \eta)$. -/
theorem IsApproxInvariantMeasure.sum_measureReal_symmDiff_zpow_mul_le
    {M k : ℕ} {η δ : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ)
    {ι : Type*} [Fintype ι] {b : ι → Set (ℤ → Bool)} (hb_def : ∀ i, IsWindowDefined k (b i))
    (hb_disj : Pairwise fun i₁ i₂ ↦ Disjoint (b i₁) (b i₂)) {q m : ℤ}
    (hclosed : (1 - δ) * μ.real (⋃ i, b i) ≤ ∑ i, μ.real (((cantorShift ^ q) '' b i) ∩ b i))
    (hqm : (q * m).natAbs + k ≤ M) :
    ∑ i : ι, μ.real (symmDiff ((cantorShift ^ (q * m)) '' b i) (b i)) ≤
      2 * ((m.natAbs : ℝ) * δ * μ.real (⋃ i, b i) +
        (q.natAbs : ℝ) * (m.natAbs : ℝ) ^ 2 * η) := by
  rw [Int.natAbs_mul] at hqm
  rcases le_or_gt 0 m with hnn | hneg
  · conv_lhs => rw [(Int.natAbs_of_nonneg hnn).symm]
    refine sum_measureReal_symmDiff_zpow_mul_nat_le hμ hb_def hb_disj m.natAbs hqm fun hm1 ↦ ?_
    have := Nat.le_mul_of_pos_right q.natAbs hm1
    exact hμ.sum_measureReal_symmDiff_zpow_le (by omega) hb_def hb_disj hclosed
  · have hm_eq : q * m = (-q) * (m.natAbs : ℤ) := by
      have hm_neg : m = -(m.natAbs : ℤ) := by omega
      conv_lhs => rw [hm_neg]
      ring
    rw [hm_eq]
    have hnat_neg : (-q).natAbs = q.natAbs := Int.natAbs_neg q
    have hres := sum_measureReal_symmDiff_zpow_mul_nat_le (r := -q) hμ hb_def hb_disj m.natAbs
      (by rw [hnat_neg]; exact hqm) fun hm1 ↦ by
        rw [hnat_neg]; have := Nat.le_mul_of_pos_right q.natAbs hm1
        exact sum_measureReal_symmDiff_neg_zpow_le hμ (by omega) hb_def hb_disj hclosed
    rwa [hnat_neg] at hres

/-! ### 2. Covering approximately periodic sequences by clopen towers -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

private lemma one_le_log_one_div_div {υ δ : ℝ} (hυ₀ : 0 < υ) (hυ₁ : υ ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) : 1 ≤ Real.log (1 / υ) / δ := by
  have h2 : (2 : ℝ) ≤ 1 / υ := by rw [le_div_iff₀ hυ₀]; linarith
  have hlog := half_le_log_two.trans (Real.log_le_log (by positivity) h2)
  rw [le_div_iff₀ hδ₀]; linarith

/-- Periodic cylinder dichotomy: there exists a universal constant $C_2 > 0$ such that for any
$0 < \upsilon, \delta \le 1/2$, any probability measure $\mu$ on `ℤ → Bool`, any $r \ge 1$, and any
pattern $x \in 2^{F_r}$, there is $r \le \ell_x \le C_2 r \log(1 / \upsilon) / \delta$ such that
either $\mu(\llbracket x^{\ell_x} \rrbracket) \le (\upsilon / 2) \mu(\llbracket x \rrbracket)$ or
$b = \llbracket x^{\ell_x} \rrbracket$ is $F_{\mathrm{per}(x) - 1}$-independent and forms a
$\delta$-closed clopen tower of height $\mathrm{per}(x)$. -/
theorem exists_extOrRestrict_measureReal_le_or_isDeltaClosedTower :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {υ δ : ℝ}, 0 < υ → υ ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ] {r : ℕ}, 1 ≤ r →
          ∀ x : symmWindow r → Bool,
            ∃ ℓ_x : ℕ, r ≤ ℓ_x ∧ (ℓ_x : ℝ) ≤ C₂ * (r : ℝ) * Real.log (1 / υ) / δ ∧
              (μ.real (windowCyl (extOrRestrict x ℓ_x)) ≤ (υ / 2) * μ.real (windowCyl x) ∨
                (IsWindowIndep cantorShift (minPeriod x - 1) (windowCyl (extOrRestrict x ℓ_x)) ∧
                  IsClopenTower cantorShift (windowCyl (extOrRestrict x ℓ_x)) (minPeriod x) ∧
                  IsDeltaClosedTower cantorShift μ δ
                    (windowCyl (extOrRestrict x ℓ_x)) (minPeriod x))) := by
  refine ⟨10, by positivity, fun {υ δ} hυ₀ hυ₁ hδ₀ hδ₁ μ _ {r} hr x ↦ ?_⟩
  classical
  let p := minPeriod x
  let N : ℕ := ⌈Real.log (2 / υ) / δ⌉₊
  have hp1 : 1 ≤ p := one_le_minPeriod x
  have hp_le : p ≤ 3 * r := (minPeriod_le x).trans (by omega)
  have hquot_ge_one := one_le_log_one_div_div hυ₀ hυ₁ hδ₀ hδ₁
  have hlog2 : Real.log (2 / υ) ≤ 2 * Real.log (1 / υ) := by
    have h2u : (2 : ℝ) ≤ 1 / υ := by rw [le_div_iff₀ hυ₀]; linarith
    calc Real.log (2 / υ) ≤ Real.log ((1 / υ) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith [show 2 / υ = 2 * (1 / υ) by ring])
      _ = 2 * Real.log (1 / υ) := by rw [Real.log_pow]; norm_num
  have hN_bound : (N : ℝ) ≤ 3 * (Real.log (1 / υ) / δ) := by
    have hnn : 0 ≤ Real.log (2 / υ) / δ :=
      div_nonneg (Real.log_nonneg (by rw [one_le_div hυ₀]; linarith)) hδ₀.le
    have hdiv : Real.log (2 / υ) / δ ≤ 2 * (Real.log (1 / υ) / δ) := by
      rw [div_le_iff₀ hδ₀]; exact hlog2.trans_eq (by field_simp)
    dsimp only [N]; linarith [(Nat.ceil_lt_add_one hnn).le]
  have hℓ_bound : ∀ m ≤ N, ((r + m * p : ℕ) : ℝ) ≤ 10 * (r : ℝ) * Real.log (1 / υ) / δ := by
    intro m hm
    have hmul : (m : ℝ) * (p : ℝ) ≤ 9 * (r : ℝ) * (Real.log (1 / υ) / δ) := by
      calc (m : ℝ) * (p : ℝ) ≤ (N : ℝ) * (3 * (r : ℝ)) :=
            mul_le_mul (Nat.cast_le.mpr hm) (by exact_mod_cast hp_le)
              (Nat.cast_nonneg p) (Nat.cast_nonneg N)
        _ ≤ 3 * (Real.log (1 / υ) / δ) * (3 * (r : ℝ)) := by nlinarith
        _ = 9 * (r : ℝ) * (Real.log (1 / υ) / δ) := by ring
    push_cast
    exact (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg r) hquot_ge_one) hmul).trans_eq
      (by ring)
  by_cases hex : ∃ m ∈ Finset.range (N + 1),
      IsDeltaClosedTower cantorShift μ δ (windowCyl (extOrRestrict x (r + m * p))) p
  · obtain ⟨m, hm_mem, hm_closed⟩ := hex
    have hind : IsWindowIndep cantorShift (p - 1) (windowCyl (extOrRestrict x (r + m * p))) :=
      isWindowIndep_minPeriod_sub_one_windowCyl_extOrRestrict x (Nat.le_add_right r (m * p))
    exact ⟨r + m * p, Nat.le_add_right r _,
      hℓ_bound m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)),
      Or.inr ⟨hind, (isWindowIndep_sub_one_iff_isClopenTower hp1 (isClopen_windowCyl _)).mp hind,
        hm_closed⟩⟩
  · push Not at hex
    have hdecay : ∀ m ≤ N, μ.real (windowCyl (extOrRestrict x (r + m * p))) ≤
        (1 - δ) ^ m * μ.real (windowCyl x) := by
      intro m; induction m with
      | zero => intro _; rw [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul, extOrRestrict_self]
      | succ m ih =>
        intro hm
        have hnot := not_le.mp (isDeltaClosedTower_iff.not.mp
          (hex m (Finset.mem_range.mpr (by omega))))
        have hsub : windowCyl (extOrRestrict x (r + (m + 1) * p)) ⊆
            ((cantorShift ^ (p : ℤ)) '' windowCyl (extOrRestrict x (r + m * p))) ∩
              windowCyl (extOrRestrict x (r + m * p)) := by
          rw [show r + (m + 1) * p = (r + m * p) + p by ring]
          exact windowCyl_extOrRestrict_add_minPeriod_subset x (r + m * p)
        exact ((measureReal_mono hsub).trans hnot.le).trans
          ((mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans_eq
            (by rw [pow_succ']; ring))
    have hpow_le : (1 - δ) ^ N ≤ υ / 2 := by
      have h2 : (1 - δ) ^ N ≤ Real.exp (-(N : ℝ) * δ) :=
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) N).trans_eq
          ((Real.exp_nat_mul (-δ) N).symm.trans (by ring_nf))
      have h3 : -(N : ℝ) * δ ≤ Real.log (υ / 2) := by
        have hmul := (div_le_iff₀ hδ₀).mp (Nat.le_ceil (Real.log (2 / υ) / δ))
        rw [show υ / 2 = (2 / υ)⁻¹ by field_simp, Real.log_inv]; linarith
      exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by positivity)))
    exact ⟨r + N * p, Nat.le_add_right r _, hℓ_bound N le_rfl,
      Or.inl ((hdecay N le_rfl).trans (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg))⟩

private def SamePeriodicOrbit {t : ℕ}
    (x₁ x₂ : {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t}) : Prop :=
  ∃ m : ℤ, minPeriodicExt x₂.1 = (cantorShift ^ m) (minPeriodicExt x₁.1)

private def periodicOrbitSetoid (t : ℕ) :
    Setoid {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t} where
  r := SamePeriodicOrbit
  iseqv := {
    refl := fun _ ↦ ⟨0, by simp⟩
    symm := fun ⟨m, hm⟩ ↦ ⟨-m, by
      rw [hm, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]⟩
    trans := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₂ + m₁, by rw [hm₂, hm₁, zpow_add, Homeomorph.mul_apply]⟩
  }

private lemma exists_shift_lt_minPeriod_of_samePeriodicOrbit {t : ℕ}
    {x₁ x₂ : {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t}} (h : SamePeriodicOrbit x₁ x₂) :
    ∃ m : ℕ, m < minPeriod x₁.1 ∧
      minPeriodicExt x₂.1 = (cantorShift ^ (m : ℤ)) (minPeriodicExt x₁.1) := by
  obtain ⟨k, hk⟩ := h
  let p := minPeriod x₁.1
  have hp1 : 1 ≤ p := one_le_minPeriod x₁.1
  let r₀ : ℤ := k % (p : ℤ)
  let q : ℤ := k / (p : ℤ)
  have hr_nn : 0 ≤ r₀ := Int.emod_nonneg k (by omega)
  have hr_lt : r₀ < (p : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hper_q : (cantorShift ^ ((p : ℤ) * q)) (minPeriodicExt x₁.1) = minPeriodicExt x₁.1 := by
    rw [zpow_mul]; induction q using Int.induction_on with
    | zero => simp
    | succ _ ih =>
      rw [zpow_add, zpow_one, Homeomorph.mul_apply, cantorShift_minPeriod_minPeriodicExt, ih]
    | pred _ ih =>
      rw [zpow_sub, zpow_one, Homeomorph.mul_apply, Homeomorph.inv_apply,
        (cantorShift ^ (p : ℤ)).symm_apply_eq.mpr (cantorShift_minPeriod_minPeriodicExt x₁.1).symm,
        ih]
  refine ⟨r₀.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hr_nn, hk, (Int.emod_add_mul_ediv k (p : ℤ)).symm,
    zpow_add, Homeomorph.mul_apply, hper_q]

private lemma disjoint_shift_windowCyl_of_not_samePeriodicOrbit {t : ℕ}
    {x₁ x₂ : {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t}}
    (hne : ¬ SamePeriodicOrbit x₁ x₂) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < minPeriod x₁.1) (hm₂ : m₂ < minPeriod x₂.1) :
    Disjoint ((cantorShift ^ (m₁ : ℤ)) '' windowCyl x₁.1)
      ((cantorShift ^ (m₂ : ℤ)) '' windowCyl x₂.1) := by
  by_contra hnd; rw [not_disjoint_iff] at hnd
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, z₂, hz₂, hz_eq⟩ := hnd
  let k : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
  have hk_mem : k ∈ symmWindow t := by have := x₁.2; have := x₂.2; rw [mem_symmWindow_iff]; omega
  have hkz : (cantorShift ^ k) z₁ = z₂ := by
    dsimp only [k]
    rw [sub_eq_add_neg, add_comm, zpow_add, Homeomorph.mul_apply, ← hz_eq,
      ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  let w₁ : symmWindow (3 * t) → Bool := windowProj (3 * t) ((cantorShift ^ k) (minPeriodicExt x₁.1))
  have hw₁_ext : minPeriodicExt w₁ = (cantorShift ^ k) (minPeriodicExt x₁.1) :=
    minPeriodicExt_windowProj_three_mul_zpow_minPeriodicExt x₁.2 k
  have hagree : extOrRestrict w₁ (2 * t) = extOrRestrict x₂.1 (2 * t) := by
    rw [extOrRestrict_eq_windowProj_minPeriodicExt, extOrRestrict_eq_windowProj_minPeriodicExt,
      windowProj_eq_iff]
    intro i hi
    have := mem_symmWindow_iff.mp hi; have := mem_symmWindow_iff.mp hk_mem
    have hi3 : i ∈ symmWindow (3 * t) := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
    have hik3 : i - k ∈ symmWindow (3 * t) := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
    have hcz := congr_fun hkz i; rw [cantorShift_zpow_apply] at hcz
    rw [hw₁_ext, cantorShift_zpow_apply, minPeriodicExt_apply_of_mem x₁.1 hik3,
      ← mem_windowCyl_iff_forall.mp hz₁ (i - k) hik3, hcz,
      mem_windowCyl_iff_forall.mp hz₂ i hi3, ← minPeriodicExt_apply_of_mem x₂.1 hi3]
  have hw₁_eq : w₁ = x₂.1 := by
    have hw₁_per := minPeriod_windowProj_three_mul_zpow_minPeriodicExt x₁.2 k
    calc w₁ = extOrRestrict (extOrRestrict w₁ (2 * t)) (3 * t) :=
          (extOrRestrict_extOrRestrict_of_le (by rw [hw₁_per]; have := x₁.2; omega)).symm
      _ = extOrRestrict (extOrRestrict x₂.1 (2 * t)) (3 * t) := by rw [hagree]
      _ = x₂.1 := extOrRestrict_extOrRestrict_of_le (by have := x₂.2; omega)
  exact hne ⟨k, by rw [← hw₁_eq, hw₁_ext]⟩

private lemma measureReal_periodicError_lt {t : ℕ} {υ : ℝ} (hυ₀ : 0 < υ)
    (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ]
    (ℓx : (symmWindow (3 * t) → Bool) → ℕ)
    (E_idx : Finset {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t})
    (hE_bad : ∀ x ∈ E_idx,
      μ.real (windowCyl (extOrRestrict x.1 (ℓx x.1))) ≤ (υ / 2) * μ.real (windowCyl x.1)) :
    μ.real (⋃ x ∈ E_idx, windowCyl (extOrRestrict x.1 (ℓx x.1))) < υ := by
  have h1 := measureReal_biUnion_finset_le (μ := μ) E_idx
    fun x ↦ windowCyl (extOrRestrict x.1 (ℓx x.1))
  have h2 := Finset.sum_le_sum hE_bad
  let emb : {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t} ↪ (symmWindow (3 * t) → Bool) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have h3 : ∑ x ∈ E_idx, (υ / 2) * μ.real (windowCyl x.1) ≤
      ∑ y : symmWindow (3 * t) → Bool, (υ / 2) * μ.real (windowCyl y) :=
    (Finset.sum_map E_idx emb fun y ↦ (υ / 2) * μ.real (windowCyl y)).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
  have huniv : ∑ y : symmWindow (3 * t) → Bool, μ.real (windowCyl y) = 1 := by
    have hpart := measureReal_iUnion_fintype (μ := μ)
      (f := fun y : symmWindow (3 * t) → Bool ↦ windowCyl y)
      (fun _ _ hne ↦ disjoint_windowCyl_of_ne hne) (fun y ↦ measurableSet_windowCyl y)
    rwa [iUnion_windowCyl_eq_univ, probReal_univ, eq_comm] at hpart
  have h4 : ∑ y : symmWindow (3 * t) → Bool, (υ / 2) * μ.real (windowCyl y) = υ / 2 := by
    rw [← Finset.mul_sum, huniv, mul_one]
  linarith

/-- Covering approximately periodic sequences by clopen towers: there exist universal constants
$C_1 > 0$ and $C_{\mathrm{def}} > 0$ such that for all $0 < \upsilon, \delta \le 1/2$, $t \ge 1$,
any probability measure $\mu$ on `ℤ → Bool`, and any $\ell \ge C_1 t \log(1/\upsilon)/\delta$,
$X_{\mathrm{per}}^\ell(t)$ is covered by a pairwise disjoint union of an $\ell$-defined error set
$E$ with $\mu(E) < \upsilon$ and finitely many $\delta$-closed clopen towers $(b_k, j_k)$ with
nonempty $\ell$-defined bases, $1 \le j_k \le t$, $(C_{\mathrm{def}} t \ell)$-defined tower levels,
and singleton $\pi_t$-projections $\pi_t(b_k)$. -/
theorem exists_periodic_tower_covering :
    ∃ (C₁ : ℝ) (C_def : ℕ), 0 < C₁ ∧ 0 < C_def ∧
      ∀ {υ δ : ℝ}, 0 < υ → υ ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        ∀ {t : ℕ}, 1 ≤ t →
          ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ] {ℓ : ℕ},
            C₁ * (t : ℝ) * Real.log (1 / υ) / δ ≤ (ℓ : ℝ) →
            ∃ (E : Set (ℤ → Bool)) (K : ℕ) (b : Fin K → Set (ℤ → Bool)) (j : Fin K → ℕ),
              IsWindowDefined ℓ E ∧
              μ.real E < υ ∧
              Pairwise (fun k₁ k₂ : Fin K ↦
                Disjoint (towerSet cantorShift (b k₁) (j k₁))
                  (towerSet cantorShift (b k₂) (j k₂))) ∧
              (∀ k : Fin K, Disjoint E (towerSet cantorShift (b k) (j k))) ∧
              approxPeriodicSet ℓ t ⊆ E ∪ (⋃ k : Fin K, towerSet cantorShift (b k) (j k)) ∧
              (∀ k : Fin K, (b k).Nonempty) ∧
              (∀ k : Fin K, 1 ≤ j k ∧ j k ≤ t) ∧
              (∀ k : Fin K, IsClopenTower cantorShift (b k) (j k)) ∧
              (∀ k : Fin K, IsDeltaClosedTower cantorShift μ δ (b k) (j k)) ∧
              (∀ k : Fin K, IsWindowDefined ℓ (b k)) ∧
              (∀ k : Fin K, IsTowerDefined cantorShift (C_def * t * ℓ) (b k) (j k)) ∧
              (∀ k : Fin K, ∃ x₀ : symmWindow t → Bool, windowProj t '' (b k) = {x₀}) := by
  obtain ⟨C₂, hC₂_pos, hClaim⟩ := exists_extOrRestrict_measureReal_le_or_isDeltaClosedTower
  refine ⟨3 * C₂ + 1, 2, by positivity, by omega,
    fun {υ δ} hυ₀ hυ₁ hδ₀ hδ₁ {t} ht μ _ {ℓ} hℓ ↦ ?_⟩
  classical
  have hquot_ge_one := one_le_log_one_div_div hυ₀ hυ₁ hδ₀ hδ₁
  choose ℓx hℓx_ge hℓx_le hℓx_cases using
    fun x : symmWindow (3 * t) → Bool ↦ hClaim hυ₀ hυ₁ hδ₀ hδ₁ μ (by omega) x
  have hℓx_add_t_le : ∀ x : symmWindow (3 * t) → Bool, ℓx x + t ≤ ℓ := fun x ↦ by
    have ht_le := le_mul_of_one_le_right (Nat.cast_nonneg t) hquot_ge_one
    have hsumR : ((ℓx x + t : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      push_cast
      linarith [hℓx_le x, show C₂ * ((3 * t : ℕ) : ℝ) * Real.log (1 / υ) / δ +
        (t : ℝ) * (Real.log (1 / υ) / δ) = (3 * C₂ + 1) * (t : ℝ) * Real.log (1 / υ) / δ by
          push_cast; ring]
    exact_mod_cast hsumR
  let S₀ := {x : symmWindow (3 * t) → Bool // minPeriod x ≤ t}
  let Good (x : S₀) : Prop :=
    IsWindowIndep cantorShift (minPeriod x.1 - 1) (windowCyl (extOrRestrict x.1 (ℓx x.1))) ∧
      IsClopenTower cantorShift (windowCyl (extOrRestrict x.1 (ℓx x.1))) (minPeriod x.1) ∧
      IsDeltaClosedTower cantorShift μ δ (windowCyl (extOrRestrict x.1 (ℓx x.1))) (minPeriod x.1)
  let QGood := {q : Quotient (periodicOrbitSetoid t) //
    ∃ x : S₀, Quotient.mk (periodicOrbitSetoid t) x = q ∧ Good x}
  let rep : QGood → S₀ := fun q ↦ q.2.choose
  have hrep_mk : ∀ q : QGood, Quotient.mk (periodicOrbitSetoid t) (rep q) = q.1 :=
    fun q ↦ q.2.choose_spec.1
  have hrep_good : ∀ q : QGood, Good (rep q) := fun q ↦ q.2.choose_spec.2
  let E_idx : Finset S₀ := Finset.univ.filter fun x ↦ ¬ ∃ y : S₀, SamePeriodicOrbit x y ∧ Good y
  let E : Set (ℤ → Bool) := ⋃ x ∈ E_idx, windowCyl (extOrRestrict x.1 (ℓx x.1))
  let K : ℕ := Fintype.card QGood
  let eFin : Fin K ≃ QGood := (Fintype.equivFin QGood).symm
  let xk : Fin K → S₀ := fun k ↦ rep (eFin k)
  let b : Fin K → Set (ℤ → Bool) := fun k ↦ windowCyl (extOrRestrict (xk k).1 (ℓx (xk k).1))
  let j : Fin K → ℕ := fun k ↦ minPeriod (xk k).1
  have hb_sub : ∀ x : S₀, windowCyl (extOrRestrict x.1 (ℓx x.1)) ⊆ windowCyl x.1 := fun x ↦ by
    simpa only [extOrRestrict_self] using windowCyl_extOrRestrict_anti x.1 (hℓx_ge x.1)
  have hE_def : IsWindowDefined ℓ E := IsWindowDefined.biUnion fun x _ ↦
    (isWindowDefined_windowCyl _).mono (by have := hℓx_add_t_le x.1; omega)
  have hE_meas : μ.real E < υ := measureReal_periodicError_lt hυ₀ μ ℓx E_idx fun x hx ↦
    (hℓx_cases x.1).resolve_right fun hg ↦ (Finset.mem_filter.mp hx).2 ⟨x, ⟨0, by simp⟩, hg⟩
  have htow_disj : Pairwise fun k₁ k₂ : Fin K ↦
      Disjoint (towerSet cantorShift (b k₁) (j k₁)) (towerSet cantorShift (b k₂) (j k₂)) := by
    intro k₁ k₂ hne
    have hnot_orb : ¬ SamePeriodicOrbit (xk k₁) (xk k₂) := fun horb ↦ by
      have hq := Quotient.sound (s := periodicOrbitSetoid t) horb
      rw [hrep_mk, hrep_mk] at hq; exact hne (eFin.injective (Subtype.ext hq))
    rw [towerSet_def, towerSet_def, disjoint_iUnion_left]
    intro i₁; rw [disjoint_iUnion_right]; intro i₂
    exact (disjoint_shift_windowCyl_of_not_samePeriodicOrbit hnot_orb i₁.2 i₂.2).mono
      (image_mono (hb_sub (xk k₁))) (image_mono (hb_sub (xk k₂)))
  have hE_tow_disj : ∀ k : Fin K, Disjoint E (towerSet cantorShift (b k) (j k)) := by
    intro k; dsimp only [E]; rw [disjoint_iUnion₂_left]; intro x hx
    have hnot_orb : ¬ SamePeriodicOrbit x (xk k) := fun horb ↦
      (Finset.mem_filter.mp hx).2 ⟨xk k, horb, hrep_good (eFin k)⟩
    rw [towerSet_def, disjoint_iUnion_right]; intro i
    have hd := disjoint_shift_windowCyl_of_not_samePeriodicOrbit hnot_orb
      (one_le_minPeriod x.1) i.2
    rw [Nat.cast_zero, zpow_zero, one_homeomorph_image] at hd
    exact hd.mono (hb_sub x) (image_mono (hb_sub (xk k)))
  have hcov : approxPeriodicSet ℓ t ⊆ E ∪ (⋃ k : Fin K, towerSet cantorShift (b k) (j k)) := by
    intro z hz
    let y : symmWindow ℓ → Bool := windowProj ℓ z
    have hy_per : minPeriod y ≤ t := mem_approxPeriodicSet_iff_minPeriod_le.mp hz
    let x : symmWindow (3 * t) → Bool := extOrRestrict y (3 * t)
    have hx_per : minPeriod x ≤ t := by
      rw [minPeriod_extOrRestrict_of_le (hy_per.trans (by omega))]; exact hy_per
    have hz_cyl : z ∈ windowCyl (extOrRestrict x ℓ) := by
      rw [extOrRestrict_extOrRestrict_of_le (hy_per.trans (by omega))]; rfl
    let xs : S₀ := ⟨x, hx_per⟩
    by_cases hgood_orb : ∃ w : S₀, SamePeriodicOrbit xs w ∧ Good w
    · obtain ⟨w, hxw, hw_good⟩ := hgood_orb
      let qg : QGood := ⟨Quotient.mk (periodicOrbitSetoid t) xs,
        ⟨w, Quotient.sound (Setoid.symm' (periodicOrbitSetoid t) hxw), hw_good⟩⟩
      let k := eFin.symm qg
      have hxk_eq : xk k = rep qg := by simp [xk, k]
      have horb_k : SamePeriodicOrbit (xk k) xs :=
        Quotient.exact (by rw [hxk_eq, hrep_mk] :
          Quotient.mk (periodicOrbitSetoid t) (xk k) = Quotient.mk (periodicOrbitSetoid t) xs)
      obtain ⟨m, hm_lt, hm_ext⟩ := exists_shift_lt_minPeriod_of_samePeriodicOrbit horb_k
      refine Or.inr (mem_iUnion.mpr ⟨k, mem_towerSet_iff.mpr ⟨⟨m, hm_lt⟩,
        ⟨(cantorShift ^ (-(m : ℤ))) z, mem_windowCyl_iff_forall.mpr fun i hi ↦ ?_, ?_⟩⟩⟩)
      · rw [cantorShift_zpow_apply, sub_neg_eq_add, extOrRestrict_apply]
        have him_mem : i + (m : ℤ) ∈ symmWindow ℓ := by
          have := mem_symmWindow_iff.mp hi; have := (xk k).2; have := hℓx_add_t_le (xk k).1
          rw [mem_symmWindow_iff]; omega
        have hz_val := mem_windowCyl_iff_forall.mp hz_cyl (i + (m : ℤ)) him_mem
        rw [extOrRestrict_apply] at hz_val
        have hext_val := congr_fun hm_ext (i + (m : ℤ))
        rw [cantorShift_zpow_apply, add_sub_cancel_right] at hext_val
        exact hz_val.trans hext_val
      · rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    · exact Or.inl (mem_iUnion₂.mpr ⟨xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_orb⟩,
        windowCyl_extOrRestrict_anti xs.1 (by have := hℓx_add_t_le xs.1; omega) hz_cyl⟩)
  refine ⟨E, K, b, j, hE_def, hE_meas, htow_disj, hE_tow_disj, hcov,
    fun k ↦ nonempty_windowCyl _, fun k ↦ ⟨one_le_minPeriod _, (xk k).2⟩,
    fun k ↦ (hrep_good (eFin k)).2.1, fun k ↦ (hrep_good (eFin k)).2.2,
    fun k ↦ (isWindowDefined_windowCyl _).mono (by have := hℓx_add_t_le (xk k).1; omega),
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have h3t_le_ℓ : 3 * t ≤ ℓ := by
      have := hℓx_ge (xk k).1; have := hℓx_add_t_le (xk k).1; omega
    have hb_def : IsWindowDefined ℓ (b k) :=
      (isWindowDefined_windowCyl _).mono (by have := hℓx_add_t_le (xk k).1; omega)
    have hjk : j k ≤ t := (xk k).2
    refine (hb_def.isTowerDefined_cantorShift (j k)).mono ?_
    have h1 : ℓ + (j k - 1) ≤ ℓ + t := by omega
    have h2 : ℓ + t ≤ 2 * t * ℓ := by nlinarith
    exact h1.trans h2
  · have ht_le : t ≤ ℓx (xk k).1 := by have := hℓx_ge (xk k).1; omega
    exact ⟨windowRestrict ht_le (extOrRestrict (xk k).1 (ℓx (xk k).1)),
      image_windowProj_windowCyl_of_le ht_le _⟩

/-! ### 3. Group-action definability bridge and polynomial marker lemma -/

/-- Symmetric window $F_n \subseteq \mathbb{Z}$ viewed inside `Multiplicative ℤ`. -/
def symmWindowGrp (n : ℕ) : Finset (Multiplicative ℤ) :=
  (symmWindow n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩

lemma symmWindowGrp_def (n : ℕ) :
    symmWindowGrp n = (symmWindow n).map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩ :=
  rfl

@[simp, grind =]
lemma mem_symmWindowGrp_iff {n : ℕ} {g : Multiplicative ℤ} :
    g ∈ symmWindowGrp n ↔ g.toAdd ∈ symmWindow n := by
  rw [symmWindowGrp_def, Finset.mem_map]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hg ↦ ⟨g.toAdd, hg, rfl⟩⟩

lemma one_mem_symmWindowGrp (n : ℕ) : (1 : Multiplicative ℤ) ∈ symmWindowGrp n :=
  mem_symmWindowGrp_iff.mpr (zero_mem_symmWindow n)

lemma inv_mem_symmWindowGrp {n : ℕ} {g : Multiplicative ℤ} (hg : g ∈ symmWindowGrp n) :
    g⁻¹ ∈ symmWindowGrp n := by
  have := mem_symmWindow_iff.mp (mem_symmWindowGrp_iff.mp hg)
  rw [mem_symmWindowGrp_iff, toAdd_inv, mem_symmWindow_iff]; omega

@[simp, grind =]
lemma card_symmWindowGrp (n : ℕ) : (symmWindowGrp n).card = 2 * n + 1 := by
  rw [symmWindowGrp_def, Finset.card_map, card_symmWindow]

/-- Inclusion $B_{F_t}(r) \subseteq F_{r t}$ for word-metric balls in `Multiplicative ℤ`. -/
theorem wordBall_symmWindowGrp_subset (t r : ℕ) :
    Group.wordBall (symmWindowGrp t) r ⊆ symmWindowGrp (r * t) := by
  have hsym : Group.symmUnitFinset (symmWindowGrp t) = symmWindowGrp t := by
    ext g
    rw [Group.mem_symmUnitFinset_iff]
    refine ⟨?_, Or.inl⟩
    rintro (hg | hginv | rfl)
    · exact hg
    · simpa using inv_mem_symmWindowGrp hginv
    · exact one_mem_symmWindowGrp t
  induction r with
  | zero =>
    intro g hg; rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    subst hg; rw [Nat.zero_mul]; exact one_mem_symmWindowGrp 0
  | succ r ih =>
    intro g hg; rw [Group.wordBall_add, Group.wordBall_one, hsym, Finset.mem_mul] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
    have := mem_symmWindow_iff.mp (mem_symmWindowGrp_iff.mp (ih hg₁))
    have := mem_symmWindow_iff.mp (mem_symmWindowGrp_iff.mp hg₂)
    rw [mem_symmWindowGrp_iff, toAdd_mul, mem_symmWindow_iff]
    have : (((r + 1) * t : ℕ) : ℤ) = ((r * t : ℕ) : ℤ) + (t : ℤ) := by push_cast; ring
    omega

private lemma smul_cantor_set_eq_zpow_image (g : Multiplicative ℤ) (A : Set (ℤ → Bool)) :
    g • A = (cantorShift ^ g.toAdd) '' A := by ext x; simp [Set.mem_smul_set]

/-- Equivalence between `MulAction.IsGroupIndep (symmWindowGrp t)` for the `Multiplicative ℤ`
shift action and `IsWindowIndep cantorShift t`. -/
theorem isGroupIndep_symmWindowGrp_iff {t : ℕ} {A : Set (ℤ → Bool)} :
    MulAction.IsGroupIndep (symmWindowGrp t) A ↔ IsWindowIndep cantorShift t A := by
  rw [MulAction.isGroupIndep_def, isWindowIndep_def]
  refine ⟨fun h i hi ↦ ?_, fun h g hg hg1 ↦ ?_⟩
  · obtain ⟨hi0, hi_mem⟩ := Finset.mem_erase.mp hi
    have hd := h (Multiplicative.ofAdd i) (mem_symmWindowGrp_iff.mpr hi_mem)
      fun h1 ↦ hi0 (congrArg Multiplicative.toAdd h1)
    rw [smul_cantor_set_eq_zpow_image, toAdd_ofAdd] at hd; exact hd.symm
  · rw [smul_cantor_set_eq_zpow_image]
    exact (h g.toAdd (Finset.mem_erase.mpr
      ⟨fun h0 ↦ hg1 (Multiplicative.toAdd.injective h0), mem_symmWindowGrp_iff.mp hg⟩)).symm

private lemma biUnion_smul_symmWindowGrp (t : ℕ) (A : Set (ℤ → Bool)) :
    (⋃ g ∈ symmWindowGrp t, g • A) = ⋃ j ∈ symmWindow t, (cantorShift ^ j) '' A := by
  ext x; simp only [mem_iUnion, mem_symmWindowGrp_iff, smul_cantor_set_eq_zpow_image]
  exact ⟨fun ⟨g, hg, hx⟩ ↦ ⟨g.toAdd, hg, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨Multiplicative.ofAdd j, hj, hx⟩⟩

/-- Any subset $A \subseteq 2^{\mathbb{Z}}$ that is `symmWindowGrp m`-defined with respect to the
$\pi_\ell$-coloring on a $K$-defined subset $\Xi$ is $(\max(K, \ell) + m)$-defined in the cylinder
sense. -/
theorem isWindowDefined_of_isSetDefinedWrtMap_windowProj {K ℓ m N : ℕ}
    {Ξ A : Set (ℤ → Bool)} (hΞ : IsWindowDefined K Ξ) (e : (symmWindow ℓ → Bool) ≃ Fin N)
    (hA : MulAction.IsSetDefinedWrtMap (symmWindowGrp m) Ξ
      (fun y : Ξ ↦ e (windowProj ℓ y.1)) A) :
    IsWindowDefined (max K ℓ + m) A := by
  let φ : Ξ → Fin N := fun y ↦ e (windowProj ℓ y.1)
  let B : Fin N → Set (ℤ → Bool) := fun c ↦ Subtype.val '' (φ ⁻¹' {c})
  have hB_def : ∀ c : Fin N, IsWindowDefined (max K ℓ) (B c) := fun c ↦ by
    have hB_eq : B c = Ξ ∩ windowCyl (e.symm c) := Set.ext fun x ↦
      ⟨by rintro ⟨⟨x, hxΞ⟩, hxc, rfl⟩; exact ⟨hxΞ, mem_windowCyl_iff.mpr (e.eq_symm_apply.mpr hxc)⟩,
        fun ⟨hxΞ, hxc⟩ ↦ ⟨⟨x, hxΞ⟩,
          mem_singleton_iff.mpr (e.eq_symm_apply.mp (mem_windowCyl_iff.mp hxc)), rfl⟩⟩
    rw [hB_eq]
    exact (hΞ.mono (le_max_left K ℓ)).inter ((isWindowDefined_windowCyl _).mono (le_max_right K ℓ))
  have hΞ_mono : IsWindowDefined (max K ℓ + m) Ξ := hΞ.mono (by have := le_max_left K ℓ; omega)
  rw [MulAction.isSetDefinedWrtMap_def] at hA
  induction hA with
  | empty => exact IsWindowDefined.empty _
  | univ => exact hΞ_mono
  | gen g hg c =>
    have := mem_symmWindow_iff_natAbs_le.mp (mem_symmWindowGrp_iff.mp hg)
    rw [smul_cantor_set_eq_zpow_image]
    exact (((hB_def c).image_cantorShift_zpow g.toAdd).mono (by omega)).inter hΞ_mono
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sdiff_self _ ih => exact hΞ_mono.sdiff ih

/-- Polynomial clopen marker theorem for the full shift: there exists a universal constant
$C_{\mathrm{mk}} > 0$ such that for any $\ell, t, K \in \mathbb{N}$ and any $K$-defined subset
$\Xi \subseteq X_{\mathrm{aper}}^\ell(t)$, there exists a clopen $F_t$-independent subset
$Z \subseteq \Xi$ whose $F_t$-shifts cover $\Xi$ and which is $R$-defined for some
$R \le C_{\mathrm{mk}} (\max(K, \ell) + t^3 + t \log^* \ell)$. -/
theorem exists_polynomial_marker :
    ∃ C_mk : ℕ, 0 < C_mk ∧
      ∀ (ℓ t K : ℕ) {Ξ : Set (ℤ → Bool)},
        Ξ ⊆ approxAperiodicSet ℓ t → IsWindowDefined K Ξ →
          ∃ (Z : Set (ℤ → Bool)) (R : ℕ),
            Z ⊆ Ξ ∧ IsClopen Z ∧ IsWindowIndep cantorShift t Z ∧
            (Ξ ⊆ ⋃ j ∈ symmWindow t, (cantorShift ^ j) '' Z) ∧
            R ≤ C_mk * (max K ℓ + t ^ 3 + t * Nat.iteratedLog ℓ) ∧ IsWindowDefined R Z := by
  obtain ⟨C_r, C_F, hMarker⟩ :=
    MulAction.exists_clopen_marker_of_isClopen (Γ := Multiplicative ℤ) (X := ℤ → Bool)
  let C_mk : ℕ := max 1 (2 + C_r + 9 * C_F)
  refine ⟨C_mk, by omega, fun ℓ t K {Ξ} hΞ_sub hΞ_def ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨Ξ, K, Subset.rfl, hΞ_def.isClopen, isWindowIndep_zero cantorShift Ξ,
      fun x hx ↦ mem_iUnion₂.mpr ⟨0, zero_mem_symmWindow 0, ⟨x, hx, by simp⟩⟩, ?_, hΞ_def⟩
    exact (by have := le_max_left K ℓ; omega : K ≤ 1 * (max K ℓ + 0 ^ 3 + 0 * Nat.iteratedLog ℓ))
      |>.trans (Nat.mul_le_mul_right _ (le_max_left 1 _))
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    let eℓ : (symmWindow ℓ → Bool) ≃ Fin (2 ^ (2 * ℓ + 1)) :=
      Fintype.equivFinOfCardEq (card_pattern_symmWindow ℓ)
    let φ : Ξ → Fin (2 ^ (2 * ℓ + 1)) := fun y ↦ eℓ (windowProj ℓ y.1)
    have hφ_prop : MulAction.IsProperContColoring (symmWindowGrp t) Ξ φ := by
      rw [MulAction.isProperContColoring_iff_indep]
      refine ⟨continuous_of_discreteTopology.comp
        ((continuous_windowProj ℓ).comp continuous_subtype_val),
        fun c ↦ isGroupIndep_symmWindowGrp_iff.mpr ?_⟩
      have hsub : Subtype.val '' (φ ⁻¹' {c}) ⊆ Ξ ∩ windowCyl (eℓ.symm c) := by
        rintro _ ⟨⟨x, hxΞ⟩, hxc, rfl⟩
        exact ⟨hxΞ, mem_windowCyl_iff.mpr (eℓ.eq_symm_apply.mpr hxc)⟩
      rcases (Ξ ∩ windowCyl (eℓ.symm c)).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀Ξ, hx₀c⟩
      · rw [eq_empty_of_subset hsub hemp, isWindowIndep_def]; exact fun _ _ ↦ disjoint_bot_left
      · have hx₀_ind := mem_approxAperiodicSet_iff.mp (hΞ_sub hx₀Ξ)
        rw [mem_windowCyl_iff.mp hx₀c] at hx₀_ind
        exact hx₀_ind.subset (hsub.trans inter_subset_right)
    obtain ⟨Z, hZ_sub, hZ_clopen, hZ_indep, hZ_cov, hZ_def⟩ :=
      hMarker (one_mem_symmWindowGrp t) (fun _ hg ↦ inv_mem_symmWindowGrp hg)
        hΞ_def.isClopen φ hφ_prop
    let rN : ℕ := Nat.iteratedLog (2 ^ (2 * ℓ + 1)) + C_r + C_F * (symmWindowGrp t).card ^ 2
    have hZ_win : IsWindowDefined (max K ℓ + rN * t) Z :=
      isWindowDefined_of_isSetDefinedWrtMap_windowProj hΞ_def eℓ
        (hZ_def.mono (wordBall_symmWindowGrp_subset t rN))
    have hrN_bound : max K ℓ + rN * t ≤ C_mk * (max K ℓ + t ^ 3 + t * Nat.iteratedLog ℓ) := by
      have hlog := Nat.iteratedLog_pow_two_mul_add_one_le ℓ
      have hcard : (symmWindowGrp t).card ≤ 3 * t := by rw [card_symmWindowGrp]; omega
      have hcf : C_F * (symmWindowGrp t).card ^ 2 ≤ 9 * C_F * t ^ 2 :=
        (Nat.mul_le_mul_left C_F (Nat.pow_le_pow_left hcard 2)).trans_eq (by ring)
      have hrN_le : rN ≤ Nat.iteratedLog ℓ + (2 + C_r) + 9 * C_F * t ^ 2 := by dsimp [rN]; omega
      have hmul : rN * t ≤ (2 + C_r + 9 * C_F) * t ^ 3 + t * Nat.iteratedLog ℓ := by
        calc rN * t ≤ (Nat.iteratedLog ℓ + (2 + C_r) + 9 * C_F * t ^ 2) * t :=
              Nat.mul_le_mul_right t hrN_le
          _ = t * Nat.iteratedLog ℓ + (2 + C_r) * t + 9 * C_F * t ^ 3 := by ring
          _ ≤ t * Nat.iteratedLog ℓ + (2 + C_r) * t ^ 3 + 9 * C_F * t ^ 3 := by
              have := Nat.mul_le_mul_left (2 + C_r) (show t ≤ t ^ 3 by nlinarith); omega
          _ = (2 + C_r + 9 * C_F) * t ^ 3 + t * Nat.iteratedLog ℓ := by ring
      calc max K ℓ + rN * t
          ≤ 1 * max K ℓ + ((2 + C_r + 9 * C_F) * t ^ 3 + 1 * (t * Nat.iteratedLog ℓ)) := by omega
        _ ≤ C_mk * max K ℓ + (C_mk * t ^ 3 + C_mk * (t * Nat.iteratedLog ℓ)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left 1 _))
              (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right 1 _))
                (Nat.mul_le_mul_right _ (le_max_left 1 _)))
        _ = C_mk * (max K ℓ + t ^ 3 + t * Nat.iteratedLog ℓ) := by ring
    rw [biUnion_smul_symmWindowGrp] at hZ_cov
    exact ⟨Z, max K ℓ + rN * t, hZ_sub, hZ_clopen,
      isGroupIndep_symmWindowGrp_iff.mp hZ_indep, hZ_cov, hrN_bound, hZ_win⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`MulAction.exists_isProperContColoring`, `MulAction.exists_clopen_marker`, and
`exists_polynomial_marker` on `ℤ → Bool` at parameters `t = 1`, `ℓ = 1`, `K = 1`, witnessed by the
period-3 sequence `i ↦ decide (i % 3 = 0)`. -/
theorem witness_localColoring_and_polynomial_marker :
    let F : Finset (Multiplicative ℤ) := symmWindowGrp 1
    let Y : Set (ℤ → Bool) := approxAperiodicSet 1 1
    let x₀ : ℤ → Bool := fun i ↦ decide (i % 3 = 0)
    x₀ ∈ Y ∧ Y.Nonempty ∧ IsCompact Y ∧ IsOpen Y ∧
      (1 : Multiplicative ℤ) ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧
      (∀ g ∈ F, g ≠ 1 → ∀ x ∈ Y, g • x ≠ x) ∧
      (∃ (N : ℕ) (φ : Y → Fin N), MulAction.IsProperContColoring F Y φ) ∧
      (∃ (C_r C_col : ℕ) (N : ℕ) (ψ : Y → Fin (C_col * F.card ^ 2)),
        0 < C_col ∧ MulAction.IsProperContColoring F Y ψ ∧
        ∃ φ : Y → Fin N, MulAction.IsMapDefinedWrtMap
          (Group.wordBall F (Nat.iteratedLog N + C_r)) Y φ ψ) ∧
      (∃ (C_r C_F : ℕ) (Z : Set (ℤ → Bool)),
        Z ⊆ Y ∧ IsClopen Z ∧ MulAction.IsGroupIndep F Z ∧
        (Y ⊆ ⋃ g ∈ F, g • Z) ∧
        ∃ (N : ℕ) (φ : Y → Fin N), MulAction.IsSetDefinedWrtMap
          (Group.wordBall F (Nat.iteratedLog N + C_r + C_F * F.card ^ 2)) Y φ Z) ∧
      (∃ (C_mk : ℕ) (Z : Set (ℤ → Bool)) (R : ℕ),
        0 < C_mk ∧ Z ⊆ Y ∧ IsClopen Z ∧ IsWindowIndep cantorShift 1 Z ∧
        (Y ⊆ ⋃ j ∈ symmWindow 1, (cantorShift ^ j) '' Z) ∧
        R ≤ C_mk * (max 1 1 + 1 ^ 3 + 1 * Nat.iteratedLog 1) ∧ IsWindowDefined R Z) := by
  intro F Y x₀
  have hx₀_indep : IsWindowIndep cantorShift 1 (windowCyl (windowProj 1 x₀)) := by
    rw [isWindowIndep_iff_nat]
    intro k hk1 hk
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [disjoint_left]
    rintro z hz1 ⟨w, hw1, rfl⟩
    have h0 := mem_windowCyl_iff_forall.mp hz1 0 (by simp [mem_symmWindow_iff])
    have h1 := mem_windowCyl_iff_forall.mp hw1 (-1) (by simp [mem_symmWindow_iff])
    simp only [Nat.cast_one, zpow_one, cantorShift_apply] at h0
    have hEq : x₀ (-1) = x₀ 0 := h1.symm.trans h0
    revert hEq; decide
  have hx₀Y : x₀ ∈ Y := mem_approxAperiodicSet_iff.mpr hx₀_indep
  have hY_ne : Y.Nonempty := ⟨x₀, hx₀Y⟩
  have hY_clopen : IsClopen Y := isClopen_approxAperiodicSet 1 1
  have hY_comp : IsCompact Y := hY_clopen.isClosed.isCompact
  have hY_open : IsOpen Y := hY_clopen.isOpen
  have h1F : (1 : Multiplicative ℤ) ∈ F := one_mem_symmWindowGrp 1
  have hFsym : ∀ g ∈ F, g⁻¹ ∈ F := fun _ hg ↦ inv_mem_symmWindowGrp hg
  let e₁ : (symmWindow 1 → Bool) ≃ Fin (2 ^ (2 * 1 + 1)) :=
    Fintype.equivFinOfCardEq (card_pattern_symmWindow 1)
  let φ : Y → Fin (2 ^ (2 * 1 + 1)) := fun y ↦ e₁ (windowProj 1 y.1)
  have hφ_prop : MulAction.IsProperContColoring F Y φ := by
    rw [MulAction.isProperContColoring_iff_indep]
    refine ⟨continuous_of_discreteTopology.comp
      ((continuous_windowProj 1).comp continuous_subtype_val),
      fun c ↦ isGroupIndep_symmWindowGrp_iff.mpr ?_⟩
    have hsub : Subtype.val '' (φ ⁻¹' {c}) ⊆ Y ∩ windowCyl (e₁.symm c) := by
      rintro _ ⟨⟨x, hxY⟩, hxc, rfl⟩
      exact ⟨hxY, mem_windowCyl_iff.mpr (e₁.eq_symm_apply.mpr hxc)⟩
    rcases (Y ∩ windowCyl (e₁.symm c)).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀Y, hy₀c⟩
    · rw [eq_empty_of_subset hsub hemp, isWindowIndep_def]; exact fun _ _ ↦ disjoint_bot_left
    · have hy₀_ind := mem_approxAperiodicSet_iff.mp hy₀Y
      rw [mem_windowCyl_iff.mp hy₀c] at hy₀_ind
      exact hy₀_ind.subset (hsub.trans inter_subset_right)
  have h_free : ∀ g ∈ F, g ≠ 1 → ∀ x ∈ Y, g • x ≠ x := by
    intro g hg hg1 x hxY hgx
    have hInd := (MulAction.isProperContColoring_iff_indep.mp hφ_prop).2 (φ ⟨x, hxY⟩)
    have hnot := (MulAction.isGroupIndep_iff_smul_notMem.mp hInd) g hg hg1 x ⟨⟨x, hxY⟩, rfl, rfl⟩
    exact hnot ⟨⟨x, hxY⟩, rfl, hgx.symm⟩
  obtain ⟨C_r, C_col, hC_col, hRed⟩ :=
    MulAction.exists_isProperContColoring (Γ := Multiplicative ℤ) (X := ℤ → Bool)
  obtain ⟨ψ, hψ_prop, hψ_def⟩ := hRed h1F hFsym (Or.inl ⟨hY_comp, hY_open⟩) φ hφ_prop
  obtain ⟨C_r', C_F, hMk⟩ :=
    MulAction.exists_clopen_marker (Γ := Multiplicative ℤ) (X := ℤ → Bool)
  obtain ⟨Z₁, hZ₁_sub, hZ₁_clopen, hZ₁_indep, hZ₁_cov, hZ₁_def⟩ :=
    hMk h1F hFsym (Or.inl ⟨hY_comp, hY_open⟩) φ hφ_prop
  obtain ⟨C_mk, hC_mk, hPoly⟩ := exists_polynomial_marker
  obtain ⟨Z₂, R, hZ₂_sub, hZ₂_clopen, hZ₂_indep, hZ₂_cov, hR_le, hZ₂_def⟩ :=
    hPoly 1 1 1 Subset.rfl (isWindowDefined_approxAperiodicSet 1 1)
  exact ⟨hx₀Y, hY_ne, hY_comp, hY_open, h1F, hFsym, h_free,
    ⟨2 ^ (2 * 1 + 1), φ, hφ_prop⟩,
    ⟨C_r, C_col, 2 ^ (2 * 1 + 1), ψ, hC_col, hψ_prop, φ, hψ_def⟩,
    ⟨C_r', C_F, Z₁, hZ₁_sub, hZ₁_clopen, hZ₁_indep, hZ₁_cov, 2 ^ (2 * 1 + 1), φ, hZ₁_def⟩,
    ⟨C_mk, Z₂, R, hC_mk, hZ₂_sub, hZ₂_clopen, hZ₂_indep, hZ₂_cov, hR_le, hZ₂_def⟩⟩

end Papers.arxiv_2607_20135
