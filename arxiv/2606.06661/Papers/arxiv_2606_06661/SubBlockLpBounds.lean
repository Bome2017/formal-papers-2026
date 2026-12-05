module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06661.Defs
public import Papers.arxiv_2606_06661.L2Orthogonality

/-!
# Sub-Block Decomposition, Binomial Orthogonality, and Uniform $L^{2\ell}$ Bounds

Sub-block partitioning modulo `μ`, windowed $\ell^2$ energy `windowDelta`, binomial Fourier
orthogonality, and the discrete Gronwall argument yielding uniform $L^{2\ell}(\mathbb{T}, m)$
bounds for `alphaPoly` and `betaPoly` from the proof of Theorem `\label{t1}` in Sergey A. Denisov,
*Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* `subBlockA`, `subBlockB`, `subSumA`, `subSumB`, `windowDelta`.
* `alphaPoly_group_eq_subSumA`, `betaPoly_group_eq_subSumB`.
* `sup_integral_norm_pow_alphaPoly_betaPoly_le`.

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - Residue-class decomposition and grouping (`lines 377–398`): `subBlockA`, `subBlockB`,
    `subSumA`, `subSumB`, `windowDelta`, `alphaPoly_group_eq_subSumA`,
    `betaPoly_group_eq_subSumB`.
  - Binomial orthogonality and $L^{2\ell}$ bounds (`\eqref{poy1}`–`\eqref{poy2}`,
    `lines 400–443`): `sup_integral_norm_pow_alphaPoly_betaPoly_le`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

/-- `s`-th sub-block `P^{(d)}_s = P_{s * μ + d}` in residue class `d` modulo `μ`. -/
noncomputable def subBlockA (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d s : ℕ) : ℂ[X] :=
  alphaBlock ε n δ (s * μ + d)

/-- `s`-th sub-block `Q^{(d)}_s = Q_{s * μ + d}` in residue class `d` modulo `μ`. -/
noncomputable def subBlockB (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d s : ℕ) : ℂ[X] :=
  betaBlock ε n δ (s * μ + d)

/-- Partial sum `f^{(d)}_j = ∑_{s ≤ j} P^{(d)}_s`. -/
noncomputable def subSumA (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) : ℂ[X] :=
  ∑ s ∈ Finset.range (j + 1), subBlockA ε n δ μ d s

/-- Partial sum `g^{(d)}_j = ∑_{s ≤ j} Q^{(d)}_s`. -/
noncomputable def subSumB (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) : ℂ[X] :=
  ∑ s ∈ Finset.range (j + 1), subBlockB ε n δ μ d s

/-- Definitional equation for `subBlockA`. -/
theorem subBlockA_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d s : ℕ) :
    subBlockA ε n δ μ d s = alphaBlock ε n δ (s * μ + d) := by rfl

/-- Definitional equation for `subBlockB`. -/
theorem subBlockB_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d s : ℕ) :
    subBlockB ε n δ μ d s = betaBlock ε n δ (s * μ + d) := by rfl

/-- Definitional equation for `subSumA`. -/
theorem subSumA_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) :
    subSumA ε n δ μ d j = ∑ s ∈ Finset.range (j + 1), subBlockA ε n δ μ d s := by rfl

/-- Definitional equation for `subSumB`. -/
theorem subSumB_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) :
    subSumB ε n δ μ d j = ∑ s ∈ Finset.range (j + 1), subBlockB ε n δ μ d s := by rfl

@[simp] theorem subSumA_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d : ℕ) :
    subSumA ε n δ μ d 0 = subBlockA ε n δ μ d 0 := by simp [subSumA_def]

@[simp] theorem subSumB_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d : ℕ) :
    subSumB ε n δ μ d 0 = subBlockB ε n δ μ d 0 := by simp [subSumB_def]

@[simp] theorem subSumA_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) :
    subSumA ε n δ μ d (j + 1) = subSumA ε n δ μ d j + subBlockA ε n δ μ d (j + 1) := by
  simp [subSumA_def, Finset.sum_range_succ]

@[simp] theorem subSumB_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (μ d j : ℕ) :
    subSumB ε n δ μ d (j + 1) = subSumB ε n δ μ d j + subBlockB ε n δ μ d (j + 1) := by
  simp [subSumB_def, Finset.sum_range_succ]

/-- Windowed $\ell^2$ energy `Δ_j = (∑_{|s - j * μ| ≤ 3 * μ} ‖δ s‖ ^ 2) ^ (1 / 2)` (`line 381`). -/
noncomputable def windowDelta (μ : ℕ) (δ : ℕ → ℂ) (j : ℕ) : ℝ :=
  Real.sqrt (∑ s ∈ Finset.Icc (j * μ - 3 * μ) (j * μ + 3 * μ), ‖δ s‖ ^ 2)

/-- Definitional equation for `windowDelta`. -/
theorem windowDelta_def (μ : ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    windowDelta μ δ j =
      Real.sqrt (∑ s ∈ Finset.Icc (j * μ - 3 * μ) (j * μ + 3 * μ), ‖δ s‖ ^ 2) := by rfl

theorem windowDelta_sq_eq (μ : ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    windowDelta μ δ j ^ 2 = ∑ s ∈ Finset.Icc (j * μ - 3 * μ) (j * μ + 3 * μ), ‖δ s‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_sq_le_windowDelta_sq {μ r j : ℕ} (hr : r ≤ 3 * μ) (δ : ℕ → ℂ) :
    ‖δ (j * μ + r)‖ ^ 2 ≤ windowDelta μ δ j ^ 2 := by
  rw [windowDelta_sq_eq]
  exact Finset.single_le_sum (f := fun s ↦ ‖δ s‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

theorem summable_windowDelta_sq {μ : ℕ} (hμ : 1 ≤ μ) {δ : ℕ → ℂ}
    (hδ : Summable (fun s ↦ ‖δ s‖ ^ 2)) :
    Summable (fun j : ℕ ↦ windowDelta μ δ j ^ 2) := by
  have hshift (c : ℕ) : Summable (fun j : ℕ ↦ ‖δ (j * μ + c)‖ ^ 2) :=
    hδ.comp_injective fun a b hab ↦
      Nat.mul_right_cancel (by omega : 0 < μ) (Nat.add_right_cancel hab)
  let W := Finset.range (6 * μ + 1)
  have hdom : ∀ j : ℕ, windowDelta μ δ (j + 3) ^ 2 ≤
      ∑ r ∈ W, ‖δ (j * μ + r)‖ ^ 2 := by
    intro j
    rw [windowDelta_sq_eq]
    let emb : ℕ ↪ ℕ := ⟨fun r ↦ j * μ + r, fun a b h ↦ by dsimp only at h; omega⟩
    have hsub : Finset.Icc ((j + 3) * μ - 3 * μ) ((j + 3) * μ + 3 * μ) ⊆ W.map emb := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hsub1 : (j + 3) * μ - 3 * μ = j * μ := by rw [Nat.add_mul]; omega
      have hadd1 : (j + 3) * μ + 3 * μ = j * μ + 6 * μ := by rw [Nat.add_mul]; omega
      rw [hsub1, hadd1] at hs
      refine Finset.mem_map.mpr ⟨s - j * μ, Finset.mem_range.mpr (by omega), ?_⟩
      change j * μ + (s - j * μ) = s
      omega
    calc (∑ s ∈ Finset.Icc ((j + 3) * μ - 3 * μ) ((j + 3) * μ + 3 * μ), ‖δ s‖ ^ 2)
        ≤ ∑ s ∈ W.map emb, ‖δ s‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ r ∈ W, ‖δ (j * μ + r)‖ ^ 2 := Finset.sum_map _ _ _
  have hsum_shift : Summable (fun j : ℕ ↦ windowDelta μ δ (j + 3) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom
      (summable_sum fun r _ ↦ hshift r)
  exact (summable_nat_add_iff 3).mp hsum_shift

private theorem residue_block_injOn {μ : ℕ} (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 < μ) : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 * μ + p.1) S := by
  rintro ⟨r₁, s₁⟩ hp1 ⟨r₂, s₂⟩ hp2 heq
  have hr1 : r₁ < μ := hS (r₁, s₁) hp1
  have hr2 : r₂ < μ := hS (r₂, s₂) hp2
  change s₁ * μ + r₁ = s₂ * μ + r₂ at heq
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : s₁ * μ + μ ≤ s₂ * μ := by
        simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right μ hlt
      linarith [Nat.zero_le r₂]
    · have hle : s₂ * μ + μ ≤ s₁ * μ := by
        simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right μ hlt
      linarith [Nat.zero_le r₁]
  have hr : r₁ = r₂ := by subst hs; omega
  exact Prod.ext hr hs

private theorem sum_range_subBlock_eq {μ d : ℕ} (hd : d < μ) (j : ℕ) (B : ℕ → ℂ[X]) :
    (∑ m ∈ Finset.range ((j + 1) * μ + d), B m) =
      (∑ r ∈ Finset.range d, ∑ s ∈ Finset.range (j + 2), B (s * μ + r)) +
        ∑ r ∈ Finset.Ico d μ, ∑ s ∈ Finset.range (j + 1), B (s * μ + r) := by
  have hμ : 1 ≤ μ := by omega
  let f : ℕ × ℕ → ℕ := fun p ↦ p.2 * μ + p.1
  let S₁ := Finset.range d ×ˢ Finset.range (j + 2)
  let S₂ := Finset.Ico d μ ×ˢ Finset.range (j + 1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_product, Finset.mem_range] at hp1
    rw [Finset.mem_product, Finset.mem_Ico] at hp2
    omega
  have hinj : Set.InjOn f (S₁ ∪ S₂ : Finset (ℕ × ℕ)) := by
    refine residue_block_injOn _ fun p hp ↦ ?_
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_range.mp (Finset.mem_product.mp h).1).trans hd
    · exact (Finset.mem_Ico.mp (Finset.mem_product.mp h).1).2
  have himg : (S₁ ∪ S₂).image f = Finset.range ((j + 1) * μ + d) := by
    ext m
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨r, s⟩, hmem, heq⟩
      change s * μ + r = m at heq
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1
        have hsm : s * μ ≤ (j + 1) * μ := Nat.mul_le_mul_right μ (Nat.lt_succ_iff.mp h1.2)
        omega
      · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h2
        have hsm : s * μ + μ ≤ (j + 1) * μ := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right μ h2.2
        omega
    · intro hm
      let r := m % μ
      let s := m / μ
      have hmod : r < μ := Nat.mod_lt m hμ
      have hdiv : s * μ + r = m := Nat.div_add_mod' m μ
      refine ⟨(r, s), ?_, hdiv⟩
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range, Finset.mem_Ico, Finset.mem_range]
      by_cases hlt : r < d
      · left
        refine ⟨hlt, ?_⟩
        by_contra hge
        push Not at hge
        have hle : (j + 1) * μ + μ ≤ s * μ := by
          have h1 : (j + 2) * μ ≤ s * μ := Nat.mul_le_mul_right μ hge
          have h2 : (j + 2) * μ = (j + 1) * μ + μ := by ring
          linarith
        omega
      · right
        refine ⟨⟨by omega, hmod⟩, ?_⟩
        by_contra hge
        push Not at hge
        have hle : (j + 1) * μ ≤ s * μ := Nat.mul_le_mul_right μ hge
        omega
  rw [← himg, Finset.sum_image hinj, Finset.sum_union hdisj, Finset.sum_product,
    Finset.sum_product]

/-- Grouping identity (`\eqref{list1}`, `\eqref{list2}`) for
`alphaPoly ε n δ ((j + 1) * μ + d - 1)` in terms of `subSumA` at levels `j + 1` and `j`. -/
theorem alphaPoly_group_eq_subSumA (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) {μ d : ℕ} (hd : d < μ)
    (j : ℕ) :
    alphaPoly ε n δ ((j + 1) * μ + d - 1) =
      (∑ r ∈ Finset.range d, subSumA ε n δ μ r (j + 1)) +
        ∑ r ∈ Finset.Ico d μ, subSumA ε n δ μ r j := by
  have hmul : 1 ≤ (j + 1) * μ := Nat.mul_pos (Nat.succ_pos j) (by omega : 0 < μ)
  have hidx : (j + 1) * μ + d - 1 + 1 = (j + 1) * μ + d := by omega
  rw [alphaPoly_eq_sum_alphaBlock, hidx, sum_range_subBlock_eq hd j (alphaBlock ε n δ)]
  rfl

/-- Grouping identity (`\eqref{list1}`, `\eqref{list2}`) for
`betaPoly ε n δ ((j + 1) * μ + d - 1)` in terms of `subSumB` at levels `j + 1` and `j`. -/
theorem betaPoly_group_eq_subSumB (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) {μ d : ℕ} (hd : d < μ)
    (j : ℕ) :
    betaPoly ε n δ ((j + 1) * μ + d - 1) =
      (∑ r ∈ Finset.range d, subSumB ε n δ μ r (j + 1)) +
        ∑ r ∈ Finset.Ico d μ, subSumB ε n δ μ r j := by
  have hmul : 1 ≤ (j + 1) * μ := Nat.mul_pos (Nat.succ_pos j) (by omega : 0 < μ)
  have hidx : (j + 1) * μ + d - 1 + 1 = (j + 1) * μ + d := by omega
  rw [betaPoly_eq_sum_betaBlock, hidx, sum_range_subBlock_eq hd j (betaBlock ε n δ)]
  rfl

private theorem sum_range_succ_subBlock {μ d : ℕ} (hd : d < μ) (j : ℕ) (B : ℕ → ℂ[X]) :
    (∑ m ∈ Finset.range (j * μ + d + 1), B m) =
      (∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (j + 1), B (s * μ + r)) +
        ∑ r ∈ Finset.Ico (d + 1) μ, ∑ s ∈ Finset.range j, B (s * μ + r) := by
  have hμ : 1 ≤ μ := by omega
  let f : ℕ × ℕ → ℕ := fun p ↦ p.2 * μ + p.1
  let S₁ := Finset.range (d + 1) ×ˢ Finset.range (j + 1)
  let S₂ := Finset.Ico (d + 1) μ ×ˢ Finset.range j
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_product, Finset.mem_range] at hp1
    rw [Finset.mem_product, Finset.mem_Ico] at hp2
    omega
  have hinj : Set.InjOn f (S₁ ∪ S₂ : Finset (ℕ × ℕ)) := by
    refine residue_block_injOn _ fun p hp ↦ ?_
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_range.mp (Finset.mem_product.mp h).1).trans_le hd
    · exact (Finset.mem_Ico.mp (Finset.mem_product.mp h).1).2
  have himg : (S₁ ∪ S₂).image f = Finset.range (j * μ + d + 1) := by
    ext m
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨r, s⟩, hmem, heq⟩
      change s * μ + r = m at heq
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1
        have hsm : s * μ ≤ j * μ := Nat.mul_le_mul_right μ (Nat.lt_succ_iff.mp h1.2)
        omega
      · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h2
        have hsm : s * μ + μ ≤ j * μ := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right μ h2.2
        omega
    · intro hm
      let r := m % μ
      let s := m / μ
      have hmod : r < μ := Nat.mod_lt m hμ
      have hdiv : s * μ + r = m := Nat.div_add_mod' m μ
      refine ⟨(r, s), ?_, hdiv⟩
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range, Finset.mem_Ico, Finset.mem_range]
      by_cases hlt : r < d + 1
      · left
        refine ⟨hlt, ?_⟩
        by_contra hge
        push Not at hge
        have hle : j * μ + μ ≤ s * μ := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right μ hge
        omega
      · right
        refine ⟨⟨by omega, hmod⟩, ?_⟩
        by_contra hge
        push Not at hge
        have hle : j * μ ≤ s * μ := Nat.mul_le_mul_right μ hge
        omega
  rw [← himg, Finset.sum_image hinj, Finset.sum_union hdisj, Finset.sum_product,
    Finset.sum_product]

private theorem coeff_mul_eq_zero_of_lt_right {P Q : ℂ[X]} {L : ℕ}
    (hQ : ∀ m < L, Q.coeff m = 0) {m : ℕ} (hm : m < L) :
    (P * Q).coeff m = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hab_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  rw [hQ ab.2 (by omega), mul_zero]

private theorem coeff_pow_eq_zero_of_lt {Q : ℂ[X]} {L : ℕ}
    (hQ : ∀ m < L, Q.coeff m = 0) : ∀ t : ℕ, 1 ≤ t → ∀ m < L, (Q ^ t).coeff m = 0
  | 0, ht, _, _ => by omega
  | 1, _, m, hm => by simpa using hQ m hm
  | t + 2, _, m, hm => by
      rw [pow_succ]
      exact coeff_mul_eq_zero_of_lt_right hQ hm

private theorem coeff_pow_eq_zero_of_gt {P : ℂ[X]} {B : ℕ}
    (hP : ∀ m, B < m → P.coeff m = 0) : ∀ t : ℕ, ∀ m, t * B < m → (P ^ t).coeff m = 0
  | 0, m, hm => by
      simp only [zero_mul, pow_zero, coeff_one] at hm ⊢
      exact ite_eq_right (by omega)
  | t + 1, m, hm => by
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      by_cases ha : t * B < ab.1
      · rw [coeff_pow_eq_zero_of_gt hP t ab.1 ha, zero_mul]
      · have hgt : B < ab.2 := by
          rw [Nat.add_mul, Nat.one_mul] at hm
          omega
        rw [hP ab.2 hgt, mul_zero]

private theorem two_pow_mul_le_of_lacunary (hn : IsLacunarySeq n q) (k : ℕ) :
    ∀ s : ℕ, 2 ^ s * n k ≤ n (k + s)
  | 0 => by simp
  | s + 1 => by
      have ih := two_pow_mul_le_of_lacunary hn k s
      have hstep := hn.two_mul_le_succ (k + s)
      rw [← Nat.add_assoc]
      calc 2 ^ (s + 1) * n k = 2 * (2 ^ s * n k) := by ring
        _ ≤ 2 * n (k + s) := Nat.mul_le_mul_left 2 ih
        _ ≤ n (k + s + 1) := hstep

private theorem binomial_pythagorean_step (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ)
    {ℓ μ d : ℕ} (hℓ : 1 ≤ ℓ) (hμ_gap : ℓ < 2 ^ (μ - 1)) (hd : d < μ) (j : ℕ) :
    ((∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d (j + 1)) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) =
      (∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d j) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) +
      ∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
        subSumA ε n δ μ d j ^ r * subBlockA ε n δ μ d (j + 1) ^ (ℓ - r) *
          (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
    ((∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d (j + 1)) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) =
      (∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d j) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) +
      ∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
        subSumB ε n δ μ d j ^ r * subBlockB ε n δ μ d (j + 1) ^ (ℓ - r) *
          (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hμ_pos : 2 ≤ μ := by
    by_contra hlt
    have h0 : μ - 1 = 0 := by omega
    rw [h0, pow_zero] at hμ_gap
    omega
  let k₁ := j * μ + d
  let k₂ := (j + 1) * μ + d
  have hk₂_pos : 1 ≤ k₂ := by
    have h1 : 1 ≤ (j + 1) * μ := Nat.mul_pos (by omega : 0 < j + 1) (by omega : 0 < μ)
    dsimp [k₂]
    linarith
  let lo := n k₂ - n (k₂ - 1)
  have hgap_strict : ℓ * n k₁ < lo := by
    have hstep := hn.two_mul_le_succ (k₂ - 1)
    rw [show k₂ - 1 + 1 = k₂ by omega] at hstep
    have hlo_ge : n (k₂ - 1) ≤ lo := by omega
    have hidx_eq : k₁ + (μ - 1) = k₂ - 1 := by
      dsimp [k₁, k₂]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow : 2 ^ (μ - 1) * n k₁ ≤ n (k₂ - 1) := by
      rw [← hidx_eq]
      exact two_pow_mul_le_of_lacunary hn k₁ (μ - 1)
    have hmul : ℓ * n k₁ < 2 ^ (μ - 1) * n k₁ := Nat.mul_lt_mul_of_pos_right hμ_gap (hn.pos k₁)
    exact hmul.trans_le (hpow.trans hlo_ge)
  have hsplit_pow (u v : ℂ[X]) (hu : ∀ m, n k₁ < m → u.coeff m = 0)
      (hv : ∀ m < lo, v.coeff m = 0) :
      (∫ x : UnitAddCircle, ‖polyOnCircle (u + v) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) =
        (∫ x : UnitAddCircle, ‖polyOnCircle u x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) +
          ∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
            u ^ r * v ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    let R : ℂ[X] := ∑ r ∈ Finset.range ℓ, u ^ r * v ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])
    have hbin : (u + v) ^ ℓ = u ^ ℓ + R := by
      rw [(Commute.all u v).add_pow ℓ, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, mul_one, add_comm]
    have hdisj : Disjoint (u ^ ℓ).support R.support := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      have hm_le : m ≤ ℓ * n k₁ := by
        by_contra hgt
        push Not at hgt
        exact mem_support_iff.mp hm1 (coeff_pow_eq_zero_of_gt hu ℓ m hgt)
      have hm_ge : lo ≤ m := by
        by_contra hlt
        push Not at hlt
        refine mem_support_iff.mp hm2 ?_
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_lt : r < ℓ := Finset.mem_range.mp hr
        rw [mul_assoc, mul_comm (v ^ (ℓ - r)) (Nat.choose ℓ r : ℂ[X])]
        exact coeff_mul_eq_zero_of_lt_right
          (fun s hs ↦ coeff_mul_eq_zero_of_lt_right
            (coeff_pow_eq_zero_of_lt hv (ℓ - r) (by omega)) hs) hlt
      omega
    have hnorm_pow (P : ℂ[X]) (x : UnitAddCircle) :
        ‖polyOnCircle P x‖ ^ (2 * ℓ) = ‖polyOnCircle (P ^ ℓ) x‖ ^ 2 := by
      simp only [polyOnCircle_def, eval_pow, norm_pow, ← pow_mul, mul_comm ℓ 2]
    simp_rw [hnorm_pow]
    rw [hbin]
    exact integral_norm_sq_polyOnCircle_add_of_disjoint hdisj
  refine ⟨?_, ?_⟩
  · rw [subSumA_succ]
    refine hsplit_pow _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · rw [subSumA_def, finsetSum_coeff]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_le : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hidx_le : s * μ + d ≤ k₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right μ hs_le) d
      have hns_le : n (s * μ + d) ≤ n k₁ := hn.strictMono.monotone hidx_le
      have hnk1_pos : 1 ≤ n k₁ := hn.pos k₁
      exact coeff_alphaBlock_eq_zero_of_gt hn ε δ (s * μ + d) (by omega)
    · exact coeff_alphaBlock_eq_zero_of_lt hn ε δ hk₂_pos hm
  · rw [subSumB_succ]
    refine hsplit_pow _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · rw [subSumB_def, finsetSum_coeff]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_le : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hidx_le : s * μ + d ≤ k₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right μ hs_le) d
      have hns_le : n (s * μ + d) ≤ n k₁ := hn.strictMono.monotone hidx_le
      exact coeff_betaBlock_eq_zero_of_gt ε n δ (s * μ + d) (hns_le.trans_lt hm)
    · dsimp [lo] at hm
      exact coeff_betaBlock_eq_zero_of_lt hn ε δ hk₂_pos
        (hm.trans_le (Nat.sub_le_sub_left (Nat.sub_le _ _) _))

private theorem pow_mul_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r ℓ : ℕ}
    (hr : r ≤ ℓ) : a ^ r * b ^ (ℓ - r) ≤ a ^ ℓ + b ^ ℓ := by
  rcases le_total a b with hab | hba
  · calc a ^ r * b ^ (ℓ - r) ≤ b ^ r * b ^ (ℓ - r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab r) (pow_nonneg hb _)
      _ = b ^ (r + (ℓ - r)) := (pow_add b r (ℓ - r)).symm
      _ = b ^ ℓ := by rw [Nat.add_sub_of_le hr]
      _ ≤ a ^ ℓ + b ^ ℓ := le_add_of_nonneg_left (pow_nonneg ha ℓ)
  · calc a ^ r * b ^ (ℓ - r) ≤ a ^ r * a ^ (ℓ - r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba (ℓ - r)) (pow_nonneg ha _)
      _ = a ^ (r + (ℓ - r)) := (pow_add a r (ℓ - r)).symm
      _ = a ^ ℓ := by rw [Nat.add_sub_of_le hr]
      _ ≤ a ^ ℓ + b ^ ℓ := le_add_of_nonneg_right (pow_nonneg hb ℓ)

private theorem norm_sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ i ∈ s, f i‖ ^ m ≤ (s.card : ℝ) ^ m * ∑ i ∈ s, ‖f i‖ ^ m := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s (fun i ↦ ‖f i‖) hne
    have hsum_le : ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) * ‖f i₀‖ :=
      (norm_sum_le s f).trans ((Finset.sum_le_sum fun i hi ↦ hmax i hi).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]))
    calc ‖∑ i ∈ s, f i‖ ^ m ≤ ((s.card : ℝ) * ‖f i₀‖) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le m
      _ = (s.card : ℝ) ^ m * ‖f i₀‖ ^ m := mul_pow _ _ _
      _ ≤ (s.card : ℝ) ^ m * ∑ i ∈ s, ‖f i‖ ^ m :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ ↦ pow_nonneg (norm_nonneg _) m) hi₀) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero,
      zero_pow (by omega : m ≠ 0), Finset.sum_empty, mul_zero]

private theorem finset_sum_integrable_and_integral {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddCircle → ℝ)
    (hf : ∀ r ∈ s, Integrable (f r) AddCircle.haarAddCircle) :
    Integrable (fun x ↦ ∑ r ∈ s, f r x) AddCircle.haarAddCircle ∧
      (∫ x, ∑ r ∈ s, f r x ∂AddCircle.haarAddCircle) =
        ∑ r ∈ s, ∫ x, f r x ∂AddCircle.haarAddCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, (integral_add hfa hfs).trans (by rw [hsum])⟩

/-- **Uniform $L^{2\ell}(\mathbb{T}, m)$ bounds** (`\eqref{cop1}`, `\eqref{cop2}`) on the
sub-block sums `subSumA`, `subSumB` and full polynomials `alphaPoly`, `betaPoly` for every
`ℓ ≥ 1`, lacunary `n`, `‖ε‖ = 1`, and square-summable `δ` with `‖δ j‖ ≤ 1`. -/
theorem sup_integral_norm_pow_alphaPoly_betaPoly_le (hn : IsLacunarySeq n q) {ε : ℂ}
    (hε : ‖ε‖ = 1) {δ : ℕ → ℂ} (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2))
    (hδ_le_one : ∀ j, ‖δ j‖ ≤ 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      (∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly ε n δ k) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) ≤ M ∧
      (∫ x : UnitAddCircle, ‖polyOnCircle (betaPoly ε n δ k) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) ≤ M := by
  let μ := ℓ + 2
  have hμ_ge : 2 ≤ μ := by omega
  have hμ_gap : ℓ < 2 ^ (μ - 1) := by
    have : ℓ < 2 ^ (ℓ + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    simpa [μ] using this
  let A : ℕ → ℝ := fun j ↦ ∑ d ∈ Finset.range μ,
    ∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d j) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle
  let B : ℕ → ℝ := fun j ↦ ∑ d ∈ Finset.range μ,
    ∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d j) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle
  let S : ℕ → ℝ := fun j ↦ A j + B j
  have hA_nn : ∀ j, 0 ≤ A j := fun j ↦
    Finset.sum_nonneg fun d _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦
    Finset.sum_nonneg fun d _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hS_nn : ∀ j, 0 ≤ S j := fun j ↦ add_nonneg (hA_nn j) (hB_nn j)
  let C_bin : ℝ := (ℓ : ℝ) ^ 2 * ∑ r ∈ Finset.range ℓ, (Nat.choose ℓ r : ℝ) ^ 2
  let C_step : ℝ := 2 * (μ : ℝ) * C_bin * (1 + (μ : ℝ) ^ (2 * ℓ))
  have hC_step_nn : 0 ≤ C_step := by positivity
  have hint_poly (P : ℂ[X]) (m : ℕ) :
      Integrable (fun x : UnitAddCircle ↦ ‖polyOnCircle P x‖ ^ m) AddCircle.haarAddCircle :=
    ((continuous_polyOnCircle P).norm.pow m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hstep_ineq : ∀ j : ℕ,
      S (j + 1) ≤ S j + C_step * windowDelta μ δ (j + 1) ^ 2 * (S (j + 1) + S j) := by
    intro j
    have hΔ_nn : 0 ≤ windowDelta μ δ (j + 1) ^ 2 := sq_nonneg _
    have hrem_bound (d : ℕ) (hd : d < μ) :
        let k₂ := (j + 1) * μ + d
        (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
            subSumA ε n δ μ d j ^ r * subBlockA ε n δ μ d (j + 1) ^ (ℓ - r) *
              (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) +
          (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
            subSumB ε n δ μ d j ^ r * subBlockB ε n δ μ d (j + 1) ^ (ℓ - r) *
              (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        2 * C_bin * (1 + (μ : ℝ) ^ (2 * ℓ)) * windowDelta μ δ (j + 1) ^ 2 *
          (S (j + 1) + S j) := by
      intro k₂
      have hk₂_pos : 1 ≤ k₂ := by
        have h1 : 1 ≤ (j + 1) * μ := Nat.mul_pos (by omega : 0 < j + 1) (by omega : 0 < μ)
        dsimp [k₂]
        linarith
      obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_add_of_le' hk₂_pos
      have hd_le : d ≤ 3 * μ := by omega
      have hδ_le_Δ : ‖δ k₂‖ ^ 2 ≤ windowDelta μ δ (j + 1) ^ 2 :=
        norm_sq_le_windowDelta_sq hd_le δ
      have hsingle (U V W : ℂ[X])
          (hV_norm : ∀ x : UnitAddCircle, ‖polyOnCircle V x‖ = ‖δ k₂‖ * ‖polyOnCircle W x‖) :
          (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
            U ^ r * V ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
          C_bin * windowDelta μ δ (j + 1) ^ 2 *
            ((∫ x : UnitAddCircle, ‖polyOnCircle U x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) +
              ∫ x : UnitAddCircle, ‖polyOnCircle W x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) := by
        have hpt (x : UnitAddCircle) :
            ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
              U ^ r * V ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ≤
            C_bin * windowDelta μ δ (j + 1) ^ 2 *
              (‖polyOnCircle U x‖ ^ (2 * ℓ) + ‖polyOnCircle W x‖ ^ (2 * ℓ)) := by
          have hsum_eval :
              polyOnCircle (∑ r ∈ Finset.range ℓ,
                U ^ r * V ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])) x =
              ∑ r ∈ Finset.range ℓ,
                polyOnCircle U x ^ r * polyOnCircle V x ^ (ℓ - r) * (Nat.choose ℓ r : ℂ) := by
            simp [polyOnCircle_def, eval_finsetSum]
          rw [hsum_eval]
          have hcs : ‖∑ r ∈ Finset.range ℓ,
              polyOnCircle U x ^ r * polyOnCircle V x ^ (ℓ - r) * (Nat.choose ℓ r : ℂ)‖ ^ 2 ≤
              (ℓ : ℝ) ^ 2 * ∑ r ∈ Finset.range ℓ,
                ‖polyOnCircle U x ^ r * polyOnCircle V x ^ (ℓ - r) * (Nat.choose ℓ r : ℂ)‖ ^ 2 := by
            simpa using norm_sum_pow_le (Finset.range ℓ) (fun r ↦
              polyOnCircle U x ^ r * polyOnCircle V x ^ (ℓ - r) * (Nat.choose ℓ r : ℂ)) (by omega)
          refine hcs.trans ?_
          dsimp [C_bin]
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_lt : r < ℓ := Finset.mem_range.mp hr
          have hterm :
              ‖polyOnCircle U x ^ r * polyOnCircle V x ^ (ℓ - r) * (Nat.choose ℓ r : ℂ)‖ ^ 2 =
              (Nat.choose ℓ r : ℝ) ^ 2 *
                ((‖δ k₂‖ ^ 2) ^ (ℓ - r) *
                  ((‖polyOnCircle U x‖ ^ 2) ^ r * (‖polyOnCircle W x‖ ^ 2) ^ (ℓ - r))) := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, hV_norm x, mul_pow,
              Complex.norm_natCast]
            ring
          have hδ_pow : (‖δ k₂‖ ^ 2) ^ (ℓ - r) ≤ windowDelta μ δ (j + 1) ^ 2 := by
            have h1 : (‖δ k₂‖ ^ 2) ^ (ℓ - r) ≤ (‖δ k₂‖ ^ 2) ^ 1 :=
              pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hδ_le_one k₂))
                (by omega)
            rw [pow_one] at h1
            exact h1.trans hδ_le_Δ
          have hyoung :
              (‖polyOnCircle U x‖ ^ 2) ^ r * (‖polyOnCircle W x‖ ^ 2) ^ (ℓ - r) ≤
                ‖polyOnCircle U x‖ ^ (2 * ℓ) + ‖polyOnCircle W x‖ ^ (2 * ℓ) := by
            calc (‖polyOnCircle U x‖ ^ 2) ^ r * (‖polyOnCircle W x‖ ^ 2) ^ (ℓ - r)
                ≤ (‖polyOnCircle U x‖ ^ 2) ^ ℓ + (‖polyOnCircle W x‖ ^ 2) ^ ℓ :=
                  pow_mul_pow_le_add_pow (sq_nonneg _) (sq_nonneg _) hr_lt.le
              _ = ‖polyOnCircle U x‖ ^ (2 * ℓ) + ‖polyOnCircle W x‖ ^ (2 * ℓ) := by
                  rw [← pow_mul, ← pow_mul]
          rw [hterm]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul hδ_pow hyoung (by positivity) (sq_nonneg _)
        calc (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
                U ^ r * V ^ (ℓ - r) * (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle)
            ≤ ∫ x : UnitAddCircle, C_bin * windowDelta μ δ (j + 1) ^ 2 *
                (‖polyOnCircle U x‖ ^ (2 * ℓ) + ‖polyOnCircle W x‖ ^ (2 * ℓ))
                ∂AddCircle.haarAddCircle :=
              integral_mono (hint_poly _ 2)
                (((hint_poly U (2 * ℓ)).add (hint_poly W (2 * ℓ))).const_mul _) hpt
          _ = C_bin * windowDelta μ δ (j + 1) ^ 2 *
                ((∫ x : UnitAddCircle, ‖polyOnCircle U x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) +
                  ∫ x : UnitAddCircle, ‖polyOnCircle W x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) := by
              rw [integral_const_mul, integral_add (hint_poly U (2 * ℓ)) (hint_poly W (2 * ℓ))]
      have hgroup_bound (P : ℂ[X]) (F₁ F₀ : ℕ → ℂ[X])
          (hP_eq : P = (∑ r ∈ Finset.range d, F₁ r) + ∑ r ∈ Finset.Ico d μ, F₀ r) :
          (∫ x : UnitAddCircle, ‖polyOnCircle P x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) ≤
            (μ : ℝ) ^ (2 * ℓ) *
              ((∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ)
                  ∂AddCircle.haarAddCircle) +
                ∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)
                  ∂AddCircle.haarAddCircle) := by
        let G : ℕ → ℂ[X] := fun r ↦ if r < d then F₁ r else F₀ r
        have hP_G : P = ∑ r ∈ Finset.range μ, G r := by
          rw [hP_eq, ← Finset.sum_range_add_sum_Ico _ hd.le]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun r hr ↦ (ite_eq_left (Finset.mem_range.mp hr)).symm)
            (Finset.sum_congr rfl fun r hr ↦ by
              have hge : ¬ r < d := not_lt.mpr (Finset.mem_Ico.mp hr).1
              exact (ite_eq_right hge).symm)
        have hpt (x : UnitAddCircle) :
            ‖polyOnCircle P x‖ ^ (2 * ℓ) ≤
              (μ : ℝ) ^ (2 * ℓ) * ∑ r ∈ Finset.range μ,
                (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)) := by
          have hev : polyOnCircle P x = ∑ r ∈ Finset.range μ, polyOnCircle (G r) x := by
            simp [hP_G, polyOnCircle_def, eval_finsetSum]
          rw [hev]
          have hns := norm_sum_pow_le (Finset.range μ) (fun r ↦ polyOnCircle (G r) x)
            (m := 2 * ℓ) (by omega)
          rw [Finset.card_range] at hns
          refine hns.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity))
          dsimp [G]
          split_ifs
          · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
          · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
        obtain ⟨hint_sum, heq_sum⟩ := finset_sum_integrable_and_integral (Finset.range μ)
          (fun r x ↦ ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ))
          fun r _ ↦ (hint_poly (F₁ r) (2 * ℓ)).add (hint_poly (F₀ r) (2 * ℓ))
        have hint_rhs : Integrable (fun x : UnitAddCircle ↦ (μ : ℝ) ^ (2 * ℓ) *
            ∑ r ∈ Finset.range μ,
              (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)))
            AddCircle.haarAddCircle := hint_sum.const_mul _
        calc (∫ x : UnitAddCircle, ‖polyOnCircle P x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
            ≤ ∫ x : UnitAddCircle, (μ : ℝ) ^ (2 * ℓ) *
                ∑ r ∈ Finset.range μ,
                  (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ))
                ∂AddCircle.haarAddCircle :=
              integral_mono (hint_poly P (2 * ℓ)) hint_rhs hpt
          _ = (μ : ℝ) ^ (2 * ℓ) *
                ((∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ)
                    ∂AddCircle.haarAddCircle) +
                  ∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)
                    ∂AddCircle.haarAddCircle) := by
              rw [integral_const_mul, heq_sum]
              simp_rw [integral_add (hint_poly _ (2 * ℓ)) (hint_poly _ (2 * ℓ)),
                Finset.sum_add_distrib]
      have hA_term := hsingle (subSumA ε n δ μ d j) (subBlockA ε n δ μ d (j + 1))
        (betaPoly ε n δ (k₂ - 1)) fun x ↦ by
          change ‖polyOnCircle (alphaBlock ε n δ k₂) x‖ = _
          rw [hm₂, Nat.add_sub_cancel]
          exact norm_polyOnCircle_alphaBlock_succ hn hε δ m₂ x
      have hB_term := hsingle (subSumB ε n δ μ d j) (subBlockB ε n δ μ d (j + 1))
        (alphaPoly ε n δ (k₂ - 1)) fun x ↦ by
          change ‖polyOnCircle (betaBlock ε n δ k₂) x‖ = _
          rw [hm₂, Nat.add_sub_cancel]
          exact norm_polyOnCircle_betaBlock_succ hn ε δ m₂ x
      have hβ_bd := hgroup_bound (betaPoly ε n δ (k₂ - 1))
        (fun r ↦ subSumB ε n δ μ r (j + 1)) (fun r ↦ subSumB ε n δ μ r j)
        (betaPoly_group_eq_subSumB ε n δ hd j)
      have hα_bd := hgroup_bound (alphaPoly ε n δ (k₂ - 1))
        (fun r ↦ subSumA ε n δ μ r (j + 1)) (fun r ↦ subSumA ε n δ μ r j)
        (alphaPoly_group_eq_subSumA ε n δ hd j)
      have hIA_le : (∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d j) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) ≤ A j :=
        Finset.single_le_sum
          (f := fun r ↦ ∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ r j) x‖ ^ (2 * ℓ)
            ∂AddCircle.haarAddCircle)
          (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
          (Finset.mem_range.mpr hd)
      have hIB_le : (∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d j) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) ≤ B j :=
        Finset.single_le_sum
          (f := fun r ↦ ∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ r j) x‖ ^ (2 * ℓ)
            ∂AddCircle.haarAddCircle)
          (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
          (Finset.mem_range.mpr hd)
      have hC_bin_nn : 0 ≤ C_bin := by positivity
      have hsum_A :
          (∫ x, ‖polyOnCircle (subSumA ε n δ μ d j) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) +
            ∫ x, ‖polyOnCircle (betaPoly ε n δ (k₂ - 1)) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle ≤
          (1 + (μ : ℝ) ^ (2 * ℓ)) * (S (j + 1) + S j) := by
        have hS1 : A (j + 1) + B (j + 1) = S (j + 1) := rfl
        have hS0 : A j + B j = S j := rfl
        have hA0 := hA_nn j
        have hB0 := hB_nn j
        have hA1 := hA_nn (j + 1)
        have hB1 := hB_nn (j + 1)
        have hμ_nn : (0 : ℝ) ≤ (μ : ℝ) ^ (2 * ℓ) := by positivity
        nlinarith [hIA_le, hβ_bd]
      have hsum_B :
          (∫ x, ‖polyOnCircle (subSumB ε n δ μ d j) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) +
            ∫ x, ‖polyOnCircle (alphaPoly ε n δ (k₂ - 1)) x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle ≤
          (1 + (μ : ℝ) ^ (2 * ℓ)) * (S (j + 1) + S j) := by
        have hA0 := hA_nn j
        have hB0 := hB_nn j
        have hA1 := hA_nn (j + 1)
        have hB1 := hB_nn (j + 1)
        have hμ_nn : (0 : ℝ) ≤ (μ : ℝ) ^ (2 * ℓ) := by positivity
        nlinarith [hIB_le, hα_bd]
      have hcomb := add_le_add
        (hA_term.trans (mul_le_mul_of_nonneg_left hsum_A (mul_nonneg hC_bin_nn hΔ_nn)))
        (hB_term.trans (mul_le_mul_of_nonneg_left hsum_B (mul_nonneg hC_bin_nn hΔ_nn)))
      calc (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
              subSumA ε n δ μ d j ^ r * subBlockA ε n δ μ d (j + 1) ^ (ℓ - r) *
                (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle) +
            (∫ x : UnitAddCircle, ‖polyOnCircle (∑ r ∈ Finset.range ℓ,
              subSumB ε n δ μ d j ^ r * subBlockB ε n δ μ d (j + 1) ^ (ℓ - r) *
                (Nat.choose ℓ r : ℂ[X])) x‖ ^ 2 ∂AddCircle.haarAddCircle)
          ≤ C_bin * windowDelta μ δ (j + 1) ^ 2 * ((1 + (μ : ℝ) ^ (2 * ℓ)) * (S (j + 1) + S j)) +
              C_bin * windowDelta μ δ (j + 1) ^ 2 * ((1 + (μ : ℝ) ^ (2 * ℓ)) * (S (j + 1) + S j)) :=
            hcomb
        _ = 2 * C_bin * (1 + (μ : ℝ) ^ (2 * ℓ)) * windowDelta μ δ (j + 1) ^ 2 *
              (S (j + 1) + S j) := by ring
    have hpyth (d : ℕ) (hd : d ∈ Finset.range μ) :
        (∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d (j + 1)) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) +
        (∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d (j + 1)) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) ≤
        (∫ x : UnitAddCircle, ‖polyOnCircle (subSumA ε n δ μ d j) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) +
        (∫ x : UnitAddCircle, ‖polyOnCircle (subSumB ε n δ μ d j) x‖ ^ (2 * ℓ)
          ∂AddCircle.haarAddCircle) +
        2 * C_bin * (1 + (μ : ℝ) ^ (2 * ℓ)) * windowDelta μ δ (j + 1) ^ 2 *
          (S (j + 1) + S j) := by
      have hd_lt := Finset.mem_range.mp hd
      obtain ⟨hA_eq, hB_eq⟩ := binomial_pythagorean_step hn ε δ hℓ hμ_gap hd_lt j
      have hrb := hrem_bound d hd_lt
      linarith
    have hsum_all := Finset.sum_le_sum hpyth
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      at hsum_all
    dsimp [S, A, B, C_step] at hsum_all ⊢
    linarith
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp
    ((summable_windowDelta_sq (by omega : 1 ≤ μ) hδ_l2).tendsto_atTop_zero)
    (1 / (2 * (C_step + 1))) (by positivity)
  have hθ_le : ∀ j ≥ J₀, C_step * windowDelta μ δ (j + 1) ^ 2 ≤ 1 / 2 := by
    intro j hj
    have h := hJ₀ (j + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    have h1 : C_step * windowDelta μ δ (j + 1) ^ 2 ≤
        (C_step + 1) * (1 / (2 * (C_step + 1))) :=
      mul_le_mul (by linarith) h.le (sq_nonneg _) (by positivity)
    have h2 : (C_step + 1) * (1 / (2 * (C_step + 1))) = 1 / 2 := by
      field_simp [(by positivity : C_step + 1 ≠ 0)]
    linarith
  have hgronwall_fin (m : ℕ) : S (J₀ + m) ≤
      S J₀ * Real.exp (4 * C_step * ∑ s ∈ Finset.range m, windowDelta μ δ (J₀ + s + 1) ^ 2) := by
    have hstep_m (k : ℕ) : S (J₀ + k + 1) ≤
        S (J₀ + k) * Real.exp (4 * C_step * windowDelta μ δ (J₀ + k + 1) ^ 2) := by
      set θ := C_step * windowDelta μ δ (J₀ + k + 1) ^ 2
      have hθ0 : 0 ≤ θ := mul_nonneg hC_step_nn (sq_nonneg _)
      have hθ1 : θ ≤ 1 / 2 := hθ_le (J₀ + k) (by omega)
      have hsi := hstep_ineq (J₀ + k)
      have hS1 := hS_nn (J₀ + k + 1)
      have hS0 := hS_nn (J₀ + k)
      have hmul : (1 - θ) * S (J₀ + k + 1) ≤ (1 - θ) * ((1 + 4 * θ) * S (J₀ + k)) := by
        calc (1 - θ) * S (J₀ + k + 1) ≤ (1 + θ) * S (J₀ + k) := by nlinarith
          _ ≤ (1 - θ) * (1 + 4 * θ) * S (J₀ + k) :=
              mul_le_mul_of_nonneg_right (by nlinarith) hS0
          _ = (1 - θ) * ((1 + 4 * θ) * S (J₀ + k)) := by ring
      have h2 : S (J₀ + k + 1) ≤ (1 + 4 * θ) * S (J₀ + k) :=
        le_of_mul_le_mul_left hmul (by linarith)
      have h3 : (1 + 4 * θ) * S (J₀ + k) ≤ Real.exp (4 * θ) * S (J₀ + k) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 * θ)]) hS0
      have h4 : S (J₀ + k + 1) ≤ S (J₀ + k) * Real.exp (4 * θ) :=
        (h2.trans h3).trans_eq (mul_comm _ _)
      simpa [θ, mul_assoc] using h4
    induction m with
    | zero => simp
    | succ k ih =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
        exact (hstep_m k).trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  have hsum_Δ := summable_windowDelta_sq (by omega : 1 ≤ μ) hδ_l2
  let B_all : ℝ := (∑ r ∈ Finset.range (J₀ + 1), S r) +
    S J₀ * Real.exp (4 * C_step * ∑' r, windowDelta μ δ r ^ 2)
  have hB_all_nn : 0 ≤ B_all :=
    add_nonneg (Finset.sum_nonneg fun r _ ↦ hS_nn r) (mul_nonneg (hS_nn J₀) (Real.exp_pos _).le)
  have hS_bdd : ∀ j : ℕ, S j ≤ B_all := by
    intro j
    rcases le_or_gt j J₀ with hj | hj
    · exact (Finset.single_le_sum (fun r _ ↦ hS_nn r)
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_right
        (mul_nonneg (hS_nn J₀) (Real.exp_pos _).le))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj.le
      let emb : ℕ ↪ ℕ := ⟨fun s ↦ J₀ + s + 1, fun a b h ↦ by dsimp only at h; omega⟩
      have hsub_le : (∑ s ∈ Finset.range m, windowDelta μ δ (J₀ + s + 1) ^ 2) ≤
          ∑' r, windowDelta μ δ r ^ 2 := by
        have hmap_eq : (∑ s ∈ Finset.range m, windowDelta μ δ (J₀ + s + 1) ^ 2) =
            ∑ r ∈ (Finset.range m).map emb, windowDelta μ δ r ^ 2 := by
          rw [Finset.sum_map]
          rfl
        rw [hmap_eq]
        exact hsum_Δ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hexp_le :
          Real.exp (4 * C_step * ∑ s ∈ Finset.range m, windowDelta μ δ (J₀ + s + 1) ^ 2) ≤
            Real.exp (4 * C_step * ∑' r, windowDelta μ δ r ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub_le (by positivity))
      exact ((hgronwall_fin m).trans (mul_le_mul_of_nonneg_left hexp_le (hS_nn J₀))).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun r _ ↦ hS_nn r))
  refine ⟨2 * (μ : ℝ) ^ (2 * ℓ) * B_all, by positivity, fun k ↦ ?_⟩
  let J := k / μ
  let d := k % μ
  have hd : d < μ := Nat.mod_lt k (by omega)
  have hk_eq : J * μ + d = k := Nat.div_add_mod' k μ
  have hpoly_bound (P : ℂ[X]) (F₁ F₀ : ℕ → ℂ[X])
      (hP_eq : P = (∑ r ∈ Finset.range (d + 1), F₁ r) + ∑ r ∈ Finset.Ico (d + 1) μ, F₀ r)
      (hF₁_le : (∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) ≤ B_all)
      (hF₀_le : (∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)
        ∂AddCircle.haarAddCircle) ≤ B_all) :
      (∫ x : UnitAddCircle, ‖polyOnCircle P x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) ≤
        2 * (μ : ℝ) ^ (2 * ℓ) * B_all := by
    let G : ℕ → ℂ[X] := fun r ↦ if r < d + 1 then F₁ r else F₀ r
    have hP_G : P = ∑ r ∈ Finset.range μ, G r := by
      rw [hP_eq, ← Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ μ)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun r hr ↦ (ite_eq_left (Finset.mem_range.mp hr)).symm)
        (Finset.sum_congr rfl fun r hr ↦
          (ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hr).1)).symm)
    have hpt (x : UnitAddCircle) :
        ‖polyOnCircle P x‖ ^ (2 * ℓ) ≤
          (μ : ℝ) ^ (2 * ℓ) * ∑ r ∈ Finset.range μ,
            (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)) := by
      have hev : polyOnCircle P x = ∑ r ∈ Finset.range μ, polyOnCircle (G r) x := by
        simp [hP_G, polyOnCircle_def, eval_finsetSum]
      rw [hev]
      have hns := norm_sum_pow_le (Finset.range μ) (fun r ↦ polyOnCircle (G r) x)
        (m := 2 * ℓ) (by omega)
      rw [Finset.card_range] at hns
      refine hns.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity))
      dsimp [G]
      split_ifs
      · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
      · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    obtain ⟨hint_sum, heq_sum⟩ := finset_sum_integrable_and_integral (Finset.range μ)
      (fun r x ↦ ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ))
      fun r _ ↦ (hint_poly (F₁ r) (2 * ℓ)).add (hint_poly (F₀ r) (2 * ℓ))
    have hint_rhs : Integrable (fun x : UnitAddCircle ↦ (μ : ℝ) ^ (2 * ℓ) *
        ∑ r ∈ Finset.range μ,
          (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)))
        AddCircle.haarAddCircle := hint_sum.const_mul _
    calc (∫ x : UnitAddCircle, ‖polyOnCircle P x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
        ≤ ∫ x : UnitAddCircle, (μ : ℝ) ^ (2 * ℓ) *
            ∑ r ∈ Finset.range μ,
              (‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ) + ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ))
            ∂AddCircle.haarAddCircle :=
          integral_mono (hint_poly P (2 * ℓ)) hint_rhs hpt
      _ = (μ : ℝ) ^ (2 * ℓ) *
            ((∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₁ r) x‖ ^ (2 * ℓ)
                ∂AddCircle.haarAddCircle) +
              ∑ r ∈ Finset.range μ, ∫ x : UnitAddCircle, ‖polyOnCircle (F₀ r) x‖ ^ (2 * ℓ)
                ∂AddCircle.haarAddCircle) := by
          rw [integral_const_mul, heq_sum]
          simp_rw [integral_add (hint_poly _ (2 * ℓ)) (hint_poly _ (2 * ℓ)),
            Finset.sum_add_distrib]
      _ ≤ (μ : ℝ) ^ (2 * ℓ) * (B_all + B_all) :=
          mul_le_mul_of_nonneg_left (add_le_add hF₁_le hF₀_le) (by positivity)
      _ = 2 * (μ : ℝ) ^ (2 * ℓ) * B_all := by ring
  rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
  · refine ⟨?_, ?_⟩
    · refine hpoly_bound (alphaPoly ε n δ k)
        (fun r ↦ subSumA ε n δ μ r 0) (fun _ ↦ 0) ?_
        ((le_add_of_nonneg_right (hB_nn 0)).trans (hS_bdd 0))
        (by simpa [polyOnCircle_def, zero_pow (by omega : 2 * ℓ ≠ 0)] using hB_all_nn)
      have hk_d : k = d := by rw [← hk_eq, hJ0, zero_mul, zero_add]
      rw [alphaPoly_eq_sum_alphaBlock, hk_d]
      simp only [Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [subSumA_def, subBlockA_def]
    · refine hpoly_bound (betaPoly ε n δ k)
        (fun r ↦ subSumB ε n δ μ r 0) (fun _ ↦ 0) ?_
        ((le_add_of_nonneg_left (hA_nn 0)).trans (hS_bdd 0))
        (by simpa [polyOnCircle_def, zero_pow (by omega : 2 * ℓ ≠ 0)] using hB_all_nn)
      have hk_d : k = d := by rw [← hk_eq, hJ0, zero_mul, zero_add]
      rw [betaPoly_eq_sum_betaBlock, hk_d]
      simp only [Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [subSumB_def, subBlockB_def]
  · have hJ_sub : (J - 1) + 1 = J := by omega
    refine ⟨?_, ?_⟩
    · refine hpoly_bound (alphaPoly ε n δ k)
        (fun r ↦ subSumA ε n δ μ r J) (fun r ↦ subSumA ε n δ μ r (J - 1)) ?_
        ((le_add_of_nonneg_right (hB_nn J)).trans (hS_bdd J))
        ((le_add_of_nonneg_right (hB_nn (J - 1))).trans (hS_bdd (J - 1)))
      rw [alphaPoly_eq_sum_alphaBlock, ← hk_eq, sum_range_succ_subBlock hd J (alphaBlock ε n δ)]
      simp only [subSumA_def, subBlockA_def, hJ_sub]
    · refine hpoly_bound (betaPoly ε n δ k)
        (fun r ↦ subSumB ε n δ μ r J) (fun r ↦ subSumB ε n δ μ r (J - 1)) ?_
        ((le_add_of_nonneg_left (hA_nn J)).trans (hS_bdd J))
        ((le_add_of_nonneg_left (hA_nn (J - 1))).trans (hS_bdd (J - 1)))
      rw [betaPoly_eq_sum_betaBlock, ← hk_eq, sum_range_succ_subBlock hd J (betaBlock ε n δ)]
      simp only [subSumB_def, subBlockB_def, hJ_sub]

end Papers.arxiv_2606_06661
