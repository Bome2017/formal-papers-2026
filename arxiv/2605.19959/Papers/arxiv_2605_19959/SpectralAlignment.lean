module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2605_19959.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Spectral Expansion of Positive Trace-Class Operators and Finite-Prefix Alignment

This module establishes the spectral decomposition, unitary/Hilbert–Schmidt perturbation lemmas,
and finite-prefix $\mathcal{SO}(\mathrm{fin})$ alignment prerequisites for Section 5
(`neurips_sections/theory2.tex`, `\label{sec:variational}`) and Appendix B.1
(`appendix/diagonalization-theory.tex`, `\label{appx:diagonalization-theory}`) of Kamkari,
Nabizadeh, and Solomon (`arXiv:2605.19959v1`).

## Main declarations

- `Papers.«arxiv-2605.19959».isCompactOperator_of_mem_traceClass`: compactness of trace-class `A`.
- `Papers.«arxiv-2605.19959».exists_spectral_expansion_of_psd_traceClass`: countable antitone
  non-negative spectral decomposition of positive trace-class `A` (`A.IsPositive`), with
  `∑' k, lam k = A.operatorTrace` and `lam k = A.singularValue k`.
- `Papers.«arxiv-2605.19959».exists_antitone_hilbertBasis_eigenvectors_of_psd_traceClass`:
  complete `ψ : HilbertBasis ℕ ℝ H` ordered by `A.singularValue` when `ker A = ⊥` or
  `FiniteDimensional ℝ (range A)`.
- `Papers.«arxiv-2605.19959».norm_of_mem_unitary`,
  `Papers.«arxiv-2605.19959».hilbertBasis_of_mem_unitary`,
  `Papers.«arxiv-2605.19959».isHilbertSchmidt_exp_sub_one`: unitary basis transport and
  Hilbert–Schmidt perturbation `exp K - 1`.
- `Papers.«arxiv-2605.19959».exp_smul_rankTwoSkewOp_left`,
  `Papers.«arxiv-2605.19959».exp_smul_rankTwoSkewOp_right`,
  `Papers.«arxiv-2605.19959».exp_apply_eq_self_of_apply_eq_zero`,
  `Papers.«arxiv-2605.19959».exists_mem_soFin_apply_hilbertBasis_eq`: planar rotations and
  finite-prefix alignment in `soFin H ⊆ soHS H`.

## Source correspondence

- `appendix/diagonalization-theory.tex` (`\label{appx:diagonalization-theory}`, lines 5–15):
  `isCompactOperator_of_mem_traceClass`, `exists_spectral_expansion_of_psd_traceClass`,
  `exists_antitone_hilbertBasis_eigenvectors_of_psd_traceClass`,
  `exists_mem_soFin_apply_hilbertBasis_eq`.
-/

public section

open Filter Finset Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_19959

section SpectralExpansion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every trace-class endomorphism `A : H →L[ℝ] H` is a compact operator. -/
theorem isCompactOperator_of_mem_traceClass {A : H →L[ℝ] H}
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    IsCompactOperator A := by
  have hnuc : A ∈ TauCeti.nuclearOperators ℝ H H :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hA_tr
  exact A.isCompactOperator_of_nuclearENorm_ne_top
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp hnuc).ne

/-- Every operator in `unitary (H →L[ℝ] H)` preserves vector norms. -/
theorem norm_of_mem_unitary {Q : H →L[ℝ] H} (hQ : Q ∈ unitary (H →L[ℝ] H)) (x : H) :
    ‖Q x‖ = ‖x‖ := by
  have hstar_mul := (Unitary.mem_iff.mp hQ).1; rw [ContinuousLinearMap.star_eq_adjoint] at hstar_mul
  have h : ⟪Q x, Q x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, hstar_mul]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (Q x), norm_nonneg x]

/-- Applying a unitary operator `Q ∈ unitary (H →L[ℝ] H)` to `φ : HilbertBasis ℕ ℝ H` yields a
Hilbert basis `ψ : HilbertBasis ℕ ℝ H` with `ψ i = Q (φ i)`. -/
theorem hilbertBasis_of_mem_unitary (φ : HilbertBasis ℕ ℝ H) {Q : H →L[ℝ] H}
    (hQ : Q ∈ unitary (H →L[ℝ] H)) : ∃ ψ : HilbertBasis ℕ ℝ H, ∀ i, ψ i = Q (φ i) := by
  rcases Unitary.mem_iff.mp hQ with ⟨hstar_mul, hmul_star⟩
  rw [ContinuousLinearMap.star_eq_adjoint] at hstar_mul hmul_star
  let Qiso : H ≃ₗᵢ[ℝ] H :=
    { toFun := Q, invFun := ContinuousLinearMap.adjoint Q
      left_inv := fun x ↦ by
        simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℝ] H ↦ T x) hstar_mul
      right_inv := fun x ↦ by
        simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℝ] H ↦ T x) hmul_star
      map_add' := map_add Q, map_smul' := map_smul Q, norm_map' := norm_of_mem_unitary hQ }
  let ψ : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (Qiso.symm.trans φ.repr)
  refine ⟨ψ, fun i ↦ ?_⟩; rw [← ψ.repr_symm_single i]
  change Q (φ.repr.symm (lp.single 2 i (1 : ℝ))) = Q (φ i); rw [φ.repr_symm_single]

/-- If `K : H →L[ℝ] H` is Hilbert–Schmidt, then `NormedSpace.exp K - 1` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_exp_sub_one {K : H →L[ℝ] H} (hK : K.IsHilbertSchmidt) :
    (NormedSpace.exp K - 1).IsHilbertSchmidt := by
  let g : ℕ → H →L[ℝ] H := fun n ↦ ((n.factorial : ℝ)⁻¹) • K ^ n
  have hg : HasSum g ((NormedSpace.exp K - 1) + ∑ i ∈ range 1, g i) := by
    have h0 : HasSum g (NormedSpace.exp K) := by
      rw [congrFun (NormedSpace.exp_eq_tsum ℝ) K]; exact (NormedSpace.expSeries_summable' K).hasSum
    simpa [g] using h0
  have hshift : HasSum (fun m : ℕ ↦ (((m + 1).factorial : ℝ)⁻¹) • K ^ (m + 1))
      (NormedSpace.exp K - 1) := (hasSum_nat_add_iff (f := g) 1).mpr hg
  have hpow_le (m : ℕ) : ‖K ^ m‖ ≤ ‖K‖ ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [pow_succ', pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg K))
  let f : ℕ → H →L[ℝ] H := fun m ↦ (((m + 1).factorial : ℝ)⁻¹) • K ^ m
  have hf_sum : Summable f :=
    .of_norm_bounded (g := fun m : ℕ ↦ ‖K‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖K‖) fun m ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr m.factorial_pos)
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))))
        (hpow_le m) (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  let R : H →L[ℝ] H := ∑' m : ℕ, f m
  have hmul₀ : HasSum (fun m : ℕ ↦ K * f m) (K * R) :=
    hf_sum.hasSum.mapL (ContinuousLinearMap.mul ℝ (H →L[ℝ] H) K)
  have hmul : HasSum (fun m : ℕ ↦ (((m + 1).factorial : ℝ)⁻¹) • K ^ (m + 1)) (K ∘L R) :=
    hmul₀.congr_fun fun m ↦ by dsimp only [f]; rw [mul_smul_comm, ← pow_succ']
  rw [hshift.unique hmul]; exact hK.comp_right R

omit [CompleteSpace H] in
private lemma not_finiteDimensional_of_hilbertBasis_nat (φ : HilbertBasis ℕ ℝ H) :
    ¬ FiniteDimensional ℝ H := fun _ ↦ by
  have hle := (φ.orthonormal.comp (Fin.val : Fin (Module.finrank ℝ H + 1) → ℕ)
    Fin.val_injective).linearIndependent.fintype_card_le_finrank
  simp at hle

omit [CompleteSpace H] in
private lemma infinite_of_hilbertBasis {ι : Type*} (φ : HilbertBasis ℕ ℝ H)
    (b : HilbertBasis ι ℝ H) : Infinite ι := by
  by_contra hnot; rw [not_infinite_iff_finite] at hnot; cases nonempty_fintype ι
  exact not_finiteDimensional_of_hilbertBasis_nat φ
    (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

omit [CompleteSpace H] in
private lemma countable_of_hilbertBasis {ι : Type*} (φ : HilbertBasis ℕ ℝ H)
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion fun n : ℕ ↦
    (b.hasSum_inner_mul_inner (φ n) (φ n)).summable.countable_support).mono fun i _ ↦ ?_
  rw [Set.mem_iUnion]; by_contra hzero; push Not at hzero
  have hrepr : φ.repr (b i) = 0 := by
    ext n; simp only [φ.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
    have h0 : ⟪φ n, b i⟫_ℝ * ⟪b i, φ n⟫_ℝ = 0 := Function.notMem_support.mp (hzero n)
    nlinarith [real_inner_comm (b i) (φ n)]
  exact b.orthonormal.ne_zero i (φ.repr.injective (by simp [hrepr]))

private lemma exists_max_of_pos_tendsto_cofinite {α : Type*} [Nonempty α] {r : α → ℝ}
    (hpos : ∀ a, 0 < r a) (hr : Tendsto r cofinite (𝓝 0)) : ∃ m : α, ∀ a : α, r a ≤ r m := by
  classical
  let a₀ : α := Classical.arbitrary α
  have hfin : {a : α | r a₀ ≤ r a}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos a₀)
  have ha₀ : a₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r a₀))
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image hfin.toFinset r ⟨a₀, ha₀⟩
  exact ⟨m, fun a ↦ if ha : a ∈ hfin.toFinset then hm a ha
    else (not_le.1 fun hle ↦ ha (hfin.mem_toFinset.2 hle)).le.trans (hm a₀ ha₀)⟩

private lemma exists_equiv_nat_antitone_of_pos {α : Type*} [Infinite α] {r : α → ℝ}
    (hpos : ∀ a, 0 < r a) (hr : Tendsto r cofinite (𝓝 0)) : ∃ e : ℕ ≃ α, Antitone (r ∘ e) := by
  classical
  have hmax (s : Finset α) : ∃ m : {a : α // a ∉ s}, ∀ j : {a : α // a ∉ s}, r j ≤ r m := by
    obtain ⟨x, hx⟩ := s.finite_toSet.infinite_compl.nonempty
    have : Nonempty {a : α // a ∉ s} := ⟨⟨x, hx⟩⟩
    exact exists_max_of_pos_tendsto_cofinite (fun j ↦ hpos j.1)
      (hr.comp Subtype.val_injective.tendsto_cofinite)
  choose pick hpick using hmax
  let step : ∀ n : ℕ, Fin n → α :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (pick (Finset.univ.image prev)).1
  let f : ℕ → α := fun n ↦ (pick (Finset.univ.image (step n))).1
  have hstep (n : ℕ) (k : Fin n) : step n k = f k.1 := by
    induction n with
    | zero => exact Fin.elim0 k
    | succ n ih =>
      change Fin.snoc (α := fun _ ↦ α) (step n) (f n) k = f k.1
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) k
      rw [Fin.snoc_castSucc, ih j]; rfl
  have hf_notMem (n : ℕ) : f n ∉ Finset.univ.image (step n) := (pick (Finset.univ.image (step n))).2
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact (hf_notMem b (hab ▸ Finset.mem_image.2 ⟨⟨a, hlt⟩, mem_univ _, hstep b ⟨a, hlt⟩⟩)).elim
    · rfl
    · exact (hf_notMem a (hab.symm ▸ mem_image.2 ⟨⟨b, hlt⟩, mem_univ _, hstep a ⟨b, hlt⟩⟩)).elim
  have hf_max (n : ℕ) (a : α) (ha : ∀ k < n, a ≠ f k) : r a ≤ r (f n) :=
    hpick (Finset.univ.image (step n)) ⟨a, fun hmem ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem; exact ha k.1 k.2 (hstep n k)⟩
  have hf_anti : Antitone (r ∘ f) := antitone_nat_of_succ_le fun n ↦
    hf_max n (f (n + 1)) fun k hk h_eq ↦ (Nat.ne_of_gt (Nat.lt_succ_of_lt hk)) (hf_inj h_eq)
  have hf_surj : Function.Surjective f := fun a ↦ by
    by_contra hnot
    have hfin : {j : α | r a ≤ r j}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos a)
    exact Set.infinite_range_of_injective hf_inj <|
      hfin.subset (by rintro _ ⟨n, rfl⟩; exact hf_max n a fun k _ hk ↦ hnot ⟨k, hk.symm⟩)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

private lemma exists_nat_embedding_antitone {ι : Type*} [Infinite ι] [Countable ι] {nu : ι → ℝ}
    (hnu₀ : ∀ i, 0 ≤ nu i) (hnu_null : Tendsto nu cofinite (𝓝 0)) :
    ∃ idx : ℕ ↪ ι, Antitone (nu ∘ idx) ∧ (∀ i : ι, 0 < nu i → i ∈ Set.range idx) ∧
      ((Finite {i : ι | 0 < nu i} ∨ ∀ i, 0 < nu i) → Function.Surjective idx) := by
  classical
  set P : Set ι := {i : ι | 0 < nu i}
  by_cases hfin : Finite P
  · cases nonempty_fintype P
    have : Infinite {i : ι // i ∉ P} := (Set.toFinite P).infinite_compl.to_subtype
    let r := Fintype.card P
    let e0 : Fin r ≃ P := (Fintype.equivFin P).symm
    let σ₀ : Fin r ≃ P := (Tuple.sortDesc fun m : Fin r ↦ nu (e0 m).1).trans e0
    have hσ₀_anti : Antitone (fun m : Fin r ↦ nu (σ₀ m).1) :=
      Tuple.antitone_sortDesc fun m : Fin r ↦ nu (e0 m).1
    let τ : ℕ ≃ {i : ι // i ∉ P} := Classical.choice nonempty_equiv_of_countable
    let f : ℕ → ι := fun k ↦ if hk : k < r then (σ₀ ⟨k, hk⟩).1 else (τ (k - r)).1
    have hf_zero {k : ℕ} (hk : ¬ k < r) : nu (f k) = 0 := by
      simp only [f, dite_eq_right hk]; exact le_antisymm (not_lt.1 (τ (k - r)).2) (hnu₀ _)
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      by_cases ha : a < r <;> by_cases hb : b < r
      · simp only [f, dite_eq_left ha, dite_eq_left hb] at hab
        exact Fin.mk.inj (σ₀.injective (Subtype.ext hab))
      · have hP : f a ∈ P := by simp only [f, dite_eq_left ha]; exact (σ₀ ⟨a, ha⟩).2
        have hnP : f b ∉ P := by simp only [f, dite_eq_right hb]; exact (τ (b - r)).2
        exact (hnP (hab ▸ hP)).elim
      · have hP : f b ∈ P := by simp only [f, dite_eq_left hb]; exact (σ₀ ⟨b, hb⟩).2
        have hnP : f a ∉ P := by simp only [f, dite_eq_right ha]; exact (τ (a - r)).2
        exact (hnP (hab.symm ▸ hP)).elim
      · simp only [f, dite_eq_right ha, dite_eq_right hb] at hab
        have hsub := τ.injective (Subtype.ext hab); omega
    have hf_surj : Function.Surjective f := fun i ↦ by
      by_cases hi : i ∈ P
      · obtain ⟨m, hm⟩ := σ₀.surjective ⟨i, hi⟩
        exact ⟨m.1, by simp only [f, dite_eq_left m.2]; exact congrArg Subtype.val hm⟩
      · refine ⟨τ.symm ⟨i, hi⟩ + r, ?_⟩
        have hnr : ¬ τ.symm ⟨i, hi⟩ + r < r := by omega
        change f (τ.symm ⟨i, hi⟩ + r) = i; simp only [f, dite_eq_right hnr, Nat.add_sub_cancel]
        exact congrArg Subtype.val (τ.apply_symm_apply ⟨i, hi⟩)
    refine ⟨⟨f, hf_inj⟩, fun a b hab ↦ ?_, fun i _ ↦ hf_surj i, fun _ ↦ hf_surj⟩
    change nu (f b) ≤ nu (f a)
    by_cases hb : b < r
    · have ha : a < r := lt_of_le_of_lt hab hb
      simp only [f, dite_eq_left ha, dite_eq_left hb]; exact hσ₀_anti hab
    · rw [hf_zero hb]; exact hnu₀ (f a)
  · have : Infinite P := not_finite_iff_infinite.1 hfin
    obtain ⟨σ, hσ_anti⟩ := exists_equiv_nat_antitone_of_pos (fun j : P ↦ j.2)
      (hnu_null.comp Subtype.val_injective.tendsto_cofinite)
    have hpos_r : ∀ i : ι, 0 < nu i → i ∈ Set.range (σ.toEmbedding.trans (.subtype _)) :=
      fun i hi ↦ ⟨σ.symm ⟨i, hi⟩, congrArg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)⟩
    exact ⟨σ.toEmbedding.trans (.subtype _), hσ_anti, hpos_r,
      fun h ↦ h.elim (fun hf ↦ (hfin hf).elim) fun hall i ↦ hpos_r i (hall i)⟩

omit [CompleteSpace H] in
private lemma singularValue_eq_of_antitone_eig {s : Type*} (b : HilbertBasis s ℝ H)
    {A : H →L[ℝ] H} {nu : s → ℝ} (hb_eig : ∀ i, A (b i) = nu i • b i) (hnu₀ : ∀ i, 0 ≤ nu i)
    (hnu_sum : Summable nu) (idx : ℕ ↪ s) (hanti : Antitone (nu ∘ idx))
    (hpos_range : ∀ i : s, 0 < nu i → i ∈ Set.range idx) (k : ℕ) :
    nu (idx k) = (A.singularValue k : ℝ) := by
  have hpair : Pairwise fun i j : s ↦ ⟪A (b i), A (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [hb_eig i, hb_eig j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]; simp
  rw [b.singularValue_eq_decreasingRearrangement hpair k, show (fun i : s ↦ ‖A (b i)‖) = nu from
    funext fun i ↦ by
      rw [hb_eig i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnu₀ i), b.orthonormal.1 i,
        mul_one]]
  have hbdd : BddAbove (Set.range nu) := hnu_sum.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  refine le_antisymm
    (TauCeti.le_decreasingRearrangement hbdd (s := (range (k + 1)).map idx) (by simp) fun i hi ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hi; exact hanti (Nat.lt_succ_iff.1 (mem_range.1 hm)))
    (TauCeti.decreasingRearrangement_le_of_card_le (hnu₀ (idx k)) (s := (range k).map idx)
      (by simp) fun i hi ↦ ?_)
  rcases (hnu₀ i).eq_or_lt with hi0 | hipos
  · rw [← hi0]; exact hnu₀ (idx k)
  · obtain ⟨m, rfl⟩ := hpos_range i hipos
    exact hanti (not_lt.1 fun hlt ↦ hi (Finset.mem_map.2 ⟨m, mem_range.2 hlt, rfl⟩))

private lemma exists_indexed_hilbertBasis_of_psd_traceClass (φ : HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H}
    (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (nu : s → ℝ) (idx : ℕ ↪ s),
      (∀ i, A (b i) = nu i • b i) ∧ (∀ i, 0 ≤ nu i) ∧ Summable nu ∧
      (∑' i : s, nu i) = A.operatorTrace ∧ Antitone (nu ∘ idx) ∧
      (∀ i : s, 0 < nu i → i ∈ Set.range idx) ∧
      ((Finite {i : s | 0 < nu i} ∨ ∀ i, 0 < nu i) → Function.Surjective idx) ∧
      (∀ k, nu (idx k) = (A.singularValue k : ℝ)) := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_of_mem_traceClass hA_tr) hA_pos.inner_left_eq_inner_right
  have hb_eig (i : s) : A (b i) = nu i • b i := hb_coe ▸ (hev i).apply_eq_smul
  have hb_inner (i : s) : ⟪b i, A (b i)⟫_ℝ = nu i := by
    rw [hb_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hnu₀ (i : s) : 0 ≤ nu i := hb_inner i ▸ hA_pos.inner_nonneg_right (b i)
  have hnu_sum : Summable nu :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hA_tr b).congr fun i ↦ by
      rw [hb_inner i, Real.norm_eq_abs, abs_of_nonneg (hnu₀ i)]
  have hnu_tr : (∑' i : s, nu i) = A.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hA_tr b]
    exact tsum_congr fun i ↦ (hb_inner i).symm
  have : Infinite s := infinite_of_hilbertBasis φ b
  have : Countable s := countable_of_hilbertBasis φ b
  obtain ⟨idx, hanti, hpos_range, hsurj_of⟩ :=
    exists_nat_embedding_antitone hnu₀ hnu_sum.tendsto_cofinite_zero
  exact ⟨s, b, nu, idx, hb_eig, hnu₀, hnu_sum, hnu_tr, hanti, hpos_range, hsurj_of,
    singularValue_eq_of_antitone_eig b hb_eig hnu₀ hnu_sum idx hanti hpos_range⟩

/-- **Complete spectral expansion of positive trace-class operators.**
For any positive semidefinite (`A.IsPositive`), trace-class operator `A : H →L[ℝ] H` on a Hilbert
space equipped with a countable orthonormal basis `φ : HilbertBasis ℕ ℝ H`, there exist an
orthonormal sequence `e : ℕ → H` and an antitone non-negative eigenvalue sequence `lam : ℕ → ℝ`
such that `A (e k) = lam k • e k`, `A x = ∑' k, (lam k * ⟪e k, x⟫_ℝ) • e k`, `Summable lam`,
`∑' k, lam k = A.operatorTrace`, and `lam k = A.singularValue k`. -/
theorem exists_spectral_expansion_of_psd_traceClass (φ : HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H}
    (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ∃ (e : ℕ → H) (lam : ℕ → ℝ),
      Orthonormal ℝ e ∧ Antitone lam ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, A (e k) = lam k • e k) ∧
      (∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x)) ∧
      (∀ x, A x = ∑' k, (lam k * ⟪e k, x⟫_ℝ) • e k) ∧
      Summable lam ∧ (∑' k, lam k) = A.operatorTrace ∧ (∀ k, lam k = A.singularValue k) := by
  obtain ⟨s, b, nu, idx, hb_eig, hnu₀, hnu_sum, hnu_tr, hanti, hpos_range, -, hsing⟩ :=
    exists_indexed_hilbertBasis_of_psd_traceClass φ hA_pos hA_tr
  let e : ℕ → H := fun k ↦ b (idx k)
  let lam : ℕ → ℝ := fun k ↦ nu (idx k)
  let e_range : ℕ ≃ Set.range idx := Equiv.ofInjective idx idx.injective
  have hsupp_nu : Function.support nu ⊆ Set.range idx := fun i hi ↦
    hpos_range i ((hnu₀ i).lt_of_ne' (Function.mem_support.1 hi))
  have hhasSum_lam : HasSum lam A.operatorTrace := by
    have h1 : HasSum nu A.operatorTrace := hnu_tr ▸ hnu_sum.hasSum
    rwa [← hasSum_subtype_iff_of_support_subset hsupp_nu, ← e_range.hasSum_iff] at h1
  have hhasSum_x (x : H) : HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x) := by
    have h0 : HasSum (fun i : s ↦ (nu i * ⟪b i, x⟫_ℝ) • b i) (A x) :=
      (A.hasSum_smul_repr_of_apply_eq_smul b nu hb_eig x).congr_fun fun i ↦ by
        rw [b.repr_apply_apply, smul_smul]
    have hsupp_x : Function.support (fun i : s ↦ (nu i * ⟪b i, x⟫_ℝ) • b i) ⊆ Set.range idx :=
      fun i hi ↦ hsupp_nu (Function.mem_support.2 fun h0_nu ↦ hi (by simp [h0_nu]))
    rwa [← hasSum_subtype_iff_of_support_subset hsupp_x, ← e_range.hasSum_iff] at h0
  exact ⟨e, lam, b.orthonormal.comp idx idx.injective, hanti, fun k ↦ hnu₀ (idx k),
    fun k ↦ hb_eig (idx k), hhasSum_x, fun x ↦ (hhasSum_x x).tsum_eq.symm,
    hhasSum_lam.summable, hhasSum_lam.tsum_eq, hsing⟩

/-- **Complete antitone orthonormal eigenbasis for injective or finite-rank positive trace-class
operators.** When `LinearMap.ker (A : H →ₗ[ℝ] H) = ⊥` or `LinearMap.range (A : H →ₗ[ℝ] H)` is
finite-dimensional, `A` admits a complete `ψ : HilbertBasis ℕ ℝ H` satisfying
`A (ψ k) = (A.singularValue k : ℝ) • ψ k` for every `k : ℕ`. -/
theorem exists_antitone_hilbertBasis_eigenvectors_of_psd_traceClass
    (φ : HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H} (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hA_ker_or_fin : LinearMap.ker (A : H →ₗ[ℝ] H) = ⊥ ∨
      FiniteDimensional ℝ (LinearMap.range (A : H →ₗ[ℝ] H))) :
    ∃ ψ : HilbertBasis ℕ ℝ H, ∀ k : ℕ, A (ψ k) = (A.singularValue k : ℝ) • ψ k := by
  obtain ⟨s, b, nu, idx, hb_eig, hnu₀, -, -, -, -, hsurj_of, hsing⟩ :=
    exists_indexed_hilbertBasis_of_psd_traceClass φ hA_pos hA_tr
  have hsurj : Function.Surjective idx := hsurj_of <| hA_ker_or_fin.elim
    (fun hker ↦ Or.inr fun i ↦ (hnu₀ i).lt_of_ne' fun h0 ↦ b.orthonormal.ne_zero i <|
      (Submodule.mem_bot ℝ).mp <| hker ▸ LinearMap.mem_ker.mpr
        (by change A (b i) = 0; rw [hb_eig i, h0, zero_smul]))
    fun hfin_r ↦ Or.inl <| by
      by_contra hnot
      have : Infinite {i : s | 0 < nu i} := not_finite_iff_infinite.mp hnot
      let R := LinearMap.range (A : H →ₗ[ℝ] H)
      let g : {i : s | 0 < nu i} → R := fun j ↦ ⟨b j.1, (nu j.1)⁻¹ • b j.1, by
        change A ((nu j.1)⁻¹ • b j.1) = b j.1
        rw [map_smul, hb_eig j.1, smul_smul, inv_mul_cancel₀ j.2.ne', one_smul]⟩
      have hg : Orthonormal ℝ g :=
        R.subtypeₗᵢ.orthonormal_comp_iff.mp (b.orthonormal.comp Subtype.val Subtype.val_injective)
      let emb : Fin (Module.finrank ℝ R + 1) ↪ {i : s | 0 < nu i} :=
        (Function.Embedding.mk Fin.val Fin.val_injective).trans
          (Infinite.natEmbedding {i : s | 0 < nu i})
      have hle := (hg.comp emb emb.injective).linearIndependent.fintype_card_le_finrank
      simp at hle
  have hrange : Set.range (b ∘ idx) = Set.range b := by
    ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨idx k, hk⟩, fun ⟨i, hi⟩ ↦ by
      obtain ⟨k, rfl⟩ := hsurj i; exact ⟨k, hi⟩⟩
  let ψ : HilbertBasis ℕ ℝ H := HilbertBasis.mk (b.orthonormal.comp idx idx.injective)
    (by rw [hrange, b.dense_span])
  exact ⟨ψ, fun k ↦ by
    rw [congrFun (HilbertBasis.coe_mk _ _) k, Function.comp_apply, hb_eig (idx k), ← hsing k]⟩

end SpectralExpansion

section FinitePrefixRotations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def planarRotOp (u₁ u₂ : H) (t : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H +
    (Real.cos t - 1) • (InnerProductSpace.rankOne ℝ u₁ u₁ + InnerProductSpace.rankOne ℝ u₂ u₂) +
    Real.sin t • rankTwoSkewOp u₂ u₁

private lemma exp_smul_rankTwoSkewOp {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (horth : ⟪u₁, u₂⟫_ℝ = 0) (t : ℝ) :
    NormedSpace.exp (t • rankTwoSkewOp u₂ u₁) = planarRotOp u₁ u₂ t := by
  let P : H →L[ℝ] H := InnerProductSpace.rankOne ℝ u₁ u₁ + InnerProductSpace.rankOne ℝ u₂ u₂
  let J : H →L[ℝ] H := rankTwoSkewOp u₂ u₁
  have h11 : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have h22 : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hP_app (x : H) : P x = ⟪u₁, x⟫_ℝ • u₁ + ⟪u₂, x⟫_ℝ • u₂ := by
    simp [P, InnerProductSpace.rankOne_apply]
  have hJP (x : H) : J (P x) = J x := by
    rw [hP_app]; dsimp only [J]
    rw [rankTwoSkewOp_apply, rankTwoSkewOp_apply, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h11, h22, horth, h21]
    module
  have hJJ (x : H) : J (J x) = -(P x) := by
    rw [hP_app]; dsimp only [J]
    rw [rankTwoSkewOp_apply, rankTwoSkewOp_apply, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h11, h22, horth, h21]
    module
  have hderiv (s : ℝ) : HasDerivAt (planarRotOp u₁ u₂) (J * planarRotOp u₁ u₂ s) s := by
    have hd : HasDerivAt (planarRotOp u₁ u₂) ((-Real.sin s) • P + Real.cos s • J) s :=
      ((((hasDerivAt_const s (ContinuousLinearMap.id ℝ H)).add
        (((Real.hasDerivAt_cos s).sub_const 1).smul_const P)).add
        ((Real.hasDerivAt_sin s).smul_const J)).congr_deriv (by abel))
    refine hd.congr_deriv ?_
    ext x; change (-Real.sin s) • P x + Real.cos s • J x =
      J (x + (Real.cos s - 1) • P x + Real.sin s • J x)
    rw [map_add, map_add, map_smul, map_smul, hJP x, hJJ x, smul_neg]; module
  have h0 : planarRotOp u₁ u₂ 0 = 1 := by ext x; simp [planarRotOp]
  have hflow := eq_lieOdeFlow_mul (K := fun _ ↦ J) continuous_const hderiv t
  rw [h0, mul_one, lieOdeFlow_const] at hflow; exact hflow.symm

/-- Action of `NormedSpace.exp (t • rankTwoSkewOp u₂ u₁)` on the first orthonormal vector `u₁`. -/
theorem exp_smul_rankTwoSkewOp_left {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (horth : ⟪u₁, u₂⟫_ℝ = 0) (t : ℝ) :
    NormedSpace.exp (t • rankTwoSkewOp u₂ u₁) u₁ = Real.cos t • u₁ + Real.sin t • u₂ := by
  have h11 : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [exp_smul_rankTwoSkewOp hu₁ hu₂ horth t]
  simp only [planarRotOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, rankTwoSkewOp_apply, h11, h21]; module

/-- Action of `NormedSpace.exp (t • rankTwoSkewOp u₂ u₁)` on the second orthonormal vector `u₂`. -/
theorem exp_smul_rankTwoSkewOp_right {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (horth : ⟪u₁, u₂⟫_ℝ = 0) (t : ℝ) :
    NormedSpace.exp (t • rankTwoSkewOp u₂ u₁) u₂ = (-Real.sin t) • u₁ + Real.cos t • u₂ := by
  have h22 : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  rw [exp_smul_rankTwoSkewOp hu₁ hu₂ horth t]
  simp only [planarRotOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, rankTwoSkewOp_apply, horth, h22]; module

/-- Vectors in the kernel of `K` are fixed by `NormedSpace.exp K`. -/
theorem exp_apply_eq_self_of_apply_eq_zero {K : H →L[ℝ] H} {z : H} (hz : K z = 0) :
    NormedSpace.exp K z = z := by
  have hpow (n : ℕ) : (K ^ n) z = if n = 0 then z else 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rcases n with _ | n <;> simp [hz, ih]
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (K ^ n) z) (NormedSpace.exp K z) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) K]
    exact ((NormedSpace.expSeries_summable' K).hasSum.mapL
      (ContinuousLinearMap.apply ℝ H z)).congr_fun fun _ ↦ rfl
  refine hsum.unique ?_; convert hasSum_ite_eq (0 : ℕ) z with n
  rw [hpow n]; split_ifs with hn <;> simp [hn]

private lemma commute_of_skew_vanishing {V₁ V₂ : Submodule ℝ H} (hperp : V₁ ≤ V₂ᗮ)
    {K₁ K₂ : H →L[ℝ] H} (hK₁_skew : IsSkewAdjoint K₁) (hK₂_skew : IsSkewAdjoint K₂)
    (hK₁_van : ∀ z ∈ V₁ᗮ, K₁ z = 0) (hK₂_van : ∀ z ∈ V₂ᗮ, K₂ z = 0) :
    Commute K₁ K₂ := by
  have hrange₂ (x : H) : K₂ x ∈ V₁ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v₁ hv₁
    rw [real_inner_comm, (isSkewAdjoint_iff_inner K₂).mp hK₂_skew x v₁,
      hK₂_van v₁ (hperp hv₁), inner_zero_right, neg_zero]
  have hrange₁ (x : H) : K₁ x ∈ V₂ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v₂ hv₂
    have hv₂' : v₂ ∈ V₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      exact fun v₁ hv₁ ↦ (Submodule.mem_orthogonal' V₂ v₁).mp (hperp hv₁) v₂ hv₂
    rw [real_inner_comm, (isSkewAdjoint_iff_inner K₁).mp hK₁_skew x v₂,
      hK₁_van v₂ hv₂', inner_zero_right, neg_zero]
  change K₁ * K₂ = K₂ * K₁; ext x; change K₁ (K₂ x) = K₂ (K₁ x)
  rw [hK₁_van _ (hrange₂ x), hK₂_van _ (hrange₁ x)]

omit [CompleteSpace H] in
private lemma mem_sup_orthogonal_iff {A B : Submodule ℝ H} {z : H} :
    z ∈ (A ⊔ B)ᗮ ↔ z ∈ Aᗮ ∧ z ∈ Bᗮ := by
  refine ⟨fun hz ↦ ⟨Submodule.orthogonal_le le_sup_left hz,
    Submodule.orthogonal_le le_sup_right hz⟩, fun ⟨hzA, hzB⟩ ↦ ?_⟩
  rw [Submodule.mem_orthogonal]; intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  rw [inner_add_left, hzA a ha, hzB b hb, add_zero]

private lemma exp_add_of_skew_vanishing {V₁ V₂ : Submodule ℝ H} (hperp : V₁ ≤ V₂ᗮ)
    {K₁ K₂ : H →L[ℝ] H} (hK₁_skew : IsSkewAdjoint K₁) (hK₂_skew : IsSkewAdjoint K₂)
    (hK₁_van : ∀ z ∈ V₁ᗮ, K₁ z = 0) (hK₂_van : ∀ z ∈ V₂ᗮ, K₂ z = 0) :
    NormedSpace.exp (K₁ + K₂) = NormedSpace.exp K₁ * NormedSpace.exp K₂ := by
  let _ : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute
    (commute_of_skew_vanishing hperp hK₁_skew hK₂_skew hK₁_van hK₂_van)

omit [CompleteSpace H] in
private lemma exists_unit_orthogonal_of_not_finiteDimensional (hH : ¬ FiniteDimensional ℝ H)
    (F : Submodule ℝ H) [FiniteDimensional ℝ F] :
    ∃ z : H, z ∈ Fᗮ ∧ ‖z‖ = 1 := by
  have hne : Fᗮ ≠ ⊥ := fun hbot ↦ hH <| by
    have : F.HasOrthogonalProjection := inferInstance
    exact Module.Finite.equiv
      (LinearEquiv.ofTop F (by simpa using congrArg Submodule.orthogonal hbot))
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨‖z₀‖⁻¹ • z₀, Fᗮ.smul_mem _ hz₀_mem, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]⟩

private noncomputable def restrictOrthogonalEquiv {W : Submodule ℝ H} (P₀ : Submodule ℝ W)
    (U : W ≃ₗᵢ[ℝ] W) (hU : ∀ w : P₀ᗮ, U w.1 ∈ P₀ᗮ) (hUsym : ∀ w : P₀ᗮ, U.symm w.1 ∈ P₀ᗮ) :
    (P₀ᗮ.map W.subtype) ≃ₗᵢ[ℝ] (P₀ᗮ.map W.subtype) :=
  let eW' : P₀ᗮ ≃ₗᵢ[ℝ] (P₀ᗮ.map W.subtype) :=
    LinearEquiv.isometryOfInner (P₀ᗮ.equivMapOfInjective W.subtype W.subtype_injective)
      fun _ _ ↦ rfl
  let U₀ : P₀ᗮ ≃ₗᵢ[ℝ] P₀ᗮ :=
    { toFun := fun w ↦ ⟨U w.1, hU w⟩, invFun := fun w ↦ ⟨U.symm w.1, hUsym w⟩
      left_inv := fun w ↦ Subtype.ext (U.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (U.apply_symm_apply w.1)
      map_add' := fun a b ↦ Subtype.ext (map_add U a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul U r a.1)
      norm_map' := fun a ↦ U.norm_map a.1 }
  eW'.symm.trans (U₀.trans eW')

omit [CompleteSpace H] in
private lemma restrictOrthogonalEquiv_apply {W : Submodule ℝ H} (P₀ : Submodule ℝ W)
    (U : W ≃ₗᵢ[ℝ] W) (hU : ∀ w : P₀ᗮ, U w.1 ∈ P₀ᗮ) (hUsym : ∀ w : P₀ᗮ, U.symm w.1 ∈ P₀ᗮ)
    (w : W) (hw : w ∈ P₀ᗮ) :
    (restrictOrthogonalEquiv P₀ U hU hUsym ⟨w.1, ⟨w, hw, rfl⟩⟩).1 = (U w).1 := by
  dsimp only [restrictOrthogonalEquiv, LinearIsometryEquiv.trans_apply]
  let eW' : P₀ᗮ ≃ₗᵢ[ℝ] (P₀ᗮ.map W.subtype) :=
    LinearEquiv.isometryOfInner (P₀ᗮ.equivMapOfInjective W.subtype W.subtype_injective)
      fun _ _ ↦ rfl
  have hs : eW'.symm ⟨w.1, ⟨w, hw, rfl⟩⟩ = ⟨w, hw⟩ := eW'.symm_apply_eq.mpr rfl
  change (eW' ⟨U (eW'.symm ⟨w.1, ⟨w, hw, rfl⟩⟩).1, _⟩).1 = (U w).1; rw [hs]; rfl

omit [CompleteSpace H] in
private lemma finrank_map_orthogonal_lt {W : Submodule ℝ H} [FiniteDimensional ℝ W] {d : ℕ}
    (hd : Module.finrank ℝ W = d) (P₀ : Submodule ℝ W) {v : W} (hv : v ∈ P₀) (hv_ne : v ≠ 0) :
    Module.finrank ℝ (P₀ᗮ.map W.subtype) < d := by
  have heq : Module.finrank ℝ P₀ + Module.finrank ℝ P₀ᗮ = d := by
    rw [P₀.finrank_add_finrank_orthogonal, hd]
  have hpos : 0 < Module.finrank ℝ P₀ := Nat.pos_of_ne_zero fun h0 ↦
    hv_ne ((Submodule.mem_bot ℝ).mp (Submodule.finrank_eq_zero.mp h0 ▸ hv))
  rw [← (P₀ᗮ.equivMapOfInjective W.subtype W.subtype_injective).finrank_eq]; omega

private lemma exists_skew_exp_extending_isometry (hH : ¬ FiniteDimensional ℝ H) :
    ∀ (d : ℕ) (W : Submodule ℝ H) [FiniteDimensional ℝ W], Module.finrank ℝ W = d →
      ∀ (F : Submodule ℝ H) [FiniteDimensional ℝ F], W ≤ Fᗮ → ∀ (U : W ≃ₗᵢ[ℝ] W),
      ∃ (V : Submodule ℝ H) (K : H →L[ℝ] H),
        FiniteDimensional ℝ V ∧ W ≤ V ∧ V ≤ Fᗮ ∧ IsSkewAdjoint K ∧ K.IsHilbertSchmidt ∧
        (∀ z ∈ Vᗮ, K z = 0) ∧ (∀ x : W, NormedSpace.exp K x.1 = (U x).1) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ hd F _ hWF U
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp hd
      refine ⟨⊥, 0, inferInstance, hW0.le, bot_le, isSkewAdjoint_zero,
        ContinuousLinearMap.isHilbertSchmidt_zero, fun _ _ ↦ rfl, fun x ↦ ?_⟩
      have hx0 : x.1 = 0 := (Submodule.mem_bot ℝ).mp (hW0 ▸ x.2)
      have hUx0 : (U x).1 = 0 := (Submodule.mem_bot ℝ).mp (hW0 ▸ (U x).2)
      simp [hx0, hUx0]
    · let S : W →ₗ[ℝ] W := U.toLinearEquiv.toLinearMap + U.symm.toLinearEquiv.toLinearMap
      have hS : S.IsSymmetric := fun x y ↦ by
        simp only [S, LinearMap.add_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, inner_add_left, inner_add_right]
        rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply,
          ← U.inner_map_map x (U.symm y), U.apply_symm_apply, add_comm]
      let v₁ : W := hS.eigenvectorBasis hd ⟨0, hd_pos⟩
      let μ : ℝ := hS.eigenvalues hd ⟨0, hd_pos⟩
      have hv₁_norm : ‖v₁‖ = 1 := (hS.eigenvectorBasis hd).orthonormal.1 ⟨0, hd_pos⟩
      have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (hv₁_norm.trans_ne one_ne_zero)
      have hv₁_S : U v₁ + U.symm v₁ = μ • v₁ := hS.apply_eigenvectorBasis hd ⟨0, hd_pos⟩
      have hv₁_UU : U (U v₁) = μ • U v₁ - v₁ :=
        eq_sub_of_add_eq (by simpa [map_add, map_smul] using congrArg U hv₁_S)
      let c : ℝ := ⟪v₁, U v₁⟫_ℝ
      have hcomm_c : ⟪U v₁, v₁⟫_ℝ = c := real_inner_comm v₁ (U v₁)
      have hμ : μ = 2 * c := by
        have h := congrArg (fun w : W ↦ ⟪v₁, w⟫_ℝ) hv₁_S
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm, one_pow,
          mul_one, ← U.inner_map_map v₁ (U.symm v₁), U.apply_symm_apply, hcomm_c] at h
        change c + c = μ at h; linarith
      let y : W := U v₁ - c • v₁
      have hv₁_y : ⟪v₁, y⟫_ℝ = 0 := by simp [y, c, inner_sub_right, inner_smul_right, hv₁_norm]
      have hy_sq : ‖y‖ ^ 2 = 1 - c ^ 2 := by
        rw [← real_inner_self_eq_norm_sq y]
        simp only [y, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, hcomm_c, real_inner_self_eq_norm_sq, U.norm_map, hv₁_norm]
        change 1 ^ 2 - c * c - c * (c - c * 1 ^ 2) = 1 - c ^ 2; ring
      let θ : ℝ := Real.arccos c
      have hcos : Real.cos θ = c := Real.cos_arccos
        (by nlinarith [sq_nonneg ‖y‖, sq_nonneg (c + 1)])
        (by nlinarith [sq_nonneg ‖y‖, sq_nonneg (1 - c)])
      have hsin : Real.sin θ = ‖y‖ := by
        rw [show θ = Real.pi / 2 - Real.arcsin c from Real.arccos_eq_pi_div_two_sub_arcsin c,
          Real.sin_pi_div_two_sub, Real.cos_arcsin, ← hy_sq, Real.sqrt_sq (norm_nonneg y)]
      have hUv₁ : U v₁ = c • v₁ + y := (add_sub_cancel _ _).symm
      have hUy : U y = (-(‖y‖ ^ 2)) • v₁ + c • y := by
        calc U y = U (U v₁) - c • U v₁ := by simp [y, map_sub, map_smul]
          _ = (2 * c) • (c • v₁ + y) - v₁ - c • (c • v₁ + y) := by rw [hv₁_UU, hμ, hUv₁]
          _ = (c ^ 2 - 1) • v₁ + c • y := by module
          _ = (-(‖y‖ ^ 2)) • v₁ + c • y := by rw [show c ^ 2 - 1 = -(‖y‖ ^ 2) by linarith [hy_sq]]
      have hUsym_v₁ : U.symm v₁ = c • v₁ - y := by rw [eq_sub_of_add_eq' hv₁_S, hμ, hUv₁]; module
      have hUsym_y : U.symm y = (‖y‖ ^ 2) • v₁ + c • y := by
        calc U.symm y = v₁ - c • U.symm v₁ := by simp [y, map_sub, map_smul]
          _ = v₁ - c • (c • v₁ - y) := by rw [hUsym_v₁]
          _ = (1 - c ^ 2) • v₁ + c • y := by module
          _ = (‖y‖ ^ 2) • v₁ + c • y := by rw [hy_sq]
      let P₀ : Submodule ℝ W := (ℝ ∙ v₁) ⊔ (ℝ ∙ y)
      have hmem_P₀perp (w : W) : w ∈ P₀ᗮ ↔ ⟪v₁, w⟫_ℝ = 0 ∧ ⟪y, w⟫_ℝ = 0 := by
        rw [mem_sup_orthogonal_iff, Submodule.mem_orthogonal_singleton_iff_inner_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hU_perp (w : P₀ᗮ) : U w.1 ∈ P₀ᗮ := by
        obtain ⟨hw1, hw2⟩ := (hmem_P₀perp w.1).mp w.2; rw [hmem_P₀perp]
        exact ⟨by rw [← U.symm.inner_map_map v₁ (U w.1), U.symm_apply_apply, hUsym_v₁,
            inner_sub_left, inner_smul_left, conj_trivial, hw1, hw2]; simp,
          by rw [← U.symm.inner_map_map y (U w.1), U.symm_apply_apply, hUsym_y,
            inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, hw1, hw2]; simp⟩
      have hUsym_perp (w : P₀ᗮ) : U.symm w.1 ∈ P₀ᗮ := by
        obtain ⟨hw1, hw2⟩ := (hmem_P₀perp w.1).mp w.2; rw [hmem_P₀perp]
        exact ⟨by rw [← U.inner_map_map v₁ (U.symm w.1), U.apply_symm_apply, hUv₁,
            inner_add_left, inner_smul_left, conj_trivial, hw1, hw2]; simp,
          by rw [← U.inner_map_map y (U.symm w.1), U.apply_symm_apply, hUy,
            inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, hw1, hw2]; simp⟩
      let W' : Submodule ℝ H := P₀ᗮ.map W.subtype
      let Q₀ : Submodule ℝ H := (ℝ ∙ v₁.1) ⊔ (ℝ ∙ y.1)
      have hW'_FQ : W' ≤ (F ⊔ Q₀)ᗮ := by
        rintro _ ⟨w, hw, rfl⟩; obtain ⟨hw1, hw2⟩ := (hmem_P₀perp w).mp hw
        exact mem_sup_orthogonal_iff.mpr ⟨hWF w.2, mem_sup_orthogonal_iff.mpr
          ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw1,
           Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw2⟩⟩
      obtain ⟨V', K', hV'_fin, hW'V', hV'_FQ, hK'_skew, hK'_hs, hK'_van, hK'_exp⟩ :=
        ih _ (finrank_map_orthogonal_lt hd P₀
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁)) hv₁_ne)
          W' rfl (F ⊔ Q₀) hW'_FQ (restrictOrthogonalEquiv P₀ U hU_perp hUsym_perp)
      have : FiniteDimensional ℝ V' := hV'_fin
      have hV'_F : V' ≤ Fᗮ := fun u hu ↦ (mem_sup_orthogonal_iff.mp (hV'_FQ hu)).1
      have hQ₀_V' : Q₀ ≤ V'ᗮ := fun q hq ↦ by
        rw [Submodule.mem_orthogonal]
        exact fun u hu ↦ (Submodule.mem_orthogonal' Q₀ u).mp
          ((mem_sup_orthogonal_iff.mp (hV'_FQ hu)).2) q hq
      have hv₁_V' : v₁.1 ∈ V'ᗮ :=
        hQ₀_V' (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁.1))
      have hy_V' : y.1 ∈ V'ᗮ :=
        hQ₀_V' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y.1))
      have hex_u₂ :
          ∃ u₂ : H, ‖u₂‖ = 1 ∧ ⟪v₁.1, u₂⟫_ℝ = 0 ∧ u₂ ∈ Fᗮ ∧ u₂ ∈ V'ᗮ ∧ ‖y‖ • u₂ = y.1 := by
        by_cases hy0 : y = 0
        · obtain ⟨z, hz_mem, hz_norm⟩ :=
            exists_unit_orthogonal_of_not_finiteDimensional hH (F ⊔ Q₀ ⊔ V')
          rcases mem_sup_orthogonal_iff.mp hz_mem with ⟨hz_FQ, hz_V'⟩
          rcases mem_sup_orthogonal_iff.mp hz_FQ with ⟨hz_F, hz_Q⟩
          exact ⟨z, hz_norm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
            (mem_sup_orthogonal_iff.mp hz_Q).1, hz_F, hz_V', by simp [hy0]⟩
        · have hs_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          exact ⟨‖y‖⁻¹ • y.1, by
              rw [norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le]
              exact inv_mul_cancel₀ hs_pos.ne',
            by change ⟪v₁, ‖y‖⁻¹ • y⟫_ℝ = 0; rw [inner_smul_right, hv₁_y, mul_zero],
            Fᗮ.smul_mem _ (hWF y.2), V'ᗮ.smul_mem _ hy_V',
            by rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
      obtain ⟨u₂, hu₂_norm, hv₁_u₂, hu₂_F, hu₂_V', hu₂_y⟩ := hex_u₂
      let P : Submodule ℝ H := (ℝ ∙ v₁.1) ⊔ (ℝ ∙ u₂)
      let KP : H →L[ℝ] H := θ • rankTwoSkewOp u₂ v₁.1
      have hP_V' : P ≤ V'ᗮ :=
        sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_V'))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₂_V'))
      have hKP_skew : IsSkewAdjoint KP := (isSkewAdjoint_rankTwoSkewOp u₂ v₁.1).smul θ
      have hKP_van : ∀ u ∈ Pᗮ, KP u = 0 := fun u hu ↦ by
        rcases mem_sup_orthogonal_iff.mp hu with ⟨hu1, hu2⟩
        simp [KP, rankTwoSkewOp_apply,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu1,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu2]
      have hexp_add : NormedSpace.exp (KP + K') = NormedSpace.exp KP * NormedSpace.exp K' :=
        exp_add_of_skew_vanishing hP_V' hKP_skew hK'_skew hKP_van hK'_van
      let x' (x : W) : W := x - ⟪v₁, x⟫_ℝ • v₁ - ((‖y‖ ^ 2)⁻¹ * ⟪y, x⟫_ℝ) • y
      have hproj (x : W) : x' x ∈ P₀ᗮ := by
        rw [hmem_P₀perp]; refine ⟨?_, ?_⟩
        · simp only [x', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hv₁_norm, hv₁_y]; ring
        · by_cases hy0 : y = 0
          · simp [hy0]
          · have h21 : ⟪y, v₁⟫_ℝ = 0 := by rw [real_inner_comm, hv₁_y]
            have hnz : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
            simp only [x', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h21]
            rw [mul_right_comm, inv_mul_cancel₀ hnz]; ring
      refine ⟨P ⊔ V', KP + K', inferInstance, fun x hx ↦ ?_,
        sup_le (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hWF v₁.2)))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₂_F))) hV'_F,
        hKP_skew.add hK'_skew, ((isHilbertSchmidt_rankTwoSkewOp u₂ v₁.1).smul θ).add hK'_hs,
        fun u hu ↦ by
          rcases mem_sup_orthogonal_iff.mp hu with ⟨hu1, hu2⟩
          simp [hKP_van u hu1, hK'_van u hu2],
        fun x ↦ ?_⟩
      · let w : W := ⟨x, hx⟩
        rw [show x = (⟪v₁, w⟫_ℝ • v₁.1 + (((‖y‖ ^ 2)⁻¹ * ⟪y, w⟫_ℝ) * ‖y‖) • u₂) + (x' w).1 by
          rw [mul_smul, hu₂_y]; dsimp only [x', w]
          simp only [AddSubgroupClass.coe_sub, SetLike.val_smul]; abel]
        exact add_mem (Submodule.mem_sup_left (add_mem
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))))
          (Submodule.mem_sup_right (hW'V' ⟨x' w, hproj w, rfl⟩))
      · have hv₁_normH : ‖v₁.1‖ = 1 := hv₁_norm
        have hexp_v₁ : (NormedSpace.exp KP * NormedSpace.exp K') v₁.1 = (U v₁).1 := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            exp_apply_eq_self_of_apply_eq_zero (hK'_van v₁.1 hv₁_V'),
            exp_smul_rankTwoSkewOp_left hv₁_normH hu₂_norm hv₁_u₂ θ, hcos, hsin, hu₂_y, hUv₁]; rfl
        have hexp_y : (NormedSpace.exp KP * NormedSpace.exp K') y.1 = (U y).1 := by
          rw [← hu₂_y, map_smul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            exp_apply_eq_self_of_apply_eq_zero (hK'_van u₂ hu₂_V'),
            exp_smul_rankTwoSkewOp_right hv₁_normH hu₂_norm hv₁_u₂ θ, hcos, hsin,
            smul_add, smul_smul, smul_smul, mul_comm ‖y‖ c, mul_smul c ‖y‖ u₂, hu₂_y, hUy,
            show ‖y‖ * -‖y‖ = -(‖y‖ ^ 2) by ring]; rfl
        have hexp_x' : (NormedSpace.exp KP * NormedSpace.exp K') (x' x).1 = (U (x' x)).1 := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            hK'_exp ⟨(x' x).1, ⟨x' x, hproj x, rfl⟩⟩,
            restrictOrthogonalEquiv_apply P₀ U hU_perp hUsym_perp (x' x) (hproj x)]
          have hUx'_V' : (U (x' x)).1 ∈ V' := hW'V' ⟨U (x' x), hU_perp ⟨x' x, hproj x⟩, rfl⟩
          have hUx'_P : (U (x' x)).1 ∈ Pᗮ := by
            rw [Submodule.mem_orthogonal]
            exact fun p hp ↦ (Submodule.mem_orthogonal' V' p).mp (hP_V' hp) _ hUx'_V'
          exact exp_apply_eq_self_of_apply_eq_zero (hKP_van _ hUx'_P)
        rw [hexp_add]
        conv_lhs => rw [show x.1 = (⟪v₁, x⟫_ℝ • v₁.1 + ((‖y‖ ^ 2)⁻¹ * ⟪y, x⟫_ℝ) • y.1) + (x' x).1 by
          dsimp only [x']; simp only [AddSubgroupClass.coe_sub, SetLike.val_smul]; abel]
        rw [map_add, map_add, map_smul, map_smul, hexp_v₁, hexp_y, hexp_x']
        conv_rhs => rw [show x = ⟪v₁, x⟫_ℝ • v₁ + ((‖y‖ ^ 2)⁻¹ * ⟪y, x⟫_ℝ) • y + x' x by
          dsimp only [x']; abel]
        simp [map_add, map_smul, add_assoc]

/-- **Finite-prefix orthogonal alignment in `soFin H ⊆ soHS H`.**
Given a countable Hilbert basis `φ : HilbertBasis ℕ ℝ H`, an orthonormal sequence `e : ℕ → H`,
and any cutoff `M : ℕ`, there exists `Q ∈ soFin H` sending `φ k` to `e k` for all `k ≤ M`. -/
theorem exists_mem_soFin_apply_hilbertBasis_eq (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H}
    (he : Orthonormal ℝ e) (M : ℕ) :
    ∃ Q ∈ soFin H, ∀ k ≤ M, Q (φ k) = e k := by
  let n := M + 1
  let u : Fin n → H := fun k ↦ φ k.1
  let w : Fin n → H := fun k ↦ e k.1
  let W₀ : Submodule ℝ H := Submodule.span ℝ (Set.range u ∪ Set.range w)
  have : FiniteDimensional ℝ W₀ :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range w))
  let u' : Fin n → W₀ := fun k ↦ ⟨u k, Submodule.subset_span (Or.inl ⟨k, rfl⟩)⟩
  let w' : Fin n → W₀ := fun k ↦ ⟨w k, Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
  have hu' : Orthonormal ℝ u' :=
    W₀.subtypeₗᵢ.orthonormal_comp_iff.mp (φ.orthonormal.comp Fin.val Fin.val_injective)
  have hw' : Orthonormal ℝ w' :=
    W₀.subtypeₗᵢ.orthonormal_comp_iff.mp (he.comp Fin.val Fin.val_injective)
  let S : Submodule ℝ W₀ := Submodule.span ℝ (Set.range u')
  let uS : Fin n → S := fun k ↦ ⟨u' k, Submodule.subset_span ⟨k, rfl⟩⟩
  have huS : Orthonormal ℝ uS := S.subtypeₗᵢ.orthonormal_comp_iff.mp hu'
  have hspS : ⊤ ≤ Submodule.span ℝ (Set.range uS) := by
    rintro ⟨x, hx⟩ -
    refine Submodule.span_induction
      (p := fun x hx ↦ (⟨x, hx⟩ : S) ∈ Submodule.span ℝ (Set.range uS))
      (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
  let bS : OrthonormalBasis (Fin n) ℝ S := OrthonormalBasis.mk huS hspS
  let Llin : S →ₗ[ℝ] W₀ := bS.toBasis.constr ℝ w'
  have hL_ortho : Orthonormal ℝ (Llin ∘ bS.toBasis) := by
    rwa [show Llin ∘ bS.toBasis = w' from funext fun k ↦ bS.toBasis.constr_basis ℝ w' k]
  let L : S →ₗᵢ[ℝ] W₀ := Llin.isometryOfOrthonormal (by simp [bS.orthonormal]) hL_ortho
  let U : W₀ ≃ₗᵢ[ℝ] W₀ := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective)
  have hU_apply (k : Fin n) : U (u' k) = w' k := by
    change L.extend (uS k).1 = w' k; rw [L.extend_apply (uS k)]
    change Llin (uS k) = w' k; rw [show uS k = bS k by simp [bS]]
    exact bS.toBasis.constr_basis ℝ w' k
  obtain ⟨V, K, hV_fin, _, _, hK_skew, hK_hs, hK_van, hK_exp⟩ :=
    exists_skew_exp_extending_isometry (not_finiteDimensional_of_hilbertBasis_nat φ)
      (Module.finrank ℝ W₀) W₀ rfl ⊥ (by simp) U
  refine ⟨NormedSpace.exp K, ?_, fun k hk ↦ ?_⟩
  · rw [mem_soFin_iff, mem_soHS_iff]
    exact ⟨⟨K, hK_skew, hK_hs, rfl⟩, V, hV_fin,
      fun v hv ↦ exp_apply_eq_self_of_apply_eq_zero (hK_van v hv)⟩
  · have h := hK_exp (u' ⟨k, Nat.lt_succ_of_le hk⟩)
    rw [hU_apply ⟨k, Nat.lt_succ_of_le hk⟩] at h; exact h

end FinitePrefixRotations

end Papers.arxiv_2605_19959
