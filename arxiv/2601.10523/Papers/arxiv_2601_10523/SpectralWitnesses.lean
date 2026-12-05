module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Liu, "Some Eigenvalue Inequalities
   for the Schrödinger Operator on Integer Lattices", arXiv:2601.10523 (v1, 2026-01-15),
   https://arxiv.org/abs/2601.10523. Original paper copyright (c) 2026 Wentao Liu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10523.EigenvalueInequalities

/-!
# Spectral Identification and Non-Vacuity Witnesses on $\mathbb{Z}^2$

This module provides an exact spectral identification theorem
`Papers.arxiv_2601_10523.schrodingerEigenvalue_eq_of_eigenvectors` for any monotone family of
orthogonal eigenvectors of `weightedSchrodingerLin` (allowing repeated/degenerate eigenvalues),
together with concrete $\mathbb{Z}^2$ domain witnesses verifying joint non-vacuity of all main
inequalities (Theorems 1.1–1.4 and unit-density corollaries) from Wentao Liu,
*"Some Eigenvalue Inequalities for the Schrödinger Operator on Integer Lattices"*
(`arXiv:2601.10523v1`):

- `Papers.arxiv_2601_10523.triominoDomain`, `Papers.arxiv_2601_10523.triominoPot`,
  `Papers.arxiv_2601_10523.triominoDensity`,
  `Papers.arxiv_2601_10523.triomino_spectrum_witness`: connected L-triomino
  $\{(0,0), (1,0), (0,1)\} \subset \mathbb{Z}^2$ with non-constant potential $V \ge 0$ and
  non-constant density $\rho > 0$, exact eigenvalues $(3/4, 1, 5/4)$, and strict spectral gaps
  $\lambda_0 < \lambda_1 < \lambda_2$.
- `Papers.arxiv_2601_10523.unitSquareDomain`,
  `Papers.arxiv_2601_10523.square_positive_gap_witness`: $2 \times 2$ square
  $\{0,1\}^2 \subset \mathbb{Z}^2$ with $V \equiv 0$, $\rho \equiv 1$, exact eigenvalues
  $(1/2, 1, 1, 3/2)$, strict spectral gaps at $k = 1, 3$ with positive prefactor
  $1 - \lambda_0 = 1/2 > 0$, and degenerate step $\lambda_1 = \lambda_2 = 1$ at $k = 2$.
- `Papers.arxiv_2601_10523.witness_main_inequalities_jointly_inhabited`: joint instantiation of
  Theorems 1.1–1.4 on `triominoDomain` (at $k = 1$) and the extended-nonnegative unit-density
  Hile–Protter corollary on `unitSquareDomain` (at $k = 1$).

## Main declarations

- `Papers.arxiv_2601_10523.schrodingerEigenvalue_eq_of_eigenvectors`
- `Papers.arxiv_2601_10523.triominoDomain`, `Papers.arxiv_2601_10523.triominoPot`,
  `Papers.arxiv_2601_10523.triominoDensity`,
  `Papers.arxiv_2601_10523.triomino_spectrum_witness`
- `Papers.arxiv_2601_10523.unitSquareDomain`,
  `Papers.arxiv_2601_10523.square_positive_gap_witness`
- `Papers.arxiv_2601_10523.witness_main_inequalities_jointly_inhabited`

## Source correspondence

- `On_Schodinger_Equation.tex`:
  - Section 1, eq. (1.1)–(1.4) and line 294: concrete $\mathbb{Z}^2$ domain realizations of the
    Dirichlet Schrödinger eigenvalue problem and Theorems 1.1–1.4.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Papers.arxiv_2601_10523

namespace Papers.arxiv_2601_10523

/-! ### Spectral Identification via Monotone Orthogonal Eigenvectors -/

section SpectralIdentification

private lemma orth_sum_norm_sq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : ι → E) (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (c : ι → ℝ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, c i ^ 2 * ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, hv_orth hji.symm, mul_zero, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

private lemma orth_sum_inner_lin {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (T : E →ₗ[ℝ] E) (v : ι → E)
    (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (α : ι → ℝ) (hv_eig : ∀ i, T (v i) = α i • v i) (c : ι → ℝ) :
    ⟪∑ i : ι, c i • v i, T (∑ j : ι, c j • v j)⟫_ℝ =
      ∑ i : ι, α i * (c i ^ 2 * ‖v i‖ ^ 2) := by
  rw [map_sum]
  simp_rw [map_smul, hv_eig, smul_smul]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, hv_orth hji.symm, mul_zero, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

private lemma orth_sum_eq_zero_of_ne_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (v : ι → E)
    (hv_ne : ∀ i, v i ≠ 0) (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (c : ι → ℝ) (hx : ∑ i : ι, c i • v i = 0) (i : ι) : c i = 0 := by
  have h0 : ⟪∑ j : ι, c j • v j, v i⟫_ℝ = 0 := by rw [hx, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single i] at h0
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    rcases mul_eq_zero.mp h0 with hc | hnorm
    · exact hc
    · exact False.elim (hv_ne i (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
  · intro j _ hji
    rw [real_inner_smul_left, hv_orth hji, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

private lemma orth_basis_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (hdim : Module.finrank ℝ E = N)
    (v : Fin N → E) (hv_ne : ∀ i, v i ≠ 0)
    (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (y : E) :
    y = ∑ i : Fin N, (⟪y, v i⟫_ℝ / ‖v i‖ ^ 2) • v i := by
  let d : Fin N → ℝ := fun i ↦ ⟪y, v i⟫_ℝ / ‖v i‖ ^ 2
  let z : E := y - ∑ i : Fin N, d i • v i
  have hzk : ∀ k : Fin N, ⟪z, v k⟫_ℝ = 0 := by
    intro k
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single k]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hvk : ‖v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv_ne k))
      dsimp only [d]
      rw [div_mul_cancel₀ _ hvk, sub_self]
    · intro j _ hjk
      rw [real_inner_smul_left, hv_orth hjk, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k))
  have hli : LinearIndependent ℝ v := linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hz_mem : z ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
  have hzz : ∀ w ∈ Submodule.span ℝ (Set.range v), ⟪z, w⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact hzk k
    | zero => exact inner_zero_right z
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzz z hz_mem))

private lemma orth_sum_inner_lin_le {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (T : E →ₗ[ℝ] E) (v : ι → E)
    (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (α : ι → ℝ) (hv_eig : ∀ i, T (v i) = α i • v i)
    (r : ℝ) (hr : ∀ i, α i ≤ r) (c : ι → ℝ) :
    ⟪∑ i : ι, c i • v i, T (∑ j : ι, c j • v j)⟫_ℝ ≤ r * ‖∑ i : ι, c i • v i‖ ^ 2 := by
  rw [orth_sum_inner_lin T v hv_orth α hv_eig c, orth_sum_norm_sq v hv_orth c, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma orth_sum_inner_lin_gt {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (T : E →ₗ[ℝ] E) (v : ι → E)
    (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (α : ι → ℝ) (hv_eig : ∀ i, T (v i) = α i • v i)
    (r : ℝ) (hr : ∀ i, r < α i) (c : ι → ℝ) (hx : ∑ i : ι, c i • v i ≠ 0) :
    r * ‖∑ i : ι, c i • v i‖ ^ 2 < ⟪∑ i : ι, c i • v i, T (∑ j : ι, c j • v j)⟫_ℝ := by
  rw [orth_sum_inner_lin T v hv_orth α hv_eig c, orth_sum_norm_sq v hv_orth c, Finset.mul_sum]
  have hpos_norm : 0 < ‖∑ i : ι, c i • v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [orth_sum_norm_sq v hv_orth c] at hpos_norm
  have hex : ∃ i₀ ∈ Finset.univ, 0 < c i₀ ^ 2 * ‖v i₀‖ ^ 2 := by
    by_contra! hle
    exact absurd hpos_norm (not_lt.mpr (Finset.sum_nonpos fun i _ ↦ hle i (Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀⟩ := hex
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    exact mul_le_mul_of_nonneg_right (hr i).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact mul_lt_mul_of_pos_right (hr i₀) hi₀

private lemma card_le_of_orth_kernel_trivial {E ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    (v : ι → E) (hv_ne : ∀ i, v i ≠ 0) (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (q : κ → E)
    (hker : ∀ c : ι → ℝ, (∀ j : κ, ⟪∑ i : ι, c i • v i, q j⟫_ℝ = 0) → ∑ i : ι, c i • v i = 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  let Φ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun c j ↦ ⟪∑ i : ι, c i • v i, q j⟫_ℝ
      map_add' := fun c d ↦ by
        ext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
      map_smul' := fun r c ↦ by
        ext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          real_inner_smul_left] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hzero : ∑ i : ι, c i • v i = 0 := hker c fun j ↦ congr_fun hc j
    exact funext (orth_sum_eq_zero_of_ne_zero v hv_ne hv_orth c hzero)
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hrank

private lemma eq_of_monotone_card_filter_le_eq {N : ℕ} (f g : Fin N → ℝ)
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ r : ℝ,
      (Finset.univ.filter fun i : Fin N ↦ f i ≤ r).card =
        (Finset.univ.filter fun j : Fin N ↦ g j ≤ r).card) :
    f = g := by
  have hle : ∀ (a b : Fin N → ℝ), Monotone a → Monotone b →
      (∀ r : ℝ,
        (Finset.univ.filter fun i : Fin N ↦ a i ≤ r).card =
          (Finset.univ.filter fun j : Fin N ↦ b j ≤ r).card) →
      ∀ k : Fin N, b k ≤ a k := by
    intro a b ha hb hab k
    by_contra hlt
    push Not at hlt
    have hsub1 : Finset.univ.filter (fun i : Fin N ↦ i ≤ k) ⊆
        Finset.univ.filter (fun i : Fin N ↦ a i ≤ a k) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, ha hi.2⟩
    have hsub2 : Finset.univ.filter (fun j : Fin N ↦ b j ≤ a k) ⊆
        Finset.univ.filter (fun j : Fin N ↦ j < k) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      by_contra hkj
      push Not at hkj
      exact absurd (lt_of_lt_of_le hlt (hb hkj)) (not_lt.mpr hj.2)
    have hc1 : k.1 + 1 ≤ (Finset.univ.filter (fun i : Fin N ↦ a i ≤ a k)).card := by
      have hcard_le : (Finset.univ.filter (fun i : Fin N ↦ i ≤ k)).card = k.1 + 1 := by
        let emb : Fin (k.1 + 1) ↪ Fin N :=
          ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hEq : Finset.univ.filter (fun i : Fin N ↦ i ≤ k) = Finset.univ.map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          refine ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, Fin.ext rfl⟩, ?_⟩
          rintro ⟨i, hi⟩
          have hval : i.1 = j.1 := congrArg Fin.val hi
          exact Fin.le_def.mpr (Nat.le_of_lt_succ (hval ▸ i.2))
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcard_le ▸ Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter (fun j : Fin N ↦ b j ≤ a k)).card ≤ k.1 := by
      have hcard_lt : (Finset.univ.filter (fun j : Fin N ↦ j < k)).card = k.1 := by
        let emb : Fin k.1 ↪ Fin N :=
          ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hEq : Finset.univ.filter (fun j : Fin N ↦ j < k) = Finset.univ.map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, ?_⟩
          rintro ⟨i, hi⟩
          have hval : i.1 = j.1 := congrArg Fin.val hi
          exact Fin.lt_def.mpr (hval ▸ i.2)
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub2).trans_eq hcard_lt
    have heq := hab (a k)
    omega
  ext k
  exact le_antisymm (hle g f hg hf (fun r ↦ (hcard r).symm) k) (hle f g hf hg hcard k)

private lemma card_filter_le_of_eigenvectors {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (v₁ : Fin Ω.card → WeightedLatticeL2 Ω ρ hn hρ)
    (hv₁_ne : ∀ i, v₁ i ≠ 0) (hv₁_orth : Pairwise fun i j ↦ ⟪v₁ i, v₁ j⟫_ℝ = 0)
    (α₁ : Fin Ω.card → ℝ)
    (hv₁_eig : ∀ i, weightedSchrodingerLin Ω V ρ hn hρ (v₁ i) = α₁ i • v₁ i)
    (v₂ : Fin Ω.card → WeightedLatticeL2 Ω ρ hn hρ)
    (hv₂_ne : ∀ i, v₂ i ≠ 0) (hv₂_orth : Pairwise fun i j ↦ ⟪v₂ i, v₂ j⟫_ℝ = 0)
    (α₂ : Fin Ω.card → ℝ)
    (hv₂_eig : ∀ i, weightedSchrodingerLin Ω V ρ hn hρ (v₂ i) = α₂ i • v₂ i)
    (r : ℝ) :
    (Finset.univ.filter fun j : Fin Ω.card ↦ α₁ j ≤ r).card ≤
      (Finset.univ.filter fun i : Fin Ω.card ↦ α₂ i ≤ r).card := by
  let T := weightedSchrodingerLin Ω V ρ hn hρ
  have hdim := finrank_weightedLatticeL2 Ω ρ hn hρ
  let Jle := Finset.univ.filter fun j : Fin Ω.card ↦ α₁ j ≤ r
  let Ile := Finset.univ.filter fun i : Fin Ω.card ↦ α₂ i ≤ r
  let Igt := Finset.univ.filter fun i : Fin Ω.card ↦ r < α₂ i
  have hcard := card_le_of_orth_kernel_trivial
    (v := fun j : Jle ↦ v₁ j.1)
    (fun j ↦ hv₁_ne j.1)
    (fun j₁ j₂ hne ↦ hv₁_orth (fun h ↦ hne (Subtype.ext h)))
    (fun i : Ile ↦ v₂ i.1)
    (fun c hc ↦ by
      by_contra hx
      let x : WeightedLatticeL2 Ω ρ hn hρ := ∑ j : Jle, c j • v₁ j.1
      have hle_x : ⟪x, T x⟫_ℝ ≤ r * ‖x‖ ^ 2 :=
        orth_sum_inner_lin_le T (fun j : Jle ↦ v₁ j.1)
          (fun j₁ j₂ hne ↦ hv₁_orth (fun h ↦ hne (Subtype.ext h)))
          (fun j : Jle ↦ α₁ j.1) (fun j ↦ hv₁_eig j.1)
          r (fun j ↦ (Finset.mem_filter.mp j.2).2) c
      have hexp : x = ∑ i : Fin Ω.card, (⟪x, v₂ i⟫_ℝ / ‖v₂ i‖ ^ 2) • v₂ i :=
        orth_basis_expansion hdim v₂ hv₂_ne hv₂_orth x
      have hsub : x = ∑ i : Igt, (⟪x, v₂ i⟫_ℝ / ‖v₂ i‖ ^ 2) • v₂ i := by
        conv_lhs => rw [hexp]
        rw [Finset.sum_coe_sort Igt (fun i ↦ (⟪x, v₂ i⟫_ℝ / ‖v₂ i‖ ^ 2) • v₂ i)]
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
        have hi_le : i ∈ Ile := by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ i, not_lt.mp fun hlt ↦ hi ⟨Finset.mem_univ i, hlt⟩⟩
        rw [hc ⟨i, hi_le⟩, zero_div, zero_smul]
      have hx' : (∑ i : Igt, (⟪x, v₂ i⟫_ℝ / ‖v₂ i‖ ^ 2) • v₂ i) ≠ 0 := hsub ▸ hx
      have hgt_x : r * ‖x‖ ^ 2 < ⟪x, T x⟫_ℝ := by
        rw [hsub]
        exact orth_sum_inner_lin_gt T (fun i : Igt ↦ v₂ i.1)
          (fun i₁ i₂ hne ↦ hv₂_orth (fun h ↦ hne (Subtype.ext h)))
          (fun i : Igt ↦ α₂ i.1) (fun i ↦ hv₂_eig i.1)
          r (fun i ↦ (Finset.mem_filter.mp i.2).2)
          (fun i : Igt ↦ ⟪x, v₂ i.1⟫_ℝ / ‖v₂ i.1‖ ^ 2) hx'
      exact absurd (lt_of_lt_of_le hgt_x hle_x) (lt_irrefl _))
  simpa only [Fintype.card_coe] using hcard

/-- If `{w_i}` is a family of `Ω.card` pairwise orthogonal nonzero eigenvectors of
`weightedSchrodingerLin Ω V ρ hn hρ` with monotone eigenvalues `μ : Fin Ω.card → ℝ`, then
`schrodingerEigenvalue Ω V ρ hn hρ = μ`. -/
theorem schrodingerEigenvalue_eq_of_eigenvectors {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (w : Fin Ω.card → WeightedLatticeL2 Ω ρ hn hρ)
    (hw_ne : ∀ i, w i ≠ 0)
    (hw_orth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0)
    (μ : Fin Ω.card → ℝ) (hμ_mono : Monotone μ)
    (hw_eig : ∀ i, weightedSchrodingerLin Ω V ρ hn hρ (w i) = μ i • w i) :
    schrodingerEigenvalue Ω V ρ hn hρ = μ := by
  let T := weightedSchrodingerLin Ω V ρ hn hρ
  let lam := schrodingerEigenvalue Ω V ρ hn hρ
  let u := schrodingerEigenfunction Ω V ρ hn hρ
  have hu_orth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0 :=
    (orthonormal_schrodingerEigenfunction Ω V ρ hn hρ).2
  have hu_ne : ∀ i, u i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [norm_schrodingerEigenfunction]; exact one_ne_zero)
  have hu_eig : ∀ i, T (u i) = lam i • u i := apply_schrodingerEigenfunction Ω V ρ hn hρ
  refine eq_of_monotone_card_filter_le_eq lam μ
    (monotone_schrodingerEigenvalue Ω V ρ hn hρ) hμ_mono fun r ↦ ?_
  exact le_antisymm
    (card_filter_le_of_eigenvectors Ω V ρ hn hρ u hu_ne hu_orth lam hu_eig
      w hw_ne hw_orth μ hw_eig r)
    (card_filter_le_of_eigenvectors Ω V ρ hn hρ w hw_ne hw_orth μ hw_eig
      u hu_ne hu_orth lam hu_eig r)

end SpectralIdentification

/-! ### Concrete $\mathbb{Z}^2$ Lattice Stencil and Non-Vacuity Witnesses -/

section ConcreteWitnesses

private abbrev hn2 : 0 < 2 := by omega

private lemma vec2_eq_iff (a₁ b₁ a₂ b₂ : ℤ) :
    (![a₁, b₁] : Fin 2 → ℤ) = ![a₂, b₂] ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨congr_fun h 0, congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma graphLaplacian_intLattice2_apply (f : (Fin 2 → ℤ) → ℝ) (a b : ℤ) :
    graphLaplacian (SimpleGraph.intLatticeGraph 2) f ![a, b] =
      (1 / 4 : ℝ) *
        ((f ![a + 1, b] - f ![a, b]) + (f ![a - 1, b] - f ![a, b]) +
         (f ![a, b + 1] - f ![a, b]) + (f ![a, b - 1] - f ![a, b])) := by
  have h0p : (![a, b] : Fin 2 → ℤ) + Pi.single 0 1 = ![a + 1, b] := by
    ext i
    fin_cases i <;> simp
  have h0m : (![a, b] : Fin 2 → ℤ) - Pi.single 0 1 = ![a - 1, b] := by
    ext i
    fin_cases i <;> simp
  have h1p : (![a, b] : Fin 2 → ℤ) + Pi.single 1 1 = ![a, b + 1] := by
    ext i
    fin_cases i <;> simp
  have h1m : (![a, b] : Fin 2 → ℤ) - Pi.single 1 1 = ![a, b - 1] := by
    ext i
    fin_cases i <;> simp
  rw [graphLaplacian_eq_sum, SimpleGraph.intLatticeGraph_degree,
    SimpleGraph.intLatticeGraph_neighborFinset, DiscreteBox.sum_intLatticeNeighbors,
    Fin.sum_univ_two, h0p, h0m, h1p, h1m]
  norm_num
  ring

/-- Connected L-triomino $\Omega = \{(0,0), (1,0), (0,1)\} \subset \mathbb{Z}^2$. -/
def triominoDomain : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}

/-- Non-constant nonnegative potential on `triominoDomain`: $V(0,0) = 1$,
$V(1,0) = V(0,1) = 0$. -/
def triominoPot : (Fin 2 → ℤ) → ℝ := fun x ↦ if x = ![0, 0] then 1 else 0

/-- Non-constant positive density on `triominoDomain`: $\rho(0,0) = 2$,
$\rho(1,0) = \rho(0,1) = 1$. -/
def triominoDensity : (Fin 2 → ℤ) → ℝ := fun x ↦ if x = ![0, 0] then 2 else 1

/-- Nonnegativity of `triominoPot` on `triominoDomain`. -/
lemma triominoPot_nonneg : ∀ x ∈ triominoDomain, 0 ≤ triominoPot x := by
  intro x _
  dsimp only [triominoPot]
  split_ifs <;> norm_num

/-- Positivity of `triominoDensity` on `triominoDomain`. -/
lemma triominoDensity_pos : ∀ x ∈ triominoDomain, 0 < triominoDensity x := by
  intro x _
  dsimp only [triominoDensity]
  split_ifs <;> norm_num

private noncomputable def triominoVec (a b c : ℝ) :
    WeightedLatticeL2 triominoDomain triominoDensity hn2 triominoDensity_pos :=
  weightedLatticeL2OfFun triominoDomain triominoDensity hn2 triominoDensity_pos
    fun x ↦ if x.1 = ![0, 0] then a else if x.1 = ![1, 0] then b else c

private lemma latticeZeroExt_triominoVec (a b c : ℝ) (x : Fin 2 → ℤ) :
    latticeZeroExt triominoDomain (triominoVec a b c) x =
      if x = ![0, 0] then a else if x = ![1, 0] then b else if x = ![0, 1] then c else 0 := by
  by_cases hx0 : x = ![0, 0]
  · have hx : x ∈ triominoDomain := by rw [hx0]; decide
    rw [latticeZeroExt_mem _ hx, triominoVec, weightedLatticeL2OfFun_apply]
    simp only [hx0, ↓reduceIte]
  · by_cases hx1 : x = ![1, 0]
    · have hx : x ∈ triominoDomain := by rw [hx1]; decide
      rw [latticeZeroExt_mem _ hx, triominoVec, weightedLatticeL2OfFun_apply]
      simp only [hx1, ↓reduceIte]
    · by_cases hx2 : x = ![0, 1]
      · have hx : x ∈ triominoDomain := by rw [hx2]; decide
        rw [latticeZeroExt_mem _ hx, triominoVec, weightedLatticeL2OfFun_apply]
        simp only [hx2, ↓reduceIte]
      · have hx : x ∉ triominoDomain := by
          simp only [triominoDomain, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hx0, hx1, hx2⟩
        rw [latticeZeroExt_notMem _ hx]
        simp only [hx0, hx1, hx2, ↓reduceIte]

private lemma weightedSchrodingerLin_triominoVec (a b c : ℝ) :
    weightedSchrodingerLin triominoDomain triominoPot triominoDensity
        hn2 triominoDensity_pos (triominoVec a b c) =
      triominoVec (a - (b + c) / 8) (b - a / 4) (c - a / 4) := by
  ext ⟨x, hx⟩
  rw [weightedSchrodingerLin_apply,
    ← latticeZeroExt_coe (triominoVec a b c) ⟨x, hx⟩,
    ← latticeZeroExt_coe (triominoVec (a - (b + c) / 8) (b - a / 4) (c - a / 4)) ⟨x, hx⟩]
  dsimp only
  simp only [triominoDomain, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;>
  · rw [graphLaplacian_intLattice2_apply]
    simp only [latticeZeroExt_triominoVec, triominoPot, triominoDensity, vec2_eq_iff]
    norm_num
    ring

private lemma triominoVec_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪triominoVec a₁ b₁ c₁, triominoVec a₂ b₂ c₂⟫_ℝ =
      8 * a₁ * a₂ + 4 * b₁ * b₂ + 4 * c₁ * c₂ := by
  rw [weightedLatticeL2_inner_eq_sum_omega]
  simp_rw [latticeZeroExt_triominoVec]
  have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)) := by decide
  have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![0, 1]} : Finset (Fin 2 → ℤ)) := by decide
  rw [triominoDomain, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
  simp only [triominoDensity, vec2_eq_iff]
  norm_num
  ring

private lemma triominoVec_ne_zero {a b c : ℝ} (h : 8 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 ≠ 0) :
    triominoVec a b c ≠ 0 := by
  intro h0
  have hin : ⟪triominoVec a b c, triominoVec a b c⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [triominoVec_inner] at hin
  apply h
  linarith

private lemma triominoVec_smul_eq (s a b c : ℝ) :
    s • triominoVec a b c = triominoVec (s * a) (s * b) (s * c) := by
  ext ⟨x, hx⟩
  rw [weightedLatticeL2_apply_smul]
  dsimp only [triominoVec]
  rw [weightedLatticeL2OfFun_apply, weightedLatticeL2OfFun_apply]
  split_ifs <;> ring

private noncomputable def triominoEigVec : Fin 3 →
    WeightedLatticeL2 triominoDomain triominoDensity hn2 triominoDensity_pos
  | ⟨0, _⟩ => triominoVec 1 1 1
  | ⟨1, _⟩ => triominoVec 0 1 (-1)
  | ⟨2, _⟩ => triominoVec 1 (-1) (-1)

private noncomputable def triominoEigVal : Fin 3 → ℝ
  | ⟨0, _⟩ => 3 / 4
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 5 / 4

/-- Joint non-vacuity and exact spectral witness on the connected L-triomino
$\Omega = \{(0,0), (1,0), (0,1)\} \subset \mathbb{Z}^2$ with non-constant potential $V \ge 0$ and
non-constant density $\rho > 0$: exact spectrum $(3/4, 1, 5/4)$ and strict spectral gaps
$\lambda_0 < \lambda_1 < \lambda_2$. -/
theorem triomino_spectrum_witness :
    let hn : 0 < 2 := by omega
    let lam := schrodingerEigenvalue triominoDomain triominoPot triominoDensity
      hn triominoDensity_pos
    triominoDomain.card = 3 ∧
      (∀ x ∈ triominoDomain, 0 ≤ triominoPot x) ∧
      (∀ x ∈ triominoDomain, 0 < triominoDensity x) ∧
      lam ⟨0, by decide⟩ = 3 / 4 ∧
      lam ⟨1, by decide⟩ = 1 ∧
      lam ⟨2, by decide⟩ = 5 / 4 ∧
      lam ⟨0, by decide⟩ < lam ⟨1, by decide⟩ ∧
      lam ⟨1, by decide⟩ < lam ⟨2, by decide⟩ := by
  intro hn lam
  have hcard : triominoDomain.card = 3 := by decide
  refine ⟨hcard, triominoPot_nonneg, triominoDensity_pos, ?_⟩
  have hw3_ne : ∀ i : Fin 3, triominoEigVec i ≠ 0 := by
    intro i
    fin_cases i <;> exact triominoVec_ne_zero (by norm_num)
  have hw3_orth : Pairwise fun i j : Fin 3 ↦ ⟪triominoEigVec i, triominoEigVec j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (dsimp only [triominoEigVec]
         rw [triominoVec_inner]
         norm_num)
  have hμ3_mono : Monotone triominoEigVal := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (dsimp only [triominoEigVal]
         norm_num)
  have hw3_eig : ∀ i : Fin 3,
      weightedSchrodingerLin triominoDomain triominoPot triominoDensity hn2 triominoDensity_pos
        (triominoEigVec i) = triominoEigVal i • triominoEigVec i := by
    intro i
    fin_cases i <;>
    · dsimp only [triominoEigVec, triominoEigVal]
      rw [weightedSchrodingerLin_triominoVec, triominoVec_smul_eq]
      congr 1 <;> norm_num
  let e : Fin triominoDomain.card ≃ Fin 3 := finCongr hcard
  have hspec := schrodingerEigenvalue_eq_of_eigenvectors triominoDomain triominoPot triominoDensity
    hn2 triominoDensity_pos (triominoEigVec ∘ e) (fun i ↦ hw3_ne (e i))
    (fun i j hij ↦ hw3_orth (e.injective.ne hij))
    (triominoEigVal ∘ e) (fun i j hij ↦ hμ3_mono (Fin.le_iff_val_le_val.mpr hij))
    (fun i ↦ hw3_eig (e i))
  have h0 : lam ⟨0, by decide⟩ = 3 / 4 := congr_fun hspec ⟨0, by decide⟩
  have h1 : lam ⟨1, by decide⟩ = 1 := congr_fun hspec ⟨1, by decide⟩
  have h2 : lam ⟨2, by decide⟩ = 5 / 4 := congr_fun hspec ⟨2, by decide⟩
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [h0, h1]
    norm_num
  · rw [h1, h2]
    norm_num

/-- Connected $2 \times 2$ square $\Omega = \{0,1\}^2 \subset \mathbb{Z}^2$. -/
def unitSquareDomain : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

private noncomputable def squareVec (a b c d : ℝ) :
    WeightedLatticeL2 unitSquareDomain (fun _ ↦ (1 : ℝ)) hn2 (fun _ _ ↦ zero_lt_one) :=
  weightedLatticeL2OfFun unitSquareDomain (fun _ ↦ (1 : ℝ)) hn2 (fun _ _ ↦ zero_lt_one)
    fun x ↦ if x.1 = ![0, 0] then a else if x.1 = ![1, 0] then b else
      if x.1 = ![0, 1] then c else d

private lemma latticeZeroExt_squareVec (a b c d : ℝ) (x : Fin 2 → ℤ) :
    latticeZeroExt unitSquareDomain (squareVec a b c d) x =
      if x = ![0, 0] then a else if x = ![1, 0] then b else
        if x = ![0, 1] then c else if x = ![1, 1] then d else 0 := by
  by_cases hx0 : x = ![0, 0]
  · have hx : x ∈ unitSquareDomain := by rw [hx0]; decide
    rw [latticeZeroExt_mem _ hx, squareVec, weightedLatticeL2OfFun_apply]
    simp only [hx0, ↓reduceIte]
  · by_cases hx1 : x = ![1, 0]
    · have hx : x ∈ unitSquareDomain := by rw [hx1]; decide
      rw [latticeZeroExt_mem _ hx, squareVec, weightedLatticeL2OfFun_apply]
      simp only [hx1, ↓reduceIte]
    · by_cases hx2 : x = ![0, 1]
      · have hx : x ∈ unitSquareDomain := by rw [hx2]; decide
        rw [latticeZeroExt_mem _ hx, squareVec, weightedLatticeL2OfFun_apply]
        simp only [hx2, ↓reduceIte]
      · by_cases hx3 : x = ![1, 1]
        · have hx : x ∈ unitSquareDomain := by rw [hx3]; decide
          rw [latticeZeroExt_mem _ hx, squareVec, weightedLatticeL2OfFun_apply]
          simp only [hx3, ↓reduceIte]
        · have hx : x ∉ unitSquareDomain := by
            simp only [unitSquareDomain, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hx0, hx1, hx2, hx3⟩
          rw [latticeZeroExt_notMem _ hx]
          simp only [hx0, hx1, hx2, hx3, ↓reduceIte]

private lemma weightedSchrodingerLin_squareVec (a b c d : ℝ) :
    weightedSchrodingerLin unitSquareDomain (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
        hn2 (fun _ _ ↦ zero_lt_one) (squareVec a b c d) =
      squareVec (a - (b + c) / 4) (b - (a + d) / 4) (c - (a + d) / 4) (d - (b + c) / 4) := by
  ext ⟨x, hx⟩
  rw [weightedSchrodingerLin_apply,
    ← latticeZeroExt_coe (squareVec a b c d) ⟨x, hx⟩,
    ← latticeZeroExt_coe (squareVec (a - (b + c) / 4) (b - (a + d) / 4)
      (c - (a + d) / 4) (d - (b + c) / 4)) ⟨x, hx⟩]
  dsimp only
  simp only [unitSquareDomain, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
  · rw [graphLaplacian_intLattice2_apply]
    simp only [latticeZeroExt_squareVec, vec2_eq_iff]
    norm_num
    ring

private lemma squareVec_inner (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    ⟪squareVec a₁ b₁ c₁ d₁, squareVec a₂ b₂ c₂ d₂⟫_ℝ =
      4 * (a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂) := by
  rw [weightedLatticeL2_inner_eq_sum_omega]
  simp_rw [latticeZeroExt_squareVec]
  have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) := by
    decide
  have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) := by decide
  have h23 : (![0, 1] : Fin 2 → ℤ) ∉ ({![1, 1]} : Finset (Fin 2 → ℤ)) := by decide
  rw [unitSquareDomain, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_singleton]
  simp only [vec2_eq_iff]
  norm_num
  ring

private lemma squareVec_ne_zero {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0) :
    squareVec a b c d ≠ 0 := by
  intro h0
  have hin : ⟪squareVec a b c d, squareVec a b c d⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [squareVec_inner] at hin
  apply h
  linarith

private lemma squareVec_smul_eq (s a b c d : ℝ) :
    s • squareVec a b c d = squareVec (s * a) (s * b) (s * c) (s * d) := by
  ext ⟨x, hx⟩
  rw [weightedLatticeL2_apply_smul]
  dsimp only [squareVec]
  rw [weightedLatticeL2OfFun_apply, weightedLatticeL2OfFun_apply]
  split_ifs <;> ring

private noncomputable def squareEigVec : Fin 4 →
    WeightedLatticeL2 unitSquareDomain (fun _ ↦ (1 : ℝ)) hn2 (fun _ _ ↦ zero_lt_one)
  | ⟨0, _⟩ => squareVec 1 1 1 1
  | ⟨1, _⟩ => squareVec 1 1 (-1) (-1)
  | ⟨2, _⟩ => squareVec 1 (-1) 1 (-1)
  | ⟨3, _⟩ => squareVec 1 (-1) (-1) 1

private noncomputable def squareEigVal : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3 / 2

/-- Unit-density non-vacuity and spectral witness on the $2 \times 2$ square
$\Omega = \{0,1\}^2 \subset \mathbb{Z}^2$ with $V \equiv 0$, $\rho \equiv 1$: exact spectrum
$(1/2, 1, 1, 3/2)$, strict spectral gaps $\lambda_0 = 1/2 < \lambda_1 = 1$ and
$\lambda_2 = 1 < \lambda_3 = 3/2$, strictly positive prefactor $1 - \lambda_0 = 1/2 > 0$, and
degenerate step $\lambda_1 = \lambda_2 = 1$. -/
theorem square_positive_gap_witness :
    let hn : 0 < 2 := by omega
    let lam := schrodingerEigenvalue unitSquareDomain
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) hn (fun _ _ ↦ zero_lt_one)
    unitSquareDomain.card = 4 ∧
      lam ⟨0, by decide⟩ = 1 / 2 ∧
      lam ⟨1, by decide⟩ = 1 ∧
      lam ⟨2, by decide⟩ = 1 ∧
      lam ⟨3, by decide⟩ = 3 / 2 ∧
      lam ⟨0, by decide⟩ < lam ⟨1, by decide⟩ ∧
      0 < 1 - lam ⟨0, by decide⟩ ∧
      lam ⟨1, by decide⟩ = lam ⟨2, by decide⟩ ∧
      lam ⟨2, by decide⟩ < lam ⟨3, by decide⟩ := by
  intro hn lam
  have hcard : unitSquareDomain.card = 4 := by decide
  refine ⟨hcard, ?_⟩
  have hw4_ne : ∀ i : Fin 4, squareEigVec i ≠ 0 := by
    intro i
    fin_cases i <;> exact squareVec_ne_zero (by norm_num)
  have hw4_orth : Pairwise fun i j : Fin 4 ↦ ⟪squareEigVec i, squareEigVec j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (dsimp only [squareEigVec]
         rw [squareVec_inner]
         norm_num)
  have hμ4_mono : Monotone squareEigVal := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (dsimp only [squareEigVal]
         norm_num)
  have hw4_eig : ∀ i : Fin 4,
      weightedSchrodingerLin unitSquareDomain (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
        hn2 (fun _ _ ↦ zero_lt_one) (squareEigVec i) = squareEigVal i • squareEigVec i := by
    intro i
    fin_cases i <;>
    · dsimp only [squareEigVec, squareEigVal]
      rw [weightedSchrodingerLin_squareVec, squareVec_smul_eq]
      congr 1 <;> norm_num
  let e : Fin unitSquareDomain.card ≃ Fin 4 := finCongr hcard
  have hspec := schrodingerEigenvalue_eq_of_eigenvectors unitSquareDomain
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) hn2 (fun _ _ ↦ zero_lt_one)
    (squareEigVec ∘ e) (fun i ↦ hw4_ne (e i))
    (fun i j hij ↦ hw4_orth (e.injective.ne hij))
    (squareEigVal ∘ e) (fun i j hij ↦ hμ4_mono (Fin.le_iff_val_le_val.mpr hij))
    (fun i ↦ hw4_eig (e i))
  have h0 : lam ⟨0, by decide⟩ = 1 / 2 := congr_fun hspec ⟨0, by decide⟩
  have h1 : lam ⟨1, by decide⟩ = 1 := congr_fun hspec ⟨1, by decide⟩
  have h2 : lam ⟨2, by decide⟩ = 1 := congr_fun hspec ⟨2, by decide⟩
  have h3 : lam ⟨3, by decide⟩ = 3 / 2 := congr_fun hspec ⟨3, by decide⟩
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · rw [h0, h1]
    norm_num
  · rw [h0]
    norm_num
  · rw [h1, h2]
  · rw [h2, h3]
    norm_num

/-- Joint satisfiability witness verifying that the strict gap $\lambda_0 < \lambda_1$ and all
four weighted universal eigenvalue inequalities hold simultaneously on `triominoDomain` at $k = 1$,
together with the extended-nonnegative unit-density Hile–Protter inequality on `unitSquareDomain`
at $k = 1$. -/
theorem witness_main_inequalities_jointly_inhabited :
    let n₀ : ℕ := 2
    let k₀ : ℕ := 1
    let hn := pos_dim_of_one_le_card_sub_one (n := n₀) (Ω := triominoDomain) (k := k₀)
      (by decide) (by decide)
    let lam := schrodingerEigenvalue triominoDomain triominoPot triominoDensity hn
      triominoDensity_pos
    let ρmin := densityMin triominoDomain (Finset.card_pos.mp (by decide)) triominoDensity
    let ρmax := densityMax triominoDomain (Finset.card_pos.mp (by decide)) triominoDensity
    let hnSq := pos_dim_of_one_le_card_sub_one (n := n₀) (Ω := unitSquareDomain) (k := k₀)
      (by decide) (by decide)
    let lamSq := schrodingerEigenvalue unitSquareDomain (fun _ ↦ 0) (fun _ ↦ 1) hnSq
      (fun _ _ ↦ zero_lt_one)
    lam ⟨k₀ - 1, by decide⟩ < lam ⟨k₀, by decide⟩ ∧
    (∑ i : Fin k₀,
      (lam ⟨k₀, by decide⟩ - lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) *
        (lam ⟨k₀, by decide⟩ *
            (ρmin / ρmax - ρmin * lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) -
          lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ *
            (ρmin / ρmax - ρmin * lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ +
              4 / (n₀ : ℝ))) ≤ 0) ∧
    (lam ⟨k₀, by decide⟩ *
        (1 - (ρmax / (k₀ : ℝ)) *
          ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) ≤
      (1 / (k₀ : ℝ)) * (1 + 4 * ρmax / ((n₀ : ℝ) * ρmin)) *
          ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ -
        (ρmax / (k₀ : ℝ)) *
          ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ ^ 2) ∧
    (((n₀ : ℝ) * (k₀ : ℝ) / 4) *
        (ρmin / ρmax - (ρmin / (k₀ : ℝ)) *
          ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) ≤
      ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ /
        (lam ⟨k₀, by decide⟩ - lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩)) ∧
    ((lam ⟨k₀, by decide⟩ - lam ⟨k₀ - 1, by decide⟩) *
        (ρmin / ρmax - (ρmin / (k₀ : ℝ)) *
          ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) ≤
      (4 / ((n₀ : ℝ) * (k₀ : ℝ))) *
        ∑ i : Fin k₀, lam ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) ∧
    (ENNReal.ofReal (((n₀ : ℝ) * (k₀ : ℝ) / 4) *
        (1 - (1 / (k₀ : ℝ)) *
          ∑ i : Fin k₀, lamSq ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩)) ≤
      ∑ i : Fin k₀,
        ENNReal.ofReal (lamSq ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩) /
          ENNReal.ofReal (lamSq ⟨k₀, by decide⟩ -
            lamSq ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩)) := by
  refine ⟨triomino_spectrum_witness.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact yang_first_inequality 2 triominoDomain triominoPot triominoDensity
      triominoPot_nonneg triominoDensity_pos 1 (by decide) (by decide)
  · exact yang_second_inequality 2 triominoDomain triominoPot triominoDensity
      triominoPot_nonneg triominoDensity_pos 1 (by decide) (by decide)
  · exact hile_protter_inequality 2 triominoDomain triominoPot triominoDensity
      triominoPot_nonneg triominoDensity_pos 1 (by decide) (by decide)
      triomino_spectrum_witness.2.2.2.2.2.2.1
  · exact payne_polya_weinberger_inequality 2 triominoDomain triominoPot triominoDensity
      triominoPot_nonneg triominoDensity_pos 1 (by decide) (by decide)
  · exact hile_protter_inequality_ennreal_unit_density 2 unitSquareDomain (fun _ ↦ 0)
      (fun _ _ ↦ le_rfl) 1 (by decide) (by decide)

end ConcreteWitnesses

end Papers.arxiv_2601_10523
