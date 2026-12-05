module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.TensorRank

/-!
# Roth's Triangle Lower Bound on Minimum Tensor-Rank Distance

This module formalizes Proposition 3.34 and Corollary 3.35
from the end of Subsection 3.4 (lines 892–904) of Eimear Byrne, Alain Couvreur, and Lucien
François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Moore Vanishing Triangle Lemma & Roth's Tensor-Rank Bound**:
   - `sum_mul_pow_card_pow_eq_zero_of_initial`: if $\sum_{j \in J} \beta_j x_j^{q^r} = 0$ for
     all $0 \le r < \min(n, |J|)$, then it vanishes for all $r \in \mathbb{N}$.
   - `bilingualMoore_eq_zero_of_vanishing_triangle`: if $\sum_{\ell < R} \gamma_\ell
     u_\ell^{q^{r_1}} v_\ell^{q^{r_2}} = 0$ on the initial triangle $r_1 + r_2 < R$, then it
     vanishes everywhere on $(\mathrm{Fin}\,n)^2$.
   - `le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle`: Roth's theorem for
     evaluation Roth-tensor codes disjoint from the initial triangle $r_1 + r_2 + 2 \le \mu$.

2. **Shift Invariance, Proposition 3.34 (Modular Triangle Bound), Erratum & Corollary 3.35**:
   - `minTensorRankDist_evalRothCode_modShift`: modular support shifts preserve
     `minTensorRankDist`.
   - `rothTriangle` ($\mathcal{T}_{x, y, \mu}$) and `modRothTriangle`
     ($\mathcal{T}^{\mathrm{mod}}_{x, y, \mu}$, cyclic shift of $\mathcal{T}_{0, 0, \mu}$).
   - `le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle` and
     `sSup_le_minTensorRankDist_evalRothCode` (Proposition 3.34), together with
     `le_minTensorRankDist_evalRothCode_of_disjoint_rothTriangle` when $x + \mu \le n + 1$ and
     $y + \mu \le n + 1$.
   - `prop3_34_clipped_triangle_counterexample`: genuine $n = 4$ counterexample to the literal
     unwrapped clipped-triangle formula $\mathcal{T}_{x, y, \mu}$ documented in
     `## Formalization Notes` of `Papers/arxiv_2604_16105/README.md`.
   - `le_minTensorRankDist_evalRothCode_product` (Corollary 3.35):
     $d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times
     \llbracket 0, \mu_2\rrbracket)) \ge 2 n - 1 - \mu_1 - \mu_2$.

## Main declarations

- `Papers.arxiv_2604_16105.le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle`
- `Papers.arxiv_2604_16105.minTensorRankDist_evalRothCode_modShift`
- `Papers.arxiv_2604_16105.rothTriangle`, `Papers.arxiv_2604_16105.modRothTriangle`
- `Papers.arxiv_2604_16105.le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle`,
  `Papers.arxiv_2604_16105.sSup_le_minTensorRankDist_evalRothCode`,
  `Papers.arxiv_2604_16105.le_minTensorRankDist_evalRothCode_of_disjoint_rothTriangle`
- `Papers.arxiv_2604_16105.prop3_34_clipped_triangle_counterexample`
- `Papers.arxiv_2604_16105.le_minTensorRankDist_evalRothCode_product`

## Source correspondence

- Subsection 3.4 (`\label{prop:trianglesincomplement}`, lines 892–904): Proposition 3.34 and
  Corollary 3.35.

## Formalization Notes

- Proposition 3.34 (`\label{prop:trianglesincomplement}`, line 893): the literal definition of
  $\mathcal{T}_{x, y, \mu}$ omits modulo-$n$ wrap-around when $x + \mu > n + 1$ or
  $y + \mu > n + 1$; see `prop3_34_clipped_triangle_counterexample` and
  `## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`.
-/

public section

namespace Papers.arxiv_2604_16105

open scoped BigOperators

section RothTriangleBound

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma sum_pow_card_pow {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → L) :
    (∑ i ∈ s, f i) ^ (Fintype.card F ^ k) = ∑ i ∈ s, f i ^ (Fintype.card F ^ k) := by
  have h := map_sum (FiniteField.frobeniusAlgHom F L ^ k) f s
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

private lemma smul_pow_card_pow (k : ℕ) (a : F) (x : L) :
    (a • x) ^ (Fintype.card F ^ k) = a • x ^ (Fintype.card F ^ k) := by
  have h := map_smul (FiniteField.frobeniusAlgHom F L ^ k) a x
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

/-- If a sum $\sum_{j \in J} \beta_j x_j^{q^r}$ of $|J|$ Frobenius powers in $L$ vanishes for
all $0 \le r < \min(n, |J|)$, then it vanishes for all $r \in \mathbb{N}$. -/
lemma sum_mul_pow_card_pow_eq_zero_of_initial {n : ℕ}
    (α : Module.Basis (Fin n) F L) {J : Type*} [Fintype J]
    (β x : J → L)
    (hinit : ∀ r : Fin n, r.1 < Fintype.card J →
      ∑ j : J, β j * (x j) ^ (Fintype.card F ^ r.1) = 0)
    (r : ℕ) :
    ∑ j : J, β j * (x j) ^ (Fintype.card F ^ r) = 0 := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  let W : Submodule F L := Submodule.span F (Set.range x)
  let m := Module.finrank F W
  have hm_le_n : m ≤ n := by rw [← hfinL]; exact Submodule.finrank_le W
  have hm_le_J : m ≤ Fintype.card J := by
    calc m ≤ (Set.range x).toFinset.card := finrank_span_le_card (Set.range x)
      _ ≤ Fintype.card J := by rw [Set.toFinset_range]; exact Finset.card_image_le
  let bW : Module.Basis (Fin m) F W := Module.finBasis F W
  let w : Fin m → L := fun t ↦ (bW t : L)
  have hw_li : LinearIndependent F w := bW.linearIndependent.map' W.subtype W.ker_subtype
  have hx_mem : ∀ j : J, x j ∈ W := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  let a : J → Fin m → F := fun j t ↦ bW.repr ⟨x j, hx_mem j⟩ t
  have hx_eq : ∀ j : J, x j = ∑ t : Fin m, a j t • w t := fun j ↦ by
    have h := congr_arg Subtype.val (bW.sum_repr ⟨x j, hx_mem j⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  have hsum_rewrite : ∀ k : ℕ,
      ∑ j : J, β j * (x j) ^ (Fintype.card F ^ k) =
        ∑ t : Fin m, (∑ j : J, algebraMap F L (a j t) * β j) *
          (w t) ^ (Fintype.card F ^ k) := fun k ↦ by
    have hstep : ∀ j : J,
        β j * (x j) ^ (Fintype.card F ^ k) =
          ∑ t : Fin m, (algebraMap F L (a j t) * β j) * (w t) ^ (Fintype.card F ^ k) := fun j ↦ by
      conv_lhs => rw [hx_eq j]
      rw [sum_pow_card_pow Finset.univ k (fun t ↦ a j t • w t), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_pow_card_pow k (a j t) (w t), Algebra.smul_def]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_mul]
  let c : Fin m → L := fun t ↦ ∑ j : J, algebraMap F L (a j t) * β j
  rcases exists_mul_eq_one_mooreSubmatrix hw_li with ⟨B, hMB⟩
  have hvec : Matrix.vecMul c (mooreSubmatrix (F := F) w) = 0 := by
    ext r₀
    simp only [Matrix.vecMul, dotProduct, mooreSubmatrix_apply, Pi.zero_apply]
    have h1 := hinit ⟨r₀.1, Nat.lt_of_lt_of_le r₀.2 hm_le_n⟩ (Nat.lt_of_lt_of_le r₀.2 hm_le_J)
    rwa [hsum_rewrite r₀.1] at h1
  have hc0 : c = 0 := by
    rw [← Matrix.vecMul_one c, ← hMB, ← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]
  rw [hsum_rewrite r]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hct : c t = 0 := congr_fun hc0 t
  dsimp only [c] at hct; rw [hct, zero_mul]

/-- If $K_{r_1, r_2} = \sum_{\ell \in I} \gamma_\ell u_\ell^{q^{r_1}} v_\ell^{q^{r_2}}$ vanishes
for all $(r_1, r_2) \in (\mathrm{Fin}\,n)^2$ with $r_1 + r_2 < |I|$, then $K = 0$. -/
lemma bilingualMoore_eq_zero_of_vanishing_triangle {n : ℕ}
    (α : Module.Basis (Fin n) F L) {R : ℕ}
    (γ u v : Fin R → L)
    (hvan : ∀ r₁ r₂ : Fin n, r₁.1 + r₂.1 < R →
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) = 0) :
    ∀ r₁ r₂ : Fin n,
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) = 0 := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  rcases exists_linearIndependent F (Set.range u) with ⟨B, hB_sub, hB_span, hB_li⟩
  have hB_fin : B.Finite := Set.Finite.subset (Set.finite_range u) hB_sub
  let B_finset : Finset L := hB_fin.toFinset
  choose idx hidx using fun b : B_finset ↦ hB_sub (hB_fin.mem_toFinset.mp b.2)
  have hidx_inj : Function.Injective idx := fun b₁ b₂ h ↦ by ext; rw [← hidx b₁, ← hidx b₂, h]
  let d := B_finset.card
  let eB : Fin d ≃ B_finset := (Fintype.equivFinOfCardEq (Fintype.card_coe B_finset)).symm
  let s : Fin d ↪ Fin R := ⟨idx ∘ eB, hidx_inj.comp eB.injective⟩
  have hd_le_R : d ≤ R := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective s s.injective
  let w : Fin d → L := u ∘ s
  have hw_eq : ∀ t : Fin d, w t = (eB t).1 := fun t ↦ hidx (eB t)
  have hw_li : LinearIndependent F w := by
    convert hB_li.comp (fun t : Fin d ↦ ⟨(eB t).1, hB_fin.mem_toFinset.mp (eB t).2⟩)
      (fun t₁ t₂ h ↦ eB.injective (Subtype.ext (Subtype.mk.inj h)))
    ext t; exact hw_eq t
  let U : Submodule F L := Submodule.span F (Set.range w)
  have hU_eq : U = Submodule.span F (Set.range u) := by
    have hrange : Set.range w = B := by
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, hw_eq t]; exact hB_fin.mem_toFinset.mp (eB t).2,
        fun hx ↦ ⟨eB.symm ⟨x, hB_fin.mem_toFinset.mpr hx⟩, by rw [hw_eq, Equiv.apply_symm_apply]⟩⟩
    change Submodule.span F (Set.range w) = _; rw [hrange, hB_span]
  let bU : Module.Basis (Fin d) F U := Module.Basis.span hw_li
  have hbU : ∀ t : Fin d, ((bU t : U) : L) = w t := fun t ↦ by
    dsimp only [bU]; exact congr_arg Subtype.val (Module.Basis.span_apply hw_li t)
  have hd_le_n : d ≤ n := by
    have h1 : Module.finrank F U = d := by rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
    rw [← h1, ← hfinL]; exact Submodule.finrank_le U
  have hu_mem : ∀ ℓ : Fin R, u ℓ ∈ U := fun ℓ ↦ by rw [hU_eq]; exact Submodule.subset_span ⟨ℓ, rfl⟩
  let c : Fin R → Fin d → F := fun ℓ t ↦ bU.repr ⟨u ℓ, hu_mem ℓ⟩ t
  have hu_expand : ∀ ℓ : Fin R, u ℓ = ∑ t : Fin d, c ℓ t • w t := fun ℓ ↦ by
    have h := congr_arg Subtype.val (bU.sum_repr ⟨u ℓ, hu_mem ℓ⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbU] at h
    exact h
  have hc_on_s : ∀ t₁ t₂ : Fin d, c (s t₁) t₂ = if t₁ = t₂ then 1 else 0 := fun t₁ t₂ ↦ by
    have h1 : (⟨u (s t₁), hu_mem (s t₁)⟩ : U) = bU t₁ := by
      apply Subtype.ext; exact (hbU t₁).symm
    dsimp only [c]; rw [h1, bU.repr_self, Finsupp.single_apply]
  let P : Fin d → ℕ → L := fun t r₂ ↦
    ∑ ℓ : Fin R, (algebraMap F L (c ℓ t) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂)
  have hK_eq : ∀ r₁ r₂ : Fin n,
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) =
      ∑ t : Fin d, P t r₂.1 * (w t) ^ (Fintype.card F ^ r₁.1) := fun r₁ r₂ ↦ by
    have hstep : ∀ ℓ : Fin R,
        γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) * (v ℓ) ^ (Fintype.card F ^ r₂.1) =
        ∑ t : Fin d, ((algebraMap F L (c ℓ t) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂.1)) *
          (w t) ^ (Fintype.card F ^ r₁.1) := fun ℓ ↦ by
      conv_lhs => rw [hu_expand ℓ]
      rw [sum_pow_card_pow Finset.univ r₁.1 (fun t ↦ c ℓ t • w t),
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_pow_card_pow r₁.1 (c ℓ t) (w t), Algebra.smul_def]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_mul]
  rcases exists_mul_eq_one_mooreSubmatrix hw_li with ⟨BM, hMB⟩
  have hP_init : ∀ (r₂ : Fin n) (t : Fin d), r₂.1 < R - d + 1 → P t r₂.1 = 0 :=
    fun r₂ t hr₂ ↦ by
      have hvec : Matrix.vecMul (fun t' ↦ P t' r₂.1) (mooreSubmatrix (F := F) w) = 0 := by
        ext t'
        simp only [Matrix.vecMul, dotProduct, mooreSubmatrix_apply, Pi.zero_apply]
        have hr₁_lt : t'.1 < n := Nat.lt_of_lt_of_le t'.2 hd_le_n
        have hsum_lt : (⟨t'.1, hr₁_lt⟩ : Fin n).1 + r₂.1 < R := by dsimp only; omega
        have h1 := hvan ⟨t'.1, hr₁_lt⟩ r₂ hsum_lt
        rwa [hK_eq ⟨t'.1, hr₁_lt⟩ r₂] at h1
      have hP0 : (fun t' ↦ P t' r₂.1) = 0 := by
        rw [← Matrix.vecMul_one (fun t' ↦ P t' r₂.1), ← hMB, ← Matrix.vecMul_vecMul, hvec,
          Matrix.zero_vecMul]
      exact congr_fun hP0 t
  have hP_all : ∀ (t : Fin d) (r₂ : Fin n), P t r₂.1 = 0 := fun t r₂ ↦ by
    let S_img : Finset (Fin R) := Finset.univ.map s
    let J_t : Finset (Fin R) := insert (s t) (Finset.univ \ S_img)
    have hcard_Jt : J_t.card ≤ R - d + 1 := by
      have hcard_compl : (Finset.univ \ S_img).card = R - d := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        simp [S_img]
      calc J_t.card
        _ ≤ (Finset.univ \ S_img).card + 1 := Finset.card_insert_le _ _
        _ = R - d + 1 := by rw [hcard_compl]
    have hP_eq_Jt : ∀ k : ℕ,
        P t k = ∑ j : J_t, ((algebraMap F L (c j.1 t) * γ j.1) *
          (v j.1) ^ (Fintype.card F ^ k)) := fun k ↦ by
      dsimp only [P]
      rw [Finset.sum_coe_sort J_t (fun ℓ ↦ (algebraMap F L (c ℓ t) * γ ℓ) *
        (v ℓ) ^ (Fintype.card F ^ k))]
      symm; refine Finset.sum_subset (Finset.subset_univ J_t) fun ℓ _ hℓ ↦ ?_
      have hnot_compl : ℓ ∈ S_img := by
        by_contra hnot
        exact hℓ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
      rcases Finset.mem_map.mp hnot_compl with ⟨t', _, rfl⟩
      have hne : t' ≠ t := fun h ↦ hℓ (by rw [h]; exact Finset.mem_insert_self _ _)
      simp [hc_on_s t' t, hne]
    rw [hP_eq_Jt r₂.1]
    refine sum_mul_pow_card_pow_eq_zero_of_initial α
      (fun j : J_t ↦ algebraMap F L (c j.1 t) * γ j.1) (fun j : J_t ↦ v j.1)
      (fun r hr ↦ ?_) r₂.1
    rw [Fintype.card_coe] at hr
    rw [← hP_eq_Jt r.1]
    exact hP_init r t (Nat.lt_of_lt_of_le hr hcard_Jt)
  intro r₁ r₂; rw [hK_eq r₁ r₂]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hP_all t r₂, zero_mul]

/-- Under $I_2^{-1}(T) = M(\alpha^\perp) T M(\alpha^\perp)^\top$, a scaled outer-product matrix
$\gamma (a^\top b)$ transforms into $(\gamma u^{q^{r_1}} v^{q^{r_2}})_{r_1, r_2}$. -/
lemma isoI2_symm_scaleBaseMatrix_outerMatrix {n : ℕ}
    (α : Module.Basis (Fin n) F L) (γ : L) (a b : Fin n → F) (r₁ r₂ : Fin n) :
    (isoI2 α).symm (scaleBaseMatrix γ (outerMatrix a b)) r₁ r₂ =
      γ * (∑ i₁ : Fin n, a i₁ • dualBasis α i₁) ^ (Fintype.card F ^ r₁.1) *
        (∑ i₂ : Fin n, b i₂ • dualBasis α i₂) ^ (Fintype.card F ^ r₂.1) := by
  have hu : (∑ i₁ : Fin n, a i₁ • dualBasis α i₁) ^ (Fintype.card F ^ r₁.1) =
      ∑ i₁ : Fin n, algebraMap F L (a i₁) * (dualBasis α i₁) ^ (Fintype.card F ^ r₁.1) := by
    rw [sum_pow_card_pow Finset.univ r₁.1]
    exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [smul_pow_card_pow, Algebra.smul_def]
  have hv : (∑ i₂ : Fin n, b i₂ • dualBasis α i₂) ^ (Fintype.card F ^ r₂.1) =
      ∑ i₂ : Fin n, algebraMap F L (b i₂) * (dualBasis α i₂) ^ (Fintype.card F ^ r₂.1) := by
    rw [sum_pow_card_pow Finset.univ r₂.1]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [smul_pow_card_pow, Algebra.smul_def]
  rw [hu, hv]
  simp only [isoI2_symm_apply, Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply,
    scaleBaseMatrix_apply, outerMatrix_apply, Algebra.smul_def, map_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring

/-- Roth's tensor-rank lower bound (`ROTHTensorCodesForRankMetric`, Theorem 5):
if $\mathcal{S} \subseteq (\mathrm{Fin}\,n)^2$ is disjoint from
$\{(r_1, r_2) \in (\mathrm{Fin}\,n)^2 \mid r_1 + r_2 + 2 \le \mu\}$, then every non-zero codeword
$C \in \mathcal{C}_\alpha(\mathcal{S})$ satisfies $\mathrm{trank}_F(C) \ge \mu$. -/
theorem le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (μ : ℕ)
    (hdisj : ∀ s ∈ S, ¬ (s.1.1 + s.2.1 + 2 ≤ μ))
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S) (hCne : C ≠ 0) :
    μ ≤ matrixTensorRank F C := by
  by_contra hlt
  have hR_lt : matrixTensorRank F C < μ := not_le.mp hlt
  let R := matrixTensorRank F C
  rcases hasMatrixTensorRankLe_matrixTensorRank (F := F) C with ⟨a, b, γ, hC_decomp⟩
  let u : Fin R → L := fun ℓ ↦ ∑ i₁ : Fin n, a ℓ i₁ • dualBasis α i₁
  let v : Fin R → L := fun ℓ ↦ ∑ i₂ : Fin n, b ℓ i₂ • dualBasis α i₂
  have hK_entry : ∀ r₁ r₂ : Fin n,
      (isoI2 α).symm C r₁ r₂ =
        ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
          (v ℓ) ^ (Fintype.card F ^ r₂.1) := fun r₁ r₂ ↦ by
    conv_lhs => rw [hC_decomp]
    rw [map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦
      isoI2_symm_scaleBaseMatrix_outerMatrix α (γ ℓ) (a ℓ) (b ℓ) r₁ r₂
  have hK_mem := (mem_evalRothCode_iff_symm_isoI2 α S C).mp hC
  have hvan : ∀ r₁ r₂ : Fin n, r₁.1 + r₂.1 < R →
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) = 0 := fun r₁ r₂ hr ↦ by
    rw [← hK_entry r₁ r₂]
    refine hK_mem r₁ r₂ fun hs ↦ hdisj (r₁, r₂) hs ?_
    change r₁.1 + r₂.1 + 2 ≤ μ; omega
  have hall := bilingualMoore_eq_zero_of_vanishing_triangle α γ u v hvan
  have hK0 : (isoI2 α).symm C = 0 := by
    ext r₁ r₂; rw [hK_entry r₁ r₂, hall r₁ r₂, Matrix.zero_apply]
  exact hCne ((isoI2 α).symm.injective (by simpa using hK0))

/-- Modular translation of $\mathcal{S}$ preserves minimum tensor-rank distance
(Proposition 3.15 + Lemma 3.24). -/
theorem minTensorRankDist_evalRothCode_modShift {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (r₁ r₂ : ℤ) :
    minTensorRankDist F (evalRothCode α (modShiftSupport S r₁ r₂)) =
      minTensorRankDist F (evalRothCode α S) := by
  rcases evalRothCode_modShift α S r₁ r₂ with ⟨P, Q, hPQ⟩
  have hMem : ∀ M : Matrix (Fin n) (Fin n) L,
      M ∈ evalRothCode α (modShiftSupport S r₁ r₂) ↔
        ∃ A ∈ evalRothCode α S,
          (P.val.map (algebraMap F L)) * A * (Q.val.map (algebraMap F L)) = M := by
    intro M
    change M ∈ (evalRothCode α (modShiftSupport S r₁ r₂) : Set _) ↔ _
    rw [hPQ]; rfl
  rw [minTensorRankDist_def, minTensorRankDist_def]; congr 1; ext d
  change (∃ A ∈ evalRothCode α (modShiftSupport S r₁ r₂), _) ↔ _
  simp only [hMem]
  have hdist : ∀ A B : Matrix (Fin n) (Fin n) L,
      matrixTensorRankDist F
        ((P.val.map (algebraMap F L)) * A * (Q.val.map (algebraMap F L)))
        ((P.val.map (algebraMap F L)) * B * (Q.val.map (algebraMap F L))) =
      matrixTensorRankDist F A B := fun A B ↦ by
    rw [matrixTensorRankDist_def, matrixTensorRankDist_def, ← Matrix.sub_mul, ← Matrix.mul_sub,
      matrixTensorRank_units_mul_eq (A - B) P Q]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hAB, hd⟩
    exact ⟨A, hA, B, hB, fun h ↦ hAB (by rw [h]), (hdist A B).symm.trans hd⟩
  · rintro ⟨A, hA, B, hB, hAB, hd⟩
    refine ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, fun hEq ↦ hAB ?_, (hdist A B).trans hd⟩
    rw [← units_map_inv_mul_cancel A P Q, ← units_map_inv_mul_cancel B P Q, hEq]

/-- The triangle $\mathcal{T}_{x, y, \mu}$ defined in Proposition 3.34:
$\{(r_1, r_2) \in (\mathrm{Fin}\,n)^2 \mid
  r_1 \ge x,\; r_2 \ge y,\; r_1 + r_2 + 2 \le \mu + x + y\}$. -/
def rothTriangle {n : ℕ} (x y : Fin n) (μ : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun r : Fin n × Fin n ↦
    x.1 ≤ r.1.1 ∧ y.1 ≤ r.2.1 ∧ r.1.1 + r.2.1 + 2 ≤ μ + x.1 + y.1

theorem rothTriangle_def {n : ℕ} (x y : Fin n) (μ : ℕ) :
    rothTriangle x y μ = Finset.univ.filter (fun r : Fin n × Fin n ↦
      x.1 ≤ r.1.1 ∧ y.1 ≤ r.2.1 ∧ r.1.1 + r.2.1 + 2 ≤ μ + x.1 + y.1) := by rfl

@[simp, grind =] lemma mem_rothTriangle {n : ℕ} (x y : Fin n) (μ : ℕ) (r : Fin n × Fin n) :
    r ∈ rothTriangle x y μ ↔ x.1 ≤ r.1.1 ∧ y.1 ≤ r.2.1 ∧ r.1.1 + r.2.1 + 2 ≤ μ + x.1 + y.1 := by
  simp [rothTriangle_def]

/-- The modularly translated Roth triangle $\mathcal{T}^{\mathrm{mod}}_{x, y, \mu}$, defined as the
modular shift by $(x, y) \bmod n$ of $\mathcal{T}_{0, 0, \mu}$. -/
def modRothTriangle {n : ℕ} [NeZero n] (x y : Fin n) (μ : ℕ) : Finset (Fin n × Fin n) :=
  modShiftSupport (rothTriangle (0 : Fin n) (0 : Fin n) μ) x.1 y.1

theorem modRothTriangle_def {n : ℕ} [NeZero n] (x y : Fin n) (μ : ℕ) :
    modRothTriangle x y μ =
      modShiftSupport (rothTriangle (0 : Fin n) (0 : Fin n) μ) x.1 y.1 := by rfl

/-- Helper lemma: shifting an index $s \in \mathrm{Fin}\,n$ by $n - x$ and then by $+x$ modulo $n$
returns $s$. -/
private lemma mod_sub_add_cancel {n : ℕ} (s x : Fin n) :
    ((s.1 + (n - x.1)) % n + x.1) % n = s.1 := by
  have hx : n - x.1 + x.1 = n := Nat.sub_add_cancel (le_of_lt x.2)
  rw [Nat.mod_add_mod, Nat.add_assoc, hx, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]

/-- When $(x, y) = (0, 0)$, `modRothTriangle 0 0 μ` and `rothTriangle 0 0 μ` coincide. -/
@[simp, grind =] lemma modRothTriangle_zero {n : ℕ} [NeZero n] (μ : ℕ) :
    modRothTriangle (0 : Fin n) (0 : Fin n) μ = rothTriangle (0 : Fin n) (0 : Fin n) μ := by
  ext ⟨r₁, r₂⟩
  rw [modRothTriangle_def, mem_modShiftSupport]
  have hmod0 : (((0 : Fin n).1 : ℤ) % (n : ℤ)).toNat = 0 := by simp
  simp only [hmod0, add_zero]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs, hEq⟩
    have hr₁ : s₁ = r₁ := by
      ext; simpa [Nat.mod_eq_of_lt s₁.2] using congrArg Fin.val (Prod.mk.inj hEq).1
    have hr₂ : s₂ = r₂ := by
      ext; simpa [Nat.mod_eq_of_lt s₂.2] using congrArg Fin.val (Prod.mk.inj hEq).2
    rwa [← hr₁, ← hr₂]
  · intro hr
    refine ⟨(r₁, r₂), hr, ?_⟩
    ext <;> simp [Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2]

/-- When $x + \mu \le n + 1$ and $y + \mu \le n + 1$ (no modular wrap-around across the boundary of
$\llbracket 0, n - 1 \rrbracket^2$), `modRothTriangle x y μ` equals `rothTriangle x y μ`. -/
lemma modRothTriangle_eq_rothTriangle {n : ℕ} [NeZero n] (x y : Fin n) (μ : ℕ)
    (hx : x.1 + μ ≤ n + 1) (hy : y.1 + μ ≤ n + 1) :
    modRothTriangle x y μ = rothTriangle x y μ := by
  have hxmod : ((x.1 : ℤ) % (n : ℤ)).toNat = x.1 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt x.2, Int.toNat_natCast]
  have hymod : ((y.1 : ℤ) % (n : ℤ)).toNat = y.1 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt y.2, Int.toNat_natCast]
  ext ⟨r₁, r₂⟩
  rw [modRothTriangle_def, mem_modShiftSupport, mem_rothTriangle]
  simp only [mem_rothTriangle, Fin.val_zero, zero_le, add_zero, true_and, hxmod, hymod]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hsum, hEq⟩
    dsimp only at hsum
    have hs1_lt : s₁.1 + x.1 < n := by omega
    have hs2_lt : s₂.1 + y.1 < n := by omega
    rcases Prod.mk.inj hEq with ⟨hr₁, hr₂⟩
    have hr₁_val : r₁.1 = s₁.1 + x.1 := by
      have := (congr_arg Fin.val hr₁).symm; dsimp only at this
      rwa [Nat.mod_eq_of_lt hs1_lt] at this
    have hr₂_val : r₂.1 = s₂.1 + y.1 := by
      have := (congr_arg Fin.val hr₂).symm; dsimp only at this
      rwa [Nat.mod_eq_of_lt hs2_lt] at this
    omega
  · rintro ⟨hxr₁, hyr₂, hsum⟩
    have h1_lt : r₁.1 - x.1 < n := by omega
    have h2_lt : r₂.1 - y.1 < n := by omega
    have hsum' : (r₁.1 - x.1) + (r₂.1 - y.1) + 2 ≤ μ := by omega
    refine ⟨(⟨r₁.1 - x.1, h1_lt⟩, ⟨r₂.1 - y.1, h2_lt⟩), hsum', ?_⟩
    ext <;> dsimp only
    · rw [Nat.sub_add_cancel hxr₁, Nat.mod_eq_of_lt r₁.2]
    · rw [Nat.sub_add_cancel hyr₂, Nat.mod_eq_of_lt r₂.2]

/-- Proposition 3.34 (`\label{prop:trianglesincomplement}`, modular shift triangle form):
for a non-empty $\mathcal{S} \subseteq (\mathrm{Fin}\,n)^2$, if
$\mathcal{T}^{\mathrm{mod}}_{x, y, \mu} \cap \mathcal{S} = \emptyset$, then
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge \mu$. -/
theorem le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (hS : S.Nonempty)
    (x y : Fin n) (μ : ℕ) (hdisj : Disjoint (modRothTriangle x y μ) S) :
    μ ≤ minTensorRankDist F (evalRothCode α S) := by
  let rx : ℕ := (n - x.1) % n
  let ry : ℕ := (n - y.1) % n
  let S' := modShiftSupport S (rx : ℤ) (ry : ℤ)
  have hS' : S'.Nonempty := by
    rcases hS with ⟨s₀, hs₀⟩
    exact ⟨_, (mem_modShiftSupport S _ _ _).mpr ⟨s₀, hs₀, rfl⟩⟩
  rw [← minTensorRankDist_evalRothCode_modShift α S (rx : ℤ) (ry : ℤ)]
  rw [le_minTensorRankDist_iff (evalRothCode α S') (exists_ne_zero_mem_evalRothCode α S' hS')]
  intro C' hC' hC'ne
  refine le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle α S' μ ?_ hC' hC'ne
  intro s' hs' hle
  rcases (mem_modShiftSupport S _ _ s').mp hs' with ⟨⟨s₁, s₂⟩, hs, rfl⟩
  have hxmod : ((rx : ℤ) % (n : ℤ)).toNat = rx := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos n)), Int.toNat_natCast]
  have hymod : ((ry : ℤ) % (n : ℤ)).toNat = ry := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos n)), Int.toNat_natCast]
  dsimp only at hle
  rw [hxmod, hymod] at hle
  have hs'_mem_T0 : (⟨(s₁.1 + rx) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
      ⟨(s₂.1 + ry) % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∈
      rothTriangle (0 : Fin n) (0 : Fin n) μ := by
    rw [mem_rothTriangle]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by simpa only [Fin.val_zero, add_zero] using hle⟩
  have hmodx : ((x.1 : ℤ) % (n : ℤ)).toNat = x.1 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt x.2, Int.toNat_natCast]
  have hmody : ((y.1 : ℤ) % (n : ℤ)).toNat = y.1 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt y.2, Int.toNat_natCast]
  have hs_mem_Tmod : (s₁, s₂) ∈ modRothTriangle x y μ := by
    rw [modRothTriangle_def, mem_modShiftSupport]
    refine ⟨_, hs'_mem_T0, ?_⟩
    ext <;> dsimp only <;> [rw [hmodx]; rw [hmody]]
    · simpa only [rx, Nat.mod_add_mod, Nat.add_mod_mod] using mod_sub_add_cancel s₁ x
    · simpa only [ry, Nat.mod_add_mod, Nat.add_mod_mod] using mod_sub_add_cancel s₂ y
  exact Finset.disjoint_left.mp hdisj hs_mem_Tmod hs

/-- Proposition 3.34 (`\label{prop:trianglesincomplement}`, maximum form):
for a non-empty $\mathcal{S} \subseteq (\mathrm{Fin}\,n)^2$,
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge
  \max \{\mu \in \llbracket 0, n-1\rrbracket \mid \exists x, y \in \mathrm{Fin}\,n,\;
    \mathcal{T}^{\mathrm{mod}}_{x, y, \mu} \cap \mathcal{S} = \emptyset\}$. -/
theorem sSup_le_minTensorRankDist_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    sSup {μ : ℕ | μ < n ∧ ∃ x y : Fin n, Disjoint (modRothTriangle x y μ) S} ≤
      minTensorRankDist F (evalRothCode α S) := by
  refine csSup_le ?_ ?_
  · refine ⟨0, Nat.zero_lt_of_ne_zero (NeZero.ne n), (0 : Fin n), (0 : Fin n), ?_⟩
    exact Finset.disjoint_left.mpr fun r hr _ ↦ by
      rw [modRothTriangle_def, mem_modShiftSupport] at hr
      rcases hr with ⟨s, hs, _⟩
      rw [mem_rothTriangle] at hs; omega
  · rintro μ ⟨_, x, y, hdisj⟩
    exact le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle α S hS x y μ hdisj

/-- Proposition 3.34 (`\label{prop:trianglesincomplement}`, unclipped triangle form):
when $x + \mu \le n + 1$ and $y + \mu \le n + 1$ (in particular when $x = 0, y = 0$),
if $\mathcal{T}_{x, y, \mu} \cap \mathcal{S} = \emptyset$, then
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge \mu$. -/
theorem le_minTensorRankDist_evalRothCode_of_disjoint_rothTriangle {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (hS : S.Nonempty)
    (x y : Fin n) (μ : ℕ) (hx : x.1 + μ ≤ n + 1) (hy : y.1 + μ ≤ n + 1)
    (hdisj : Disjoint (rothTriangle x y μ) S) :
    μ ≤ minTensorRankDist F (evalRothCode α S) := by
  rw [← modRothTriangle_eq_rothTriangle x y μ hx hy] at hdisj
  exact le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle α S hS x y μ hdisj

/-- Counterexample showing that without modular wrap-around in $\mathcal{T}_{x, y, \mu}$,
the literal clipped set $\mathcal{T}_{3, 3, 3} = \{(3, 3)\} \subseteq (\mathrm{Fin}\,4)^2$ is
disjoint from $\mathcal{S} = \llbracket 0, 2 \rrbracket \times \llbracket 0, 3 \rrbracket$, while
$\mathcal{C}_\alpha(\mathcal{S})$ has minimum tensor-rank distance at most $2 < 3$. -/
theorem prop3_34_clipped_triangle_counterexample
    (α : Module.Basis (Fin 4) F L) :
    let S : Finset (Fin 4 × Fin 4) := finIic 2 ×ˢ Finset.univ
    S.Nonempty ∧
      Disjoint (rothTriangle (3 : Fin 4) (3 : Fin 4) 3) S ∧
      ∃ C ∈ evalRothCode α S, C ≠ 0 ∧ matrixTensorRank F C ≤ 2 := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro S
  refine ⟨⟨(0, 0), Finset.mem_product.mpr
    ⟨(mem_finIic _ _).mpr (Nat.zero_le _), Finset.mem_univ _⟩⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro r hr hs
    rw [mem_rothTriangle] at hr
    simp only [S, Finset.mem_product, mem_finIic, Finset.mem_univ, and_true] at hs
    have : r.1.1 ≤ 2 := hs
    have : 3 ≤ r.1.1 := hr.1
    omega
  · let u₀ : L := dualBasis α 0
    let u₁ : L := dualBasis α 1
    let γ₀ : L := u₁ ^ (Fintype.card F ^ 3)
    let γ₁ : L := - (u₀ ^ (Fintype.card F ^ 3))
    let a : Fin 2 → Fin 4 → F := ![Pi.single 0 1, Pi.single 1 1]
    let b : Fin 2 → Fin 4 → F := ![Pi.single 0 1, Pi.single 0 1]
    let γ : Fin 2 → L := ![γ₀, γ₁]
    let C : Matrix (Fin 4) (Fin 4) L :=
      ∑ r : Fin 2, scaleBaseMatrix (γ r) (outerMatrix (a r) (b r))
    have hu₀ : ∑ i₁ : Fin 4, a 0 i₁ • dualBasis α i₁ = u₀ := by simp [a, u₀]
    have hu₁ : ∑ i₁ : Fin 4, a 1 i₁ • dualBasis α i₁ = u₁ := by simp [a, u₁]
    have hv₀ : ∑ i₂ : Fin 4, b 0 i₂ • dualBasis α i₂ = u₀ := by simp [b, u₀]
    have hv₁ : ∑ i₂ : Fin 4, b 1 i₂ • dualBasis α i₂ = u₀ := by simp [b, u₀]
    have hK_entry : ∀ r₁ r₂ : Fin 4,
        (isoI2 α).symm C r₁ r₂ =
          (γ₀ * u₀ ^ (Fintype.card F ^ r₁.1) + γ₁ * u₁ ^ (Fintype.card F ^ r₁.1)) *
            u₀ ^ (Fintype.card F ^ r₂.1) := fun r₁ r₂ ↦ by
      dsimp only [C]
      rw [map_sum, Matrix.sum_apply, Fin.sum_univ_two,
        isoI2_symm_scaleBaseMatrix_outerMatrix, isoI2_symm_scaleBaseMatrix_outerMatrix,
        hu₀, hu₁, hv₀, hv₁]
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hC_mem : C ∈ evalRothCode α S := by
      rw [mem_evalRothCode_iff_symm_isoI2]
      intro s₁ s₂ hs
      simp only [S, Finset.mem_product, mem_finIic, Finset.mem_univ, and_true] at hs
      have hs1 : s₁.1 = 3 := by omega
      have hK := hK_entry s₁ s₂
      rw [hs1] at hK; rw [hK]
      dsimp only [γ₀, γ₁]; ring
    have hC_ne : C ≠ 0 := fun hC0 ↦ by
      have hK00 : (isoI2 α).symm C 0 0 = 0 := by rw [hC0, map_zero, Matrix.zero_apply]
      rw [hK_entry 0 0] at hK00
      simp only [Fin.val_zero, pow_zero, pow_one] at hK00
      have hu0_ne : u₀ ≠ 0 := (dualBasis α).ne_zero 0
      have hsum0 : γ₀ * u₀ + γ₁ * u₁ = 0 := (mul_eq_zero.mp hK00).resolve_right hu0_ne
      have hpow4 : ∀ z : L, z ^ (Fintype.card F ^ 4) = z := fun z ↦ by
        have h := pow_card_pow_mod_eq α z 4
        have hmod : 4 % 4 = 0 := rfl
        rw [hmod, pow_zero, pow_one] at h; exact h
      have heq1 : u₁ ^ (Fintype.card F ^ 3) * u₀ = u₀ ^ (Fintype.card F ^ 3) * u₁ := by
        dsimp only [γ₀, γ₁] at hsum0; linear_combination hsum0
      have heq2 := congr_arg (fun z : L ↦ z ^ Fintype.card F) heq1
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show Fintype.card F ^ 3 * Fintype.card F = Fintype.card F ^ 4 by ring,
        hpow4 u₁, hpow4 u₀] at heq2
      have hdiv_fix : frobEquiv (F := F) (u₁ * u₀⁻¹) = u₁ * u₀⁻¹ := by
        rw [frobEquiv_apply, mul_pow, inv_pow]
        have hu0q_ne : u₀ ^ Fintype.card F ≠ 0 := pow_ne_zero _ hu0_ne
        calc u₁ ^ Fintype.card F * (u₀ ^ Fintype.card F)⁻¹
          _ = u₀⁻¹ * (u₀ * u₁ ^ Fintype.card F) * (u₀ ^ Fintype.card F)⁻¹ := by
              rw [inv_mul_cancel_left₀ hu0_ne]
          _ = u₀⁻¹ * (u₁ * u₀ ^ Fintype.card F) * (u₀ ^ Fintype.card F)⁻¹ := by rw [← heq2]
          _ = u₁ * u₀⁻¹ * (u₀ ^ Fintype.card F * (u₀ ^ Fintype.card F)⁻¹) := by ring
          _ = u₁ * u₀⁻¹ := by rw [mul_inv_cancel₀ hu0q_ne, mul_one]
      rcases (frobEquiv_fixed_iff_mem_range (u₁ * u₀⁻¹)).mp hdiv_fix with ⟨c, hc⟩
      have hu1_eq : u₁ = c • u₀ := by
        rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ hu0_ne, mul_one]
      have hrel : (Finsupp.single (1 : Fin 4) (1 : F) - Finsupp.single (0 : Fin 4) c) = 0 := by
        apply (dualBasis α).linearIndependent
        simp [Finsupp.linearCombination_single, u₀, u₁, hu1_eq]
      have h10 : (Finsupp.single (1 : Fin 4) (1 : F) - Finsupp.single (0 : Fin 4) c) 1 = 0 := by
        rw [hrel]; rfl
      simp at h10
    exact ⟨C, hC_mem, hC_ne, matrixTensorRank_le_of_hasMatrixTensorRankLe ⟨a, b, γ, rfl⟩⟩

/-- Corollary 3.35: for $\mu_1, \mu_2 \in \mathrm{Fin}\,n$ and
$\mathcal{S} = \llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket$,
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge 2 n - 1 - \mu_1 - \mu_2$. -/
theorem le_minTensorRankDist_evalRothCode_product {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : Fin n) :
    2 * n - 1 - μ₁.1 - μ₂.1 ≤
      minTensorRankDist F (evalRothCode α (finIic μ₁.1 ×ˢ finIic μ₂.1)) := by
  let S : Finset (Fin n × Fin n) := finIic μ₁.1 ×ˢ finIic μ₂.1
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨(mem_finIic _ _).mpr (Nat.zero_le _), (mem_finIic _ _).mpr (Nat.zero_le _)⟩⟩
  let r₁ : ℕ := n - 1 - μ₁.1
  let r₂ : ℕ := n - 1 - μ₂.1
  let S' := modShiftSupport S r₁ r₂
  have hS' : S'.Nonempty := by
    rcases hS with ⟨s₀, hs₀⟩
    exact ⟨_, (mem_modShiftSupport S r₁ r₂ _).mpr ⟨s₀, hs₀, rfl⟩⟩
  have hr₁_mod : ((r₁ : ℤ) % (n : ℤ)).toNat = r₁ := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt (by omega : r₁ < n), Int.toNat_natCast]
  have hr₂_mod : ((r₂ : ℤ) % (n : ℤ)).toNat = r₂ := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt (by omega : r₂ < n), Int.toNat_natCast]
  rw [← minTensorRankDist_evalRothCode_modShift α S r₁ r₂]
  rw [le_minTensorRankDist_iff (evalRothCode α S') (exists_ne_zero_mem_evalRothCode α S' hS')]
  intro C' hC' hC'ne
  refine le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle α S'
    (2 * n - 1 - μ₁.1 - μ₂.1) ?_ hC' hC'ne
  intro s' hs'
  rcases (mem_modShiftSupport S r₁ r₂ s').mp hs' with ⟨⟨s₁, s₂⟩, hs, rfl⟩
  simp only [S, Finset.mem_product, mem_finIic] at hs
  have hs1_lt : s₁.1 + r₁ < n := by omega
  have hs2_lt : s₂.1 + r₂ < n := by omega
  dsimp only
  rw [hr₁_mod, hr₂_mod, Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hs2_lt]
  omega

end RothTriangleBound

end Papers.arxiv_2604_16105
