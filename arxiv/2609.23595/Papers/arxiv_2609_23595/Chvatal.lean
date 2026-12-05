module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23595.Defs
public import Papers.arxiv_2609_23595.Fourier
public import Papers.arxiv_2609_23595.Halmos

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chvátal's Conjecture via Two-Subspace Geometry

Formalization of Section 3 and the Chvátal conjecture deduction from Section 1 of Peter Keevash's
paper *On Kahn's flow conjecture* (`arXiv:2609.23595`). All proofs use only standard Lean axioms.

## Main results
- `finrank_supportSubspace`, `starProjection_supportSubspace_apply`,
  `orthogonalProjection_fourierSubspace_apply`, `trace_compression_support_fourier`:
  explicit coordinates, dimensions, and trace for the hypercube support and Fourier subspaces.
- `trace_compression_sub_sq_eq_energy`:
  Lemma 3.1, $\mathrm{Tr}(C - C^2) = \frac{N}{2} \mathcal{E}_g(f)$.
- `finrank_support_inter_fourier_orthogonal`, `finrank_support_inter_fourier`,
  `endpoints_dimensions`:
  Proposition 3.2, $\dim(U \cap V^\perp) = |\mathcal{F} \setminus \mathcal{G}|$ and
  $\dim(U \cap V) = |\mathcal{F} \setminus \mathcal{G}^\dagger|$ for upper sets.
- `cov_ge_energy`, `cov_ge_quarter_min_inf`:
  Corollary 3.4, $\mathrm{Cov}(f, g) \ge \mathcal{E}_g(f) \ge \frac{1}{4}\min_i \mathrm{Inf}_i[f]$
  for increasing Boolean $f, g$ with $g$ antipodal.
- `chvatal_conjecture`:
  Chvátal's conjecture $|\mathcal{I}| \le \max_i |\mathcal{D}(i)|$ for every intersecting
  subfamily $\mathcal{I}$ of a downset $\mathcal{D}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators InnerProductSpace

variable {n : ℕ}

private abbrev HypE (n : ℕ) := EuclideanSpace ℝ (Finset (Fin n))

private lemma two_pow_pos' (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
private lemma two_pow_ne_zero' (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := ne_of_gt (two_pow_pos' m)

private lemma inner_hypE (φ ψ : HypE n) :
    ⟪φ, ψ⟫_ℝ = ∑ x : Finset (Fin n), φ.ofLp x * ψ.ofLp x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun x _ => by simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_hypE (φ : HypE n) :
    ‖φ‖ ^ 2 = ∑ x : Finset (Fin n), φ.ofLp x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_hypE]
  exact Finset.sum_congr rfl fun x _ => (sq (φ.ofLp x)).symm

private lemma starProjection_eq_of_mem_of_sub_mem_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) {φ ψ : E}
    (hψ : ψ ∈ K) (hsub : φ - ψ ∈ Kᗮ) : K.starProjection φ = ψ := by
  have h0 : K.starProjection (φ - ψ) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact hsub
  calc
    K.starProjection φ = K.starProjection (ψ + (φ - ψ)) := by rw [add_sub_cancel]
    _ = K.starProjection ψ + K.starProjection (φ - ψ) := map_add _ _ _
    _ = ψ := by rw [K.starProjection_eq_self_iff.mpr hψ, h0, add_zero]

/-! ### Support and Fourier Subspace Projections and Trace -/

private def supportBasisVec (F : Finset (Finset (Fin n))) (x : F) : supportSubspace F :=
  ⟨WithLp.toLp 2 fun y => if y = x.1 then (1 : ℝ) else 0, by
    rw [mem_supportSubspace]
    intro y hy
    have hne : y ≠ x.1 := fun h => hy (h ▸ x.2)
    simp [hne]⟩

private lemma supportBasisVec_orthonormal (F : Finset (Finset (Fin n))) :
    Orthonormal ℝ (supportBasisVec F) := by
  rw [orthonormal_iff_ite]
  intro x y
  change ⟪(supportBasisVec F x : HypE n), (supportBasisVec F y : HypE n)⟫_ℝ = _
  rw [inner_hypE]
  by_cases hxy : x = y
  · subst hxy; simp [supportBasisVec]
  · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : z = x.1
    · subst hzx; simp [supportBasisVec, hne]
    · simp [supportBasisVec, hzx]

private def supportOrthonormalBasis (F : Finset (Finset (Fin n))) :
    OrthonormalBasis F ℝ (supportSubspace F) := by
  refine (Module.Basis.mk (supportBasisVec_orthonormal F).linearIndependent ?_).toOrthonormalBasis
    (by rw [Module.Basis.coe_mk]; exact supportBasisVec_orthonormal F)
  intro u _
  have hu : u = ∑ x : F, (u : HypE n).ofLp x.1 • supportBasisVec F x := by
    apply Subtype.ext; ext y
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Submodule.coe_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, supportBasisVec]
    by_cases hy : y ∈ F
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · simp
      · intro b _ hb; have hne : y ≠ b.1 := fun h => hb (Subtype.ext h.symm); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [mem_supportSubspace.mp u.2 y hy]; symm
      exact Finset.sum_eq_zero fun b _ => by
        have hne : y ≠ b.1 := fun h => hy (h ▸ b.2); simp [hne]
  rw [hu]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

private lemma supportOrthonormalBasis_apply (F : Finset (Finset (Fin n))) (x : F) :
    supportOrthonormalBasis F x = supportBasisVec F x := by
  change ((Module.Basis.mk _ _).toOrthonormalBasis _ : _ → supportSubspace F) x = _
  rw [Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]

/-- The support subspace $U = \{\phi : \mathrm{supp}(\phi) \subseteq \mathcal{F}\}$ has dimension
$|\mathcal{F}|$. -/
theorem finrank_supportSubspace (F : Finset (Finset (Fin n))) :
    Module.finrank ℝ (supportSubspace F) = F.card := by
  rw [Module.finrank_eq_card_basis (supportOrthonormalBasis F).toBasis, Fintype.card_coe]

/-- Explicit coordinate formula for orthogonal projection onto `supportSubspace F`. -/
theorem starProjection_supportSubspace_apply (F : Finset (Finset (Fin n)))
    (φ : EuclideanSpace ℝ (Finset (Fin n))) (x : Finset (Fin n)) :
    ((supportSubspace F).starProjection φ).ofLp x = if x ∈ F then φ.ofLp x else 0 := by
  let ψ : HypE n := WithLp.toLp 2 (fun z => if z ∈ F then φ.ofLp z else 0)
  have hψ : ψ ∈ supportSubspace F := by
    rw [mem_supportSubspace]; intro z hz; simp [ψ, hz]
  have hsub : φ - ψ ∈ (supportSubspace F)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [inner_hypE]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ F
    · simp [ψ, hz]
    · rw [mem_supportSubspace.mp hu z hz, zero_mul]
  rw [starProjection_eq_of_mem_of_sub_mem_orth (supportSubspace F) hψ hsub]

private lemma mem_orthogonal_fourierSubspace_iff (G : Finset (Finset (Fin n))) (φ : HypE n) :
    φ ∈ (fourierSubspace G)ᗮ ↔ ∀ T ∈ G, fourierCoeff φ.ofLp T = 0 := by
  rw [fourierSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro h T hT
    have hinner := h _ (Submodule.subset_span ⟨T, hT, rfl⟩)
    rw [inner_hypE] at hinner
    rw [fourierCoeff_def, expect_def, show ∑ x, φ.ofLp x * chi T x = 0 by
      simpa [mul_comm] using hinner, zero_div]
  · intro h u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨T, hT, rfl⟩
      rw [inner_hypE]
      have h0 := h T hT
      rw [fourierCoeff_def, expect_def, div_eq_zero_iff] at h0
      simpa [mul_comm] using h0.resolve_right (two_pow_ne_zero' n)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]

private lemma mem_fourierSubspace_iff (G : Finset (Finset (Fin n))) (φ : HypE n) :
    φ ∈ fourierSubspace G ↔ ∀ T, T ∉ G → fourierCoeff φ.ofLp T = 0 := by
  constructor
  · intro hφ T hT
    rw [fourierSubspace_def] at hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨S, hS, rfl⟩; simp [fourierCoeff_chi, show S ≠ T from fun h => hT (h ▸ hS)]
    · simp [fourierCoeff_def, expect_def]
    · intro x y _ _ hx hy
      rw [show (x + y).ofLp = fun z => x.ofLp z + y.ofLp z from rfl, fourierCoeff_add, hx, hy,
        add_zero]
    · intro a x _ hx
      rw [show (a • x).ofLp = fun z => a * x.ofLp z from rfl, fourierCoeff_smul, hx, mul_zero]
  · intro hzero
    have hφ : φ = ∑ T ∈ G, fourierCoeff φ.ofLp T • WithLp.toLp 2 (chi T) := by
      ext x
      rw [WithLp.ofLp_sum, Finset.sum_apply, fourier_inversion φ.ofLp x]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      symm
      exact Finset.sum_subset (Finset.subset_univ G) fun T _ hT => by rw [hzero T hT, zero_mul]
    rw [hφ, fourierSubspace_def]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)

/-- Explicit kernel formula for orthogonal projection onto the Fourier subspace $V$:
$(Q \phi)(y) = \sum_x \widehat{1_{\mathcal{G}}}(x \triangle y) \phi(x)$. -/
theorem orthogonalProjection_fourierSubspace_apply (G : Finset (Finset (Fin n)))
    (φ : EuclideanSpace ℝ (Finset (Fin n))) (y : Finset (Fin n)) :
    ((fourierSubspace G).starProjection φ).ofLp y =
      ∑ x : Finset (Fin n), fourierCoeff (indicator G) (symmDiff x y) * φ.ofLp x := by
  let ψ : HypE n := ∑ T ∈ G, fourierCoeff φ.ofLp T • WithLp.toLp 2 (chi T)
  have hψ : ψ ∈ fourierSubspace G := by
    rw [fourierSubspace_def]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)
  have hsub : φ - ψ ∈ (fourierSubspace G)ᗮ := by
    rw [mem_orthogonal_fourierSubspace_iff]; intro S hS
    have hψ_fun : ψ.ofLp = fun x => ∑ T ∈ G, fourierCoeff φ.ofLp T * chi T x := by
      ext x; simp [ψ, WithLp.ofLp_sum, WithLp.ofLp_smul]
    have hψ_coeff : fourierCoeff ψ.ofLp S = fourierCoeff φ.ofLp S := by
      rw [hψ_fun, fourierCoeff_def,
        show (fun x => (∑ T ∈ G, fourierCoeff φ.ofLp T * chi T x) * chi S x) =
          fun x => ∑ T ∈ G, fourierCoeff φ.ofLp T * (chi T x * chi S x) from funext fun x => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring,
        expect_sum,
        show (∑ T ∈ G, expect (fun x => fourierCoeff φ.ofLp T * (chi T x * chi S x))) =
          ∑ T ∈ G, if T = S then fourierCoeff φ.ofLp T else 0 from
            Finset.sum_congr rfl fun T _ => by
              rw [expect_smul, expect_chi_mul_chi]; split_ifs <;> ring,
        Finset.sum_ite_eq']
      simp [hS]
    rw [show (φ - ψ).ofLp = fun x => φ.ofLp x - ψ.ofLp x from rfl, fourierCoeff_sub, hψ_coeff,
      sub_self]
  rw [starProjection_eq_of_mem_of_sub_mem_orth (fourierSubspace G) hψ hsub]
  simp only [ψ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    fourierCoeff_def, expect_def]
  have h1 : ∑ T ∈ G, ((∑ x : Finset (Fin n), φ.ofLp x * chi T x) / (2 : ℝ) ^ n) * chi T y =
      ∑ x : Finset (Fin n), ((∑ T ∈ G, chi T x * chi T y) / (2 : ℝ) ^ n) * φ.ofLp x := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => T ∈ G) = G := by ext T; simp
  calc
    ∑ T ∈ G, chi T x * chi T y = ∑ T ∈ G, chi (symmDiff x y) T :=
      Finset.sum_congr rfl fun T _ => by rw [chi_comm (symmDiff x y), chi_symmDiff_right]
    _ = ∑ T : Finset (Fin n), if T ∈ G then chi (symmDiff x y) T else 0 := by
      rw [← Finset.sum_filter, hfilt]
    _ = ∑ T : Finset (Fin n), indicator G T * chi (symmDiff x y) T :=
      Finset.sum_congr rfl fun T _ => by by_cases hT : T ∈ G <;> simp [indicator_apply, hT]

/-- Trace of the compression $C = PQP|_U$ for a support subspace $U$ and Fourier subspace $V$:
$\mathrm{Tr}(C) = |\mathcal{F}||\mathcal{G}| / 2^n$. -/
theorem trace_compression_support_fourier (F G : Finset (Finset (Fin n))) :
    LinearMap.trace ℝ (supportSubspace F) (compression (supportSubspace F) (fourierSubspace G)) =
      (F.card : ℝ) * (G.card : ℝ) / (2 : ℝ) ^ n := by
  rw [LinearMap.trace_eq_sum_inner _ (supportOrthonormalBasis F)]
  have hterm : ∀ x : F,
      ⟪supportOrthonormalBasis F x,
        compression (supportSubspace F) (fourierSubspace G) (supportOrthonormalBasis F x)⟫_ℝ =
        (G.card : ℝ) / (2 : ℝ) ^ n := by
    intro x
    change ⟪((supportOrthonormalBasis F x : supportSubspace F) : HypE n),
      ((compression (supportSubspace F) (fourierSubspace G)
        (supportOrthonormalBasis F x) : supportSubspace F) : HypE n)⟫_ℝ = _
    rw [supportOrthonormalBasis_apply]
    simp only [compression_apply, ← Submodule.starProjection_apply]
    rw [inner_hypE, Finset.sum_eq_single x.1]
    · simp only [supportBasisVec, ↓reduceIte, one_mul, starProjection_supportSubspace_apply, x.2,
        orthogonalProjection_fourierSubspace_apply]
      rw [Finset.sum_eq_single x.1]
      · simp [symmDiff_self, expect_indicator]
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; simp [supportBasisVec, hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_assoc]

/-! ### Lemma 3.1: Crossing Mass and Weighted Flip Energy -/

/-- For Boolean functions $f, g : 2^{[n]} \to \{0, 1\}$, the compression operator $C = PQP|_U$
for $U = U_{\{f=1\}}$ and $V = V_{\{g=1\}}$ satisfies
$\mathrm{Tr}(C - C^2) = \frac{2^n}{2} \mathcal{E}_g(f)$. -/
theorem trace_compression_sub_sq_eq_energy {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    LinearMap.trace ℝ (supportSubspace (supportFamily f))
        (compression (supportSubspace (supportFamily f)) (fourierSubspace (supportFamily g)) -
          compression (supportSubspace (supportFamily f))
            (fourierSubspace (supportFamily g)) ^ 2) =
      ((2 : ℝ) ^ n / 2) * energy g f := by
  set F := supportFamily f
  set G := supportFamily g
  set U := supportSubspace F
  set V := fourierSubspace G
  set C := compression U V
  have hg_ind : g = indicator G := hg.eq_indicator_supportFamily
  rw [LinearMap.trace_eq_sum_inner (C - C ^ 2) (supportOrthonormalBasis F)]
  have hterm : ∀ x : F,
      ⟪supportOrthonormalBasis F x, (C - C ^ 2) (supportOrthonormalBasis F x)⟫_ℝ =
        ∑ y ∈ Fᶜ, fourierCoeff g (symmDiff x.1 y) ^ 2 := by
    intro x
    set u : U := supportOrthonormalBasis F x
    have h1 : ⟪u, C u⟫_ℝ = ‖V.starProjection (u : HypE n)‖ ^ 2 := inner_compression_self U V u
    have h2 : ⟪u, (C ^ 2) u⟫_ℝ = ‖((C u : U) : HypE n)‖ ^ 2 := by
      rw [show (C ^ 2) u = C (C u) from by rw [sq]; rfl, ← compression_isSymmetric U V u (C u)]
      exact real_inner_self_eq_norm_sq _
    have hCu_norm : ‖((C u : U) : HypE n)‖ ^ 2 =
        ∑ y ∈ F, (V.starProjection (u : HypE n)).ofLp y ^ 2 := by
      rw [norm_sq_hypE, show (∑ y : Finset (Fin n), ((C u : U) : HypE n).ofLp y ^ 2) =
          ∑ y : Finset (Fin n), if y ∈ F then (V.starProjection (u : HypE n)).ofLp y ^ 2 else 0
        from Finset.sum_congr rfl fun y _ => by
          simp only [C, U, compression_apply, ← Submodule.starProjection_apply,
            starProjection_supportSubspace_apply]
          split_ifs <;> simp, ← Finset.sum_filter]
      congr 1; ext y; simp
    have hQ_norm : ‖V.starProjection (u : HypE n)‖ ^ 2 =
        ∑ y ∈ F, (V.starProjection (u : HypE n)).ofLp y ^ 2 +
          ∑ y ∈ Fᶜ, (V.starProjection (u : HypE n)).ofLp y ^ 2 := by
      rw [norm_sq_hypE, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [LinearMap.sub_apply, inner_sub_right, h1, h2, hQ_norm, hCu_norm, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [orthogonalProjection_fourierSubspace_apply, ← hg_ind]
    change ∑ z, fourierCoeff g (symmDiff z y) *
        ((supportOrthonormalBasis F x : U) : HypE n).ofLp z = _
    rw [supportOrthonormalBasis_apply, Finset.sum_eq_single x.1]
    · simp [supportBasisVec]
    · intro z _ hz; simp [supportBasisVec, hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_coe_sort F (fun x => ∑ y ∈ Fᶜ, fourierCoeff g (symmDiff x y) ^ 2)]
  have hinner_reindex : ∀ x : Finset (Fin n),
      ∑ y ∈ Fᶜ, fourierCoeff g (symmDiff x y) ^ 2 =
        ∑ T : Finset (Fin n), if symmDiff x T ∉ F then fourierCoeff g T ^ 2 else 0 := fun x => by
    calc
      ∑ y ∈ Fᶜ, fourierCoeff g (symmDiff x y) ^ 2
          = ∑ y : Finset (Fin n), if y ∉ F then fourierCoeff g (symmDiff x y) ^ 2 else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext y; simp
      _ = ∑ T : Finset (Fin n),
            if symmDiff x T ∉ F then fourierCoeff g (symmDiff x (symmDiff x T)) ^ 2 else 0 :=
            (Equiv.sum_comp (Function.Involutive.toPerm (fun T => symmDiff x T)
              (fun T => symmDiff_symmDiff_cancel_left x T))
              (fun y => if y ∉ F then fourierCoeff g (symmDiff x y) ^ 2 else 0)).symm
      _ = ∑ T : Finset (Fin n), if symmDiff x T ∉ F then fourierCoeff g T ^ 2 else 0 :=
            Finset.sum_congr rfl fun T _ => by rw [symmDiff_symmDiff_cancel_left]
  simp_rw [hinner_reindex]
  rw [Finset.sum_comm]
  have hcount : ∀ T : Finset (Fin n),
      (∑ x ∈ F, if symmDiff x T ∉ F then fourierCoeff g T ^ 2 else 0) =
        fourierCoeff g T ^ 2 *
          ((Finset.univ.filter fun x => x ∈ F ∧ symmDiff x T ∉ F).card : ℝ) := fun T => by
    calc
      (∑ x ∈ F, if symmDiff x T ∉ F then fourierCoeff g T ^ 2 else 0)
          = ∑ x : Finset (Fin n),
              if x ∈ F ∧ symmDiff x T ∉ F then fourierCoeff g T ^ 2 else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]; congr 1; ext x; simp
      _ = fourierCoeff g T ^ 2 *
            ((Finset.univ.filter fun x => x ∈ F ∧ symmDiff x T ∉ F).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
  simp_rw [hcount]
  have hempty : (Finset.univ.filter fun x : Finset (Fin n) =>
      x ∈ F ∧ symmDiff x ∅ ∉ F).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hx => hx.2 (by rw [← Finset.bot_eq_empty, symmDiff_bot]; exact hx.1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n))), hempty,
    Nat.cast_zero, mul_zero, add_zero,
    show Finset.univ.erase (∅ : Finset (Fin n)) =
      Finset.univ.filter (· ≠ (∅ : Finset (Fin n))) from by ext T; simp [Finset.mem_erase],
    energy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h2n := two_pow_ne_zero' n
  rw [flipEnergy_two_bool f hf T]; field_simp [h2n]; rfl

/-! ### Proposition 3.2: Endpoint Eigenspace Dimensions -/

/-- The dual family $\mathcal{G}^\dagger = \{S : \overline{S} \notin \mathcal{G}\}$ of an upper
set is again an upper set. -/
theorem isUpperSet_dualFamily {G : Finset (Finset (Fin n))}
    (hG : IsUpperSet (G : Set (Finset (Fin n)))) :
    IsUpperSet (dualFamily G : Set (Finset (Fin n))) := by
  intro S T hST hS
  simp only [Finset.mem_coe, mem_dualFamily] at hS ⊢
  exact fun hTc => hS (hG (Finset.compl_subset_compl.mpr hST) hTc)

private def monomialVec (S : Finset (Fin n)) : HypE n := WithLp.toLp 2 (monomial S)

private lemma monomialVec_mem_supportSubspace {F : Finset (Finset (Fin n))}
    (hF : IsUpperSet (F : Set (Finset (Fin n)))) {S : Finset (Fin n)} (hS : S ∈ F) :
    monomialVec S ∈ supportSubspace F := by
  rw [mem_supportSubspace]
  exact fun x hx => by simp [monomialVec, monomial_apply, show ¬ S ⊆ x from fun h => hx (hF h hS)]

private lemma linearIndependent_monomialVec_on (F : Finset (Finset (Fin n))) :
    LinearIndependent ℝ (fun S : F => monomialVec S.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne
  let s : Finset F := Finset.univ.filter fun S : F => c S ≠ 0
  have hs_ne : s.Nonempty :=
    let ⟨S, hS⟩ := hne; ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := s.exists_min_image (fun S : F => S.1.card) hs_ne
  have hS₀_ne : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
  have heval : (∑ S : F, c S • monomialVec S.1).ofLp S₀.1 = 0 := by rw [hc]; rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply] at heval
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, monomialVec, monomial_apply] at heval
  rw [Finset.sum_eq_single S₀] at heval
  · simp [hS₀_ne] at heval
  · intro S _ hSS₀
    by_cases hcS : c S = 0
    · simp [hcS]
    · have hnot : ¬ S.1 ⊆ S₀.1 := fun hsub =>
        hSS₀ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
          (hS₀_min S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩))))
      simp [hnot]
  · intro h; exact (h (Finset.mem_univ S₀)).elim

private def restrictionMap (F G : Finset (Finset (Fin n))) :
    supportSubspace F →ₗ[ℝ] (G → ℝ) where
  toFun φ T := fourierCoeff (φ : HypE n).ofLp T.1
  map_add' φ ψ := funext fun T => fourierCoeff_add (φ : HypE n).ofLp (ψ : HypE n).ofLp T.1
  map_smul' a φ := funext fun T => fourierCoeff_smul a (φ : HypE n).ofLp T.1

/-- For upper sets $\mathcal{F}, \mathcal{G} \subseteq 2^{[n]}$,
$\dim(U \cap V^\perp) = |\mathcal{F} \setminus \mathcal{G}|$. -/
theorem finrank_support_inter_fourier_orthogonal {n : ℕ} {F G : Finset (Finset (Fin n))}
    (hF : IsUpperSet (F : Set (Finset (Fin n))))
    (hG : IsUpperSet (G : Set (Finset (Fin n)))) :
    Module.finrank ℝ
        (supportSubspace F ⊓ (fourierSubspace G)ᗮ :
          Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) =
      (F \ G).card := by
  let R := restrictionMap F G
  have hker : LinearMap.ker R =
      (supportSubspace F ⊓ (fourierSubspace G)ᗮ).comap (supportSubspace F).subtype := by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      φ.2, true_and, mem_orthogonal_fourierSubspace_iff]
    exact ⟨fun h T hT => congrFun h ⟨T, hT⟩, fun h => funext fun ⟨T, hT⟩ => h T hT⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker R) =
      Module.finrank ℝ
        (supportSubspace F ⊓ (fourierSubspace G)ᗮ :
          Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : _ ≤ supportSubspace F)).finrank_eq
  let mU : F → supportSubspace F :=
    fun S => ⟨monomialVec S.1, monomialVec_mem_supportSubspace hF S.2⟩
  have hmU_li : LinearIndependent ℝ mU := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    apply Fintype.linearIndependent_iff.mp (linearIndependent_monomialVec_on F) c
    simpa [mU] using congrArg (fun x : supportSubspace F => (x : HypE n)) hc
  have hmU_span : Submodule.span ℝ (Set.range mU) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hmU_li, Fintype.card_coe, finrank_supportSubspace]
  let w : (F ∩ G : Finset (Finset (Fin n))) → (G → ℝ) :=
    fun S => R (mU ⟨S.1, (Finset.mem_inter.mp S.2).1⟩)
  have hrange : LinearMap.range R = Submodule.span ℝ (Set.range w) := by
    rw [LinearMap.range_eq_map, ← hmU_span, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
      by_cases hSG : S.1 ∈ G
      · exact Submodule.subset_span ⟨⟨S.1, Finset.mem_inter.mpr ⟨S.2, hSG⟩⟩, rfl⟩
      · have hzero : R (mU S) = 0 := funext fun T => by
          change fourierCoeff (monomial S.1) T.1 = 0
          rw [fourierCoeff_monomial]
          simp [show ¬ T.1 ⊆ S.1 from fun hsub => hSG (hG hsub T.2)]
        rw [hzero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]; rintro _ ⟨S, rfl⟩
      exact Submodule.subset_span ⟨mU ⟨S.1, (Finset.mem_inter.mp S.2).1⟩,
        ⟨⟨S.1, (Finset.mem_inter.mp S.2).1⟩, rfl⟩, rfl⟩
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hne; push Not at hne
    let s : Finset (F ∩ G : Finset (Finset (Fin n))) := Finset.univ.filter fun S => c S ≠ 0
    have hs_ne : s.Nonempty :=
      let ⟨S, hS⟩ := hne; ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := s.exists_max_image (fun S => S.1.card) hs_ne
    have hS₀_ne : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
    have hS₀_G : S₀.1 ∈ G := (Finset.mem_inter.mp S₀.2).2
    have heval := congrFun hc ⟨S₀.1, hS₀_G⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hterm_eq : ∀ S : (F ∩ G : Finset (Finset (Fin n))),
        w S ⟨S₀.1, hS₀_G⟩ = fourierCoeff (monomial S.1) S₀.1 := fun _ => rfl
    simp_rw [hterm_eq, fourierCoeff_monomial] at heval
    rw [Finset.sum_eq_single S₀] at heval
    · simp only [Finset.Subset.refl, ↓reduceIte] at heval
      rw [mul_eq_zero] at heval
      have hdiag : (2 : ℝ) ^ (-(S₀.1.card : ℤ)) * (-1 : ℝ) ^ S₀.1.card ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
      exact hS₀_ne (heval.resolve_right hdiag)
    · intro S _ hSS₀
      by_cases hcS : c S = 0
      · simp [hcS]
      · have hnot : ¬ S₀.1 ⊆ S.1 := fun hsub =>
          hSS₀ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
            (hS₀_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩))).symm)
        simp [hnot]
    · intro h; exact (h (Finset.mem_univ S₀)).elim
  have hrange_dim : Module.finrank ℝ (LinearMap.range R) = (F ∩ G).card := by
    rw [hrange, finrank_span_eq_card hw_li, Fintype.card_coe]
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange_dim, hker_dim, finrank_supportSubspace] at hrn
  have hcard := Finset.card_sdiff_add_card_inter F G
  omega

/-- For upper sets $\mathcal{F}, \mathcal{G} \subseteq 2^{[n]}$,
$\dim(U \cap V) = |\mathcal{F} \setminus \mathcal{G}^\dagger|$. -/
theorem finrank_support_inter_fourier {n : ℕ} {F G : Finset (Finset (Fin n))}
    (hF : IsUpperSet (F : Set (Finset (Fin n))))
    (hG : IsUpperSet (G : Set (Finset (Fin n)))) :
    Module.finrank ℝ
        (supportSubspace F ⊓ fourierSubspace G :
          Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) =
      (F \ dualFamily G).card := by
  let Jfun : HypE n → HypE n := fun φ => WithLp.toLp 2 (fun x => chi Finset.univ x * φ.ofLp x)
  have hJ_inv : ∀ φ : HypE n, Jfun (Jfun φ) = φ := fun φ => by
    ext x
    change chi Finset.univ x * (chi Finset.univ x * φ.ofLp x) = φ.ofLp x
    rw [← mul_assoc, chi_mul_self, one_mul]
  let J : HypE n ≃ₗ[ℝ] HypE n :=
    { toFun := Jfun, invFun := Jfun, left_inv := hJ_inv, right_inv := hJ_inv
      map_add' := fun φ ψ => by
        ext x
        change chi Finset.univ x * (φ.ofLp x + ψ.ofLp x) =
          chi Finset.univ x * φ.ofLp x + chi Finset.univ x * ψ.ofLp x
        ring
      map_smul' := fun a φ => by
        ext x
        change chi Finset.univ x * (a * φ.ofLp x) = a * (chi Finset.univ x * φ.ofLp x)
        ring }
  have hJ_mem_U : ∀ φ : HypE n, φ ∈ supportSubspace F ↔ J φ ∈ supportSubspace F := fun φ => by
    simp only [mem_supportSubspace]
    refine ⟨fun h x hx => by change chi Finset.univ x * φ.ofLp x = 0; rw [h x hx, mul_zero],
      fun h x hx => ?_⟩
    have hx0 : chi Finset.univ x * φ.ofLp x = 0 := h x hx
    have hchi : chi Finset.univ x ≠ 0 := fun h0 => by
      have := chi_mul_self (Finset.univ : Finset (Fin n)) x
      rw [h0, mul_zero] at this
      norm_num at this
    exact (mul_eq_zero.mp hx0).resolve_left hchi
  have hJ_mem_V : ∀ φ : HypE n,
      φ ∈ fourierSubspace G ↔ J φ ∈ (fourierSubspace (dualFamily G))ᗮ := fun φ => by
    rw [mem_fourierSubspace_iff, mem_orthogonal_fourierSubspace_iff]
    refine ⟨fun h T hT => ?_, fun h S hS => ?_⟩
    · change fourierCoeff (fun x => chi Finset.univ x * φ.ofLp x) T = 0
      rw [fourierCoeff_mul_chi_univ]; exact h Tᶜ (mem_dualFamily.mp hT)
    · have h0 : fourierCoeff (fun x => chi Finset.univ x * φ.ofLp x) Sᶜ = 0 :=
        h Sᶜ (by rw [mem_dualFamily, compl_compl]; exact hS)
      rwa [fourierCoeff_mul_chi_univ, compl_compl] at h0
  have hmap : Submodule.map (J : HypE n →ₗ[ℝ] HypE n) (supportSubspace F ⊓ fourierSubspace G) =
      supportSubspace F ⊓ (fourierSubspace (dualFamily G))ᗮ := by
    ext ψ; simp only [Submodule.mem_map, Submodule.mem_inf]
    refine ⟨fun ⟨φ, ⟨hφU, hφV⟩, hEq⟩ => hEq ▸ ⟨(hJ_mem_U φ).mp hφU, (hJ_mem_V φ).mp hφV⟩,
      fun ⟨hψU, hψV⟩ => ⟨J.symm ψ, ?_, J.apply_symm_apply ψ⟩⟩
    have hJJ := J.apply_symm_apply ψ
    exact ⟨(hJ_mem_U _).mpr (hJJ.symm ▸ hψU), (hJ_mem_V _).mpr (hJJ.symm ▸ hψV)⟩
  rw [show Module.finrank ℝ (supportSubspace F ⊓ fourierSubspace G : Submodule ℝ (HypE n)) =
      Module.finrank ℝ
        (supportSubspace F ⊓ (fourierSubspace (dualFamily G))ᗮ : Submodule ℝ (HypE n)) from by
    rw [← hmap]; exact (J.submoduleMap (supportSubspace F ⊓ fourierSubspace G)).finrank_eq]
  exact finrank_support_inter_fourier_orthogonal hF (isUpperSet_dualFamily hG)

/-- For upper sets $\mathcal{F}, \mathcal{G} \subseteq 2^{[n]}$,
$\dim(U \cap V^\perp) = |\mathcal{F} \setminus \mathcal{G}|$ and
$\dim(U \cap V) = |\mathcal{F} \setminus \mathcal{G}^\dagger|$. -/
theorem endpoints_dimensions {n : ℕ} {F G : Finset (Finset (Fin n))}
    (hF : IsUpperSet (F : Set (Finset (Fin n))))
    (hG : IsUpperSet (G : Set (Finset (Fin n)))) :
    Module.finrank ℝ
        (supportSubspace F ⊓ (fourierSubspace G)ᗮ :
          Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) =
        (F \ G).card ∧
      Module.finrank ℝ
        (supportSubspace F ⊓ fourierSubspace G :
          Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) =
        (F \ dualFamily G).card :=
  ⟨finrank_support_inter_fourier_orthogonal hF hG, finrank_support_inter_fourier hF hG⟩

/-! ### Corollary 3.4: Energy and Influence Lower Bounds on Covariance -/

/-- For increasing Boolean functions $f, g$ with $g$ antipodal,
$\mathrm{Cov}(f, g) \ge \mathcal{E}_g(f)$. -/
theorem cov_ge_energy {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) :
    energy g f ≤ cov f g := by
  set F := supportFamily f
  set G := supportFamily g
  set U := supportSubspace F
  set V := fourierSubspace G
  have hf_up : IsUpperSet (F : Set (Finset (Fin n))) :=
    hf_bool.monotone_iff_isUpperSet_supportFamily.mp hf_mono
  have hg_up : IsUpperSet (G : Set (Finset (Fin n))) :=
    hg_bool.monotone_iff_isUpperSet_supportFamily.mp hg_mono
  have hdual : dualFamily G = G := hg_bool.isBoolAntipodal_iff_dualFamily_eq.mp hg_ant
  obtain ⟨hdim0, hdim1⟩ := endpoints_dimensions hf_up hg_up
  rw [hdual] at hdim1
  have hrem_nat := finrank_halmosRemainder U V
  rw [show Module.finrank ℝ (U ⊓ V : Submodule ℝ (HypE n)) = (F \ G).card from hdim1,
    show Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ (HypE n)) = (F \ G).card from hdim0,
    show Module.finrank ℝ U = F.card from finrank_supportSubspace F] at hrem_nat
  have hsdiff := Finset.card_sdiff_add_card_inter F G
  have hrem_real : (Module.finrank ℝ (halmosRemainder U V) : ℝ) =
      2 * ((F ∩ G).card : ℝ) - (F.card : ℝ) := by
    have hnat : Module.finrank ℝ (halmosRemainder U V) + F.card = 2 * (F ∩ G).card := by omega
    have hcast : (Module.finrank ℝ (halmosRemainder U V) : ℝ) + (F.card : ℝ) =
        2 * ((F ∩ G).card : ℝ) := by exact_mod_cast hnat
    linarith
  have h2n := two_pow_ne_zero' n
  have hG_card : (G.card : ℝ) / (2 : ℝ) ^ n = 1 / 2 := by
    have hG2 : (2 : ℝ) * (G.card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast hg_ant.card_supportFamily hg_bool
    field_simp [h2n]; linarith
  have hcov : cov f g = (2 * ((F ∩ G).card : ℝ) - (F.card : ℝ)) / (2 * (2 : ℝ) ^ n) := by
    rw [hf_bool.eq_indicator_supportFamily, hg_bool.eq_indicator_supportFamily, cov_indicator,
      hG_card]
    field_simp [h2n]; ring
  have htr_le := trace_compression_sub_sq_le U V
  rw [trace_compression_sub_sq_eq_energy hf_bool hg_bool, hrem_real,
    show (2 * ((F ∩ G).card : ℝ) - (F.card : ℝ)) / 4 = ((2 : ℝ) ^ n / 2) * cov f g by
      rw [hcov]; field_simp [h2n]; ring] at htr_le
  have h2n_pos := two_pow_pos' n
  nlinarith

/-- If $f, g : 2^{[n]} \to \{0, 1\}$ are increasing and $g$ is antipodal, then
$\mathrm{Cov}(f, g) \ge \frac{1}{4} \min_i \mathrm{Inf}_i[f]$. -/
theorem cov_ge_quarter_min_inf {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) :
    (1 / 4 : ℝ) *
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f) ≤
      cov f g := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩
  set η : ℝ := Finset.univ.inf' hne (inf f)
  have hge : (1 / 4 : ℝ) * η ≤ energy g f := by
    rw [← hg_ant.sum_nonempty_fourierCoeff_sq hg_bool, Finset.sum_mul, energy_def]
    refine Finset.sum_le_sum fun T hT => ?_
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hT).2
    have hη_le : η ≤ flipEnergy 2 T f := calc
      η ≤ inf f i := Finset.inf'_le (inf f) (Finset.mem_univ i)
      _ = flipEnergy 2 {i} f := (flipEnergy_singleton_eq_inf hf_bool i).2.symm
      _ ≤ flipEnergy 2 T f := flipEnergy_ge_singleton hf_mono (Or.inr rfl) hi
    exact mul_le_mul_of_nonneg_left hη_le (sq_nonneg _)
  exact hge.trans (cov_ge_energy hf_bool hf_mono hg_bool hg_mono hg_ant)

/-! ### Chvátal's Conjecture -/

/-- Chvátal's conjecture: every intersecting subfamily $\mathcal{I}$ of a downset
$\mathcal{D} \subseteq 2^{[n]}$ satisfies
$|\mathcal{I}| \le \max_{i \in [n]} |\mathcal{D}(i)|$. -/
theorem chvatal_conjecture {n : ℕ} {D I : Finset (Finset (Fin n))}
    (hD : IsLowerSet (D : Set (Finset (Fin n)))) (hID : I ⊆ D)
    (hI : (I : Set (Finset (Fin n))).Intersecting) :
    I.card ≤ Finset.univ.sup fun i : Fin n => (downsetStar D i).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hIempty : I = ∅ := by
      ext A; simp only [Finset.notMem_empty, iff_false]; intro hA
      have hA0 : A = ∅ := by ext i; exact Fin.elim0 i
      exact hI hA hA (by rw [hA0]; exact Finset.disjoint_empty_left ∅)
    simp [hIempty]
  · have : Nontrivial (Finset (Fin n)) := ⟨⟨∅, {⟨0, hn⟩}, by simp⟩⟩
    obtain ⟨B, hIB, hBcard, hBint⟩ := hI.exists_card_eq
    have hBup : IsUpperSet (B : Set (Finset (Fin n))) :=
      hBint.isUpperSet' (hBint.is_max_iff_card_eq.mpr hBcard)
    let f : Finset (Fin n) → ℝ := fun x => 1 - indicator D x
    let g : Finset (Fin n) → ℝ := indicator B
    have hf_bool : IsBoolValued f := isBoolValued_iff.mpr fun x => by
      by_cases hx : x ∈ D <;> simp [f, indicator_apply, hx]
    have hf_mono : Monotone f := fun x y hxy => by
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
      · simp [f, indicator_apply, hx, hy]
      · simp [f, indicator_apply, hx, hy]
      · exact (hx (hD hxy hy)).elim
      · simp [f, indicator_apply, hx, hy]
    have hg_bool : IsBoolValued g := isBoolValued_iff.mpr fun x => by
      by_cases hx : x ∈ B <;> simp [g, indicator_apply, hx]
    have hg_mono : Monotone g := by
      rw [hg_bool.monotone_iff_isUpperSet_supportFamily,
        show supportFamily g = B from by
          ext x; by_cases hx : x ∈ B <;> simp [g, mem_supportFamily, indicator_apply, hx]]
      exact hBup
    have hg_ant : IsBoolAntipodal g := by
      rw [isBoolAntipodal_iff]
      have hunion_univ : B ∪ B.map ⟨compl, compl_injective⟩ = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_union_of_disjoint hBint.disjoint_map_compl, Finset.card_map, ← two_mul,
            hBcard])
      intro x
      by_cases hx : x ∈ B
      · have hxc : xᶜ ∉ B := hBint.compl_notMem (Finset.mem_coe.mpr hx)
        simp [g, indicator_apply, hx, hxc]
      · have hx_in : x ∈ B ∪ B.map ⟨compl, compl_injective⟩ := by
          rw [hunion_univ]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hx_in with h | h
        · exact (hx h).elim
        · obtain ⟨y, hyB, hyx⟩ := Finset.mem_map.mp h
          have hxc : xᶜ ∈ B := by rwa [show xᶜ = y from by rw [← hyx]; exact compl_compl y]
          simp [g, indicator_apply, hx, hxc]
    have hcor := cov_ge_quarter_min_inf hf_bool hf_mono hg_bool hg_mono hg_ant
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (inf f)
    rw [hi₀] at hcor
    have hf_eq : f = fun x => (-1 : ℝ) * indicator D x + 1 :=
      funext fun x => by dsimp only [f]; ring
    have hquarter_inf : (1 / 4 : ℝ) * inf f i₀ =
        ((D.card : ℝ) / 2 - ((downsetStar D i₀).card : ℝ)) / (2 : ℝ) ^ n := by
      rw [show (1 / 4 : ℝ) * inf f i₀ = cov f (coordIndicator i₀) by
          rw [cov_coordIndicator hf_mono i₀, (flipEnergy_singleton_eq_inf hf_bool i₀).1],
        hf_eq, cov_add_const_left, cov_smul_left, cov_def, expect_indicator,
        expect_coordIndicator,
        show (fun x => indicator D x * coordIndicator i₀ x) = indicator (downsetStar D i₀) from
          funext fun x => by
            by_cases hxD : x ∈ D <;> by_cases hxi : i₀ ∈ x <;>
              simp [indicator_apply, coordIndicator_apply, mem_downsetStar, hxD, hxi],
        expect_indicator]
      ring
    have hcov_fg : cov f g = ((D.card : ℝ) / 2 - ((D ∩ B).card : ℝ)) / (2 : ℝ) ^ n := by
      rw [hf_eq, cov_add_const_left, cov_smul_left, cov_indicator]
      have hB_exp : (B.card : ℝ) / (2 : ℝ) ^ n = 1 / 2 := by
        have hB2 : (2 : ℝ) * (B.card : ℝ) = (2 : ℝ) ^ n := by
          have hc : Fintype.card (Finset (Fin n)) = 2 ^ n := by
            rw [Fintype.card_finset, Fintype.card_fin]
          rw [hc] at hBcard; exact_mod_cast hBcard
        have h2n := two_pow_ne_zero' n; field_simp [h2n]; linarith
      rw [hB_exp]; ring
    rw [hquarter_inf, hcov_fg] at hcor
    have h2n_pos := two_pow_pos' n
    have hDB_le_real : ((D ∩ B).card : ℝ) ≤ ((downsetStar D i₀).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcor h2n_pos.le
      rw [div_mul_cancel₀ _ h2n_pos.ne', div_mul_cancel₀ _ h2n_pos.ne'] at hmul
      linarith
    have hDB_le : (D ∩ B).card ≤ (downsetStar D i₀).card := by exact_mod_cast hDB_le_real
    exact ((Finset.card_le_card (Finset.subset_inter hID hIB)).trans hDB_le).trans
      (Finset.le_sup (f := fun i : Fin n => (downsetStar D i).card) (Finset.mem_univ i₀))

end Papers.arxiv_2609_23595

end
end
