module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.Basic
public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

/-!
# Finite-Dimensional Record Packing and Branching Depth Bounds

This module formalizes the finite-dimensional record packing and branching depth results of
Section 8 of Andrew Lesniewski, *"Consistent histories and the ultrametric on
infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`).

## Main declarations

* **Welch upper bound on near-orthogonal record packing**:
  - `gram_sq_trace_ge_sq_div_dim`, `gram_sq_trace_le_of_pairwise_le`,
    `welch_cross_correlation_lower_bound`, `record_packing_welch_bound`,
    `RecordFamily.card_le_welch_bound`, `record_packing_orthogonal_bound`: for unit vectors
    $R_1, \dots, R_K \in \mathbb{C}^d$ with $\max_{i \neq j} |\langle R_i, R_j\rangle|^2 \le
    \varepsilon$ and $\varepsilon < 1 / d$,
    $$K \le \frac{d(1 - \varepsilon)}{1 - d\varepsilon},$$
    and in particular exact orthogonality ($\varepsilon = 0$) implies $K \le d$.
* **Exponential random packing at fixed fidelity threshold**:
  - `complexToRealEuclidean`, `map_sq_inner_uniformSphereMeasure`,
    `uniformSphereMeasure_sq_inner_gt`, `packing_union_bound_lt_one`,
    `exists_exponential_record_packing`, `exists_exponential_recordFamily_packing`,
    `exists_floor_exponential_record_packing`: under the uniform (Haar) measure on the unit
    sphere of $\mathbb{C}^d \cong \mathbb{R}^{2d}$ ($d \ge 2$), the squared overlap
    $|\langle u, v\rangle|^2$ with any unit vector $u \in \mathbb{C}^d$ has the
    $\mathrm{Beta}(1, d - 1)$ distribution, so the spherical cap
    $\{v : |\langle u, v\rangle|^2 > \varepsilon\}$ has measure $(1 - \varepsilon)^{d - 1}$ for
    every $\varepsilon \in (0, 1)$, and for every integer
    $K \le (1 - \varepsilon)^{-(d - 1) / 2}$ (in particular
    $K = \lfloor (1 - \varepsilon)^{-(d - 1) / 2} \rfloor$) there exists a family of $K$ unit
    record vectors in $\mathbb{C}^d$ with all pairwise squared fidelities at most $\varepsilon$.
* **Branching depth bounds**:
  - `branching_tree_welch_card_bound`, `branching_tree_welch_depth_bound`,
    `branching_tree_exponential_card_le`, `exists_branching_tree_record_packing`: for $A$-ary
    branching over $M$ steps ($K = A^M$ histories), strict near-orthogonality
    $\varepsilon \le c / d_{\mathcal{P}}$ ($0 \le c < 1$) forces
    $A^M \le d_{\mathcal{P}} / (1 - c)$ and
    $M \le \log(d_{\mathcal{P}} / (1 - c)) / \log A$, whereas at any fixed threshold
    $\varepsilon \in (0, 1)$ finite dimension permits branching depths up to
    $$M \le \frac{d_{\mathcal{P}} - 1}{2 \log A} \log \frac{1}{1 - \varepsilon}.$$

## Source correspondence

* Proposition 8.1(i) (`\label{prop:packing}`, Equation `\eqref{eq:welch}`):
  `gram_sq_trace_ge_sq_div_dim`, `gram_sq_trace_le_of_pairwise_le`,
  `welch_cross_correlation_lower_bound`, `record_packing_welch_bound`,
  `RecordFamily.card_le_welch_bound`, `record_packing_orthogonal_bound`.
* Proposition 8.1(ii) (`\label{prop:packing}`, Equation `\eqref{eq:random-packing-K}`):
  `complexToRealEuclidean`, `map_sq_inner_uniformSphereMeasure`,
  `uniformSphereMeasure_sq_inner_gt`, `packing_union_bound_lt_one`,
  `exists_exponential_record_packing`, `exists_exponential_recordFamily_packing`,
  `exists_floor_exponential_record_packing`.
* Section 8 branching-depth bounds (Equation `\eqref{eq:packing-depth}`):
  `branching_tree_welch_card_bound`, `branching_tree_welch_depth_bound`,
  `branching_tree_exponential_card_le`, `exists_branching_tree_record_packing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology

/-! ### 1. Welch Upper Bound on Near-Orthogonal Record Packing -/

/-- Lower bound on the squared Frobenius trace of the Gram matrix $G_{ij} = \langle R_i, R_j\rangle$
of $K$ unit vectors in $\mathbb{C}^d$:
$$\mathrm{tr}(G^2) = \sum_{i, j} |\langle R_i, R_j\rangle|^2 \ge \frac{K^2}{d}.$$ -/
theorem gram_sq_trace_ge_sq_div_dim {d K : ℕ} (hd : 1 ≤ d)
    {R : Fin K → EuclideanSpace ℂ (Fin d)} (hR : ∀ i, ‖R i‖ = 1) :
    (K : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin K, ∑ j : Fin K, ‖⟪R i, R j⟫‖ ^ 2 :=
  Projectivization.welch_first_bound (Nat.pos_of_ne_zero (by omega)) hR

/-- Upper bound on the squared Frobenius trace of the Gram matrix of $K$ unit vectors in
$\mathbb{C}^d$ with pairwise squared fidelities at most $\varepsilon$:
$$\sum_{i, j} |\langle R_i, R_j\rangle|^2 \le K + K(K - 1)\varepsilon.$$ -/
theorem gram_sq_trace_le_of_pairwise_le {d K : ℕ} {ε : ℝ}
    {R : Fin K → EuclideanSpace ℂ (Fin d)} (hR : ∀ i, ‖R i‖ = 1)
    (hε : ∀ i j : Fin K, i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε) :
    ∑ i : Fin K, ∑ j : Fin K, ‖⟪R i, R j⟫‖ ^ 2 ≤
      (K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * ε := by
  have hrow : ∀ i : Fin K,
      ∑ j : Fin K, ‖⟪R i, R j⟫‖ ^ 2 ≤ 1 + ((K : ℝ) - 1) * ε := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ‖⟪R i, R i⟫‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hR i]
      simp
    rw [hdiag]
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖⟪R i, R j⟫‖ ^ 2 ≤
        ∑ _j ∈ Finset.univ.erase i, ε :=
      Finset.sum_le_sum fun j hj => hε i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hoff
    have hK : 1 ≤ K := by
      have := i.isLt
      omega
    rw [Nat.cast_sub hK, Nat.cast_one] at hoff
    linarith
  calc
    ∑ i : Fin K, ∑ j : Fin K, ‖⟪R i, R j⟫‖ ^ 2
      ≤ ∑ _i : Fin K, (1 + ((K : ℝ) - 1) * ε) := Finset.sum_le_sum fun i _ => hrow i
    _ = (K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Welch lower bound on the maximum pairwise squared overlap of $K \ge 2$ unit vectors in
$\mathbb{C}^d$ ($d \ge 1$):
$$\frac{K - d}{d(K - 1)} \le \varepsilon.$$ -/
theorem welch_cross_correlation_lower_bound {d K : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hK : 2 ≤ K)
    {R : Fin K → EuclideanSpace ℂ (Fin d)} (hR : ∀ i, ‖R i‖ = 1)
    (hε : ∀ i j : Fin K, i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε) :
    ((K : ℝ) - (d : ℝ)) / ((d : ℝ) * ((K : ℝ) - 1)) ≤ ε := by
  have h1 := gram_sq_trace_ge_sq_div_dim hd hR
  have h2 := gram_sq_trace_le_of_pairwise_le hR hε
  have hle : (K : ℝ) ^ 2 / (d : ℝ) ≤ (K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * ε := h1.trans h2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [div_le_iff₀ hd_pos] at hle
  have h3 : (K : ℝ) * ((K : ℝ) - (d : ℝ)) ≤ (K : ℝ) * ((d : ℝ) * ((K : ℝ) - 1) * ε) := by
    nlinarith
  have h4 : (K : ℝ) - (d : ℝ) ≤ (d : ℝ) * ((K : ℝ) - 1) * ε :=
    le_of_mul_le_mul_left h3 hK_pos
  rw [div_le_iff₀ (mul_pos hd_pos hK1_pos)]
  linarith

/-- **Finite-dimensional record packing, Welch bound**:
if $R_1, \dots, R_K$ are unit vectors in $\mathbb{C}^d$ ($d \ge 1$) satisfying
$|\langle R_i, R_j\rangle|^2 \le \varepsilon$ for all $i \neq j$ with $\varepsilon < 1 / d$, then
$$K \le \frac{d(1 - \varepsilon)}{1 - d\varepsilon}.$$ -/
theorem record_packing_welch_bound {d K : ℕ} {ε : ℝ}
    (hd : 1 ≤ d)
    {R : Fin K → EuclideanSpace ℂ (Fin d)} (hR : ∀ i, ‖R i‖ = 1)
    (hε : ∀ i j : Fin K, i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε)
    (hε_lt : ε < 1 / (d : ℝ)) :
    (K : ℝ) ≤ (d : ℝ) * (1 - ε) / (1 - (d : ℝ) * ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdenom : 0 < 1 - (d : ℝ) * ε := by
    have : (d : ℝ) * ε < 1 := (lt_div_iff₀' hd_pos).mp hε_lt
    linarith
  rcases lt_or_ge K 2 with hK2 | hK2
  · have hK_le_one : (K : ℝ) ≤ 1 := by
      have : K ≤ 1 := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hdenom]
    nlinarith
  · have hwelch := welch_cross_correlation_lower_bound hd hK2 hR hε
    have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    rw [div_le_iff₀ (mul_pos hd_pos hK1_pos)] at hwelch
    rw [le_div_iff₀ hdenom]
    nlinarith

/-- Welch upper bound specialized to a `RecordFamily` indexed by `Fin K` in $\mathbb{C}^d$:
if all distinct outcomes have squared two-point fidelity at most $\varepsilon < 1 / d$, then
$K \le d(1 - \varepsilon) / (1 - d\varepsilon)$. -/
theorem RecordFamily.card_le_welch_bound {d K : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (r : RecordFamily (Fin K) (EuclideanSpace ℂ (Fin d)))
    (hε : ∀ i j : Fin K, i ≠ j → r.twoPointFidelity i j ^ 2 ≤ ε)
    (hε_lt : ε < 1 / (d : ℝ)) :
    (K : ℝ) ≤ (d : ℝ) * (1 - ε) / (1 - (d : ℝ) * ε) :=
  record_packing_welch_bound hd r.norm_vec hε hε_lt

/-- **Orthogonal record packing corollary**:
if $R_1, \dots, R_K$ are mutually orthogonal unit vectors in $\mathbb{C}^d$, then $K \le d$. -/
theorem record_packing_orthogonal_bound {d K : ℕ}
    {R : Fin K → EuclideanSpace ℂ (Fin d)} (hR : ∀ i, ‖R i‖ = 1)
    (horth : ∀ i j : Fin K, i ≠ j → ⟪R i, R j⟫ = 0) :
    K ≤ d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases eq_or_ne K 0 with rfl | hK0
    · exact le_rfl
    · have i0 : Fin K := ⟨0, Nat.pos_of_ne_zero hK0⟩
      have hzero : R i0 = 0 := Subsingleton.elim _ _
      have hnorm := hR i0
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hbound := record_packing_welch_bound (ε := 0) hd hR
      (fun i j hij => by simp [horth i j hij])
      (by positivity)
    simp only [sub_zero, mul_one, mul_zero, div_one] at hbound
    exact_mod_cast hbound

/-! ### 2. Haar Spherical Cap Measure and Exponential Random Packing -/

/-- The canonical real linear isometric equivalence
$\mathbb{C}^d \simeq_{\mathbb{R}} \mathbb{R}^{d \times 2}$ identifying each complex coordinate
$v_i \in \mathbb{C}$ with its real and imaginary parts $(\mathrm{Re}\,v_i,
\mathrm{Im}\,v_i) \in \mathbb{R}^2$. -/
noncomputable def complexToRealEuclidean (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) where
  toFun v := WithLp.toLp 2 fun p : Fin d × Fin 2 =>
    if p.2 = 0 then (v p.1).re else (v p.1).im
  invFun w := WithLp.toLp 2 fun i : Fin d => ⟨w (i, 0), w (i, 1)⟩
  left_inv v := by
    ext i
    simp
  right_inv w := by
    ext ⟨i, j⟩
    by_cases hj : j = 0
    · subst hj
      rfl
    · have hj1 : j = 1 := by omega
      subst hj1
      rfl
  map_add' u v := by
    ext p
    change (if p.2 = 0 then ((u + v) p.1).re else ((u + v) p.1).im) =
      (if p.2 = 0 then (u p.1).re else (u p.1).im) +
        (if p.2 = 0 then (v p.1).re else (v p.1).im)
    by_cases hp : p.2 = 0 <;> simp [hp]
  map_smul' c v := by
    ext p
    change (if p.2 = 0 then ((c • v) p.1).re else ((c • v) p.1).im) =
      c * (if p.2 = 0 then (v p.1).re else (v p.1).im)
    by_cases hp : p.2 = 0 <;> simp [hp]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    change (v i).re ^ 2 + (v i).im ^ 2 = ‖v i‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

@[simp]
theorem complexToRealEuclidean_apply_zero {d : ℕ}
    (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    complexToRealEuclidean d v (i, 0) = (v i).re := rfl

@[simp]
theorem complexToRealEuclidean_apply_one {d : ℕ}
    (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    complexToRealEuclidean d v (i, 1) = (v i).im := rfl

@[simp]
theorem complexToRealEuclidean_symm_apply {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d × Fin 2)) (i : Fin d) :
    (complexToRealEuclidean d).symm w i = ⟨w (i, 0), w (i, 1)⟩ := rfl

/-- The real inner product under `complexToRealEuclidean` equals the real part of the complex
inner product:
$\langle \Phi(u), \Phi(v)\rangle_{\mathbb{R}} = \mathrm{Re}\langle u, v\rangle$. -/
theorem inner_complexToRealEuclidean_eq_re {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    inner ℝ (complexToRealEuclidean d u) (complexToRealEuclidean d v) =
      (⟪u, v⟫).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  change (v i).re * (u i).re + (v i).im * (u i).im = (inner ℂ (u i) (v i)).re
  simp [RCLike.inner_apply, Complex.mul_re]

/-- The real inner product with $\Phi(i u)$ under `complexToRealEuclidean` equals the imaginary
part of the complex inner product:
$\langle \Phi(i u), \Phi(v)\rangle_{\mathbb{R}} = \mathrm{Im}\langle u, v\rangle$. -/
theorem inner_complexToRealEuclidean_I_smul_eq_im {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    inner ℝ (complexToRealEuclidean d (Complex.I • u)) (complexToRealEuclidean d v) =
      (⟪u, v⟫).im := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.im_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  change (v i).re * (Complex.I * u i).re + (v i).im * (Complex.I * u i).im =
    (inner ℂ (u i) (v i)).im
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]

/-- The squared complex overlap $|\langle u, v\rangle|^2$ equals the sum of squares of the real
inner products of $\Phi(v)$ with the two orthogonal vectors $\Phi(u)$ and $\Phi(i u)$:
$|\langle u, v\rangle|^2 = \langle \Phi(u), \Phi(v)\rangle_{\mathbb{R}}^2 +
\langle \Phi(i u), \Phi(v)\rangle_{\mathbb{R}}^2$. -/
theorem norm_inner_sq_eq_add_real_inner_sq {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    ‖⟪u, v⟫‖ ^ 2 =
      inner ℝ (complexToRealEuclidean d u) (complexToRealEuclidean d v) ^ 2 +
        inner ℝ (complexToRealEuclidean d (Complex.I • u))
          (complexToRealEuclidean d v) ^ 2 := by
  rw [inner_complexToRealEuclidean_eq_re, inner_complexToRealEuclidean_I_smul_eq_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- For any unit vector $u \in \mathbb{C}^d$ ($d \ge 1$), there exists a real orthonormal basis of
$\mathbb{R}^{d \times 2}$ whose first two basis vectors at $((0, 0), (0, 1))$ are
$\Phi(u)$ and $\Phi(i u)$. -/
private lemma exists_orthonormalBasis_complexPlane {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) :
    let i₀ : Fin d := ⟨0, by omega⟩
    ∃ b : OrthonormalBasis (Fin d × Fin 2) ℝ (EuclideanSpace ℝ (Fin d × Fin 2)),
      b (i₀, 0) = complexToRealEuclidean d u ∧
        b (i₀, 1) = complexToRealEuclidean d (Complex.I • u) := by
  intro i₀
  let u₁ := complexToRealEuclidean d u
  let u₂ := complexToRealEuclidean d (Complex.I • u)
  let p₀ : Fin d × Fin 2 := (i₀, 0)
  let p₁ : Fin d × Fin 2 := (i₀, 1)
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    exact Fin.zero_ne_one (congrArg Prod.snd h)
  let s : Set (Fin d × Fin 2) := {p₀, p₁}
  let v : Fin d × Fin 2 → EuclideanSpace ℝ (Fin d × Fin 2) :=
    fun p => if p.2 = 0 then u₁ else u₂
  have hu₁ : ‖u₁‖ = 1 := by
    simpa [u₁] using hu
  have hu₂ : ‖u₂‖ = 1 := by
    simp [u₂, norm_smul, hu]
  have horth₁₂ : inner ℝ u₂ u₁ = 0 := by
    dsimp [u₁, u₂]
    rw [inner_complexToRealEuclidean_I_smul_eq_im, inner_self_eq_norm_sq_to_K, hu]
    simp
  have horth₂₁ : inner ℝ u₁ u₂ = 0 := by
    rw [real_inner_comm, horth₁₂]
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [v, p₀, hu₁]
    · simp [v, p₀, p₁, hp₀₁, horth₂₁]
    · simp [v, p₀, p₁, hp₀₁.symm, horth₁₂]
    · simp [v, p₁, hu₂]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d × Fin 2)) hv
  refine ⟨b, ?_, ?_⟩
  · exact hb p₀ (Or.inl rfl)
  · exact hb p₁ (Or.inr rfl)

/-- Under the uniform (Haar) probability measure on the unit sphere of
$\mathbb{C}^d \cong \mathbb{R}^{d \times 2}$ ($d \ge 2$), for any fixed unit vector
$u \in \mathbb{C}^d$, the squared inner product $t = |\langle u, v\rangle|^2$ has the
$\mathrm{Beta}(1, d - 1)$ distribution (with density $(d - 1)(1 - t)^{d - 2}$ on $[0, 1]$). -/
theorem map_sq_inner_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d × Fin 2))).map
      (fun w => ‖⟪u, (complexToRealEuclidean d).symm w.val⟫‖ ^ 2) =
      betaMeasure 1 ((d : ℝ) - 1) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let p₀ : Fin d × Fin 2 := (i₀, 0)
  let p₁ : Fin d × Fin 2 := (i₀, 1)
  let s₀ : Finset (Fin d × Fin 2) := {p₀, p₁}
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    exact Fin.zero_ne_one (congrArg Prod.snd h)
  obtain ⟨b, hb₀, hb₁⟩ := exists_orthonormalBasis_complexPlane (by omega : 1 ≤ d) hu
  let g : sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 :=
    Subtype.map b.repr fun x hx => by simpa using hx
  let f : sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 → ℝ :=
    fun z => ∑ p ∈ s₀, (z.val p) ^ 2
  have hg_meas : Measurable g := b.repr.continuous.measurable.subtype_map _
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hcomp : (fun w : sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 =>
      ‖⟪u, (complexToRealEuclidean d).symm w.val⟫‖ ^ 2) = f ∘ g := by
    funext w
    dsimp [f, g, s₀]
    rw [Finset.sum_pair hp₀₁, Subtype.map_coe,
      b.repr_apply_apply w.val p₀, b.repr_apply_apply w.val p₁, hb₀, hb₁]
    have h := norm_inner_sq_eq_add_real_inner_sq u ((complexToRealEuclidean d).symm w.val)
    simpa using h
  have hs₀_nonempty : s₀.Nonempty := Finset.insert_nonempty p₀ {p₁}
  have hs₀c_nonempty : s₀ᶜ.Nonempty := by
    refine ⟨(i₁, 0), Finset.mem_compl.mpr ?_⟩
    simp only [s₀, p₀, p₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    have hi : i₁ ≠ i₀ := by
      intro h
      have : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    exact ⟨fun h => hi h.1, fun h => hi h.1⟩
  have hs₀_card : s₀.card = 2 := Finset.card_pair hp₀₁
  have hs₀c_card : ((s₀ᶜ.card : ℝ) / 2) = (d : ℝ) - 1 := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hs₀_card]
    have hle : 2 ≤ d * 2 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hs₀_div : ((s₀.card : ℝ) / 2) = 1 := by
    rw [hs₀_card]
    norm_num
  rw [hcomp, ← Measure.map_map hf_meas hg_meas, b.repr.map_uniformSphereMeasure,
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs₀_nonempty hs₀c_nonempty,
    hs₀_div, hs₀c_card]

/-- **Spherical cap measure on $\mathbb{C}^d \cong \mathbb{R}^{2d}$**:
for $d \ge 2$, any unit vector $u \in \mathbb{C}^d$, and any threshold $\varepsilon \in (0, 1)$,
the uniform probability measure of the spherical cap
$\{w \in S(\mathbb{R}^{2d}) : |\langle u, \Phi^{-1}(w)\rangle|^2 > \varepsilon\}$ equals
$(1 - \varepsilon)^{d - 1}$. -/
theorem uniformSphereMeasure_sq_inner_gt {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d × Fin 2))).real
      {w | ε < ‖⟪u, (complexToRealEuclidean d).symm w.val⟫‖ ^ 2} =
      (1 - ε) ^ (d - 1) := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 → ℝ :=
    fun w => ‖⟪u, (complexToRealEuclidean d).symm w.val⟫‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    unfold Φ
    fun_prop
  have hset : {w : sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 | ε < Φ w} = Φ ⁻¹' Ioi ε := rfl
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [hset, measureReal_def,
    ← Measure.map_apply hΦ_cont.measurable measurableSet_Ioi, ← measureReal_def,
    map_sq_inner_uniformSphereMeasure hd hu,
    TauCeti.Probability.measureReal_Ioi_betaMeasure one_pos hd1_pos ε,
    TauCeti.regularizedIncompleteBeta_one_left hd1_pos hε.1.le hε.2.le, sub_sub_cancel]
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : 1 ≤ d := by omega
    simp [Nat.cast_sub this]
  rw [← hd_sub, Real.rpow_natCast]

/-- Union-bound inequality for random packing on the complex unit sphere:
for $d \ge 2$, $\varepsilon \in (0, 1)$, and $K \ge 1$ with
$K \le (1 - \varepsilon)^{-(d - 1) / 2}$,
$$\frac{K(K - 1)}{2} (1 - \varepsilon)^{d - 1} < 1.$$ -/
theorem packing_union_bound_lt_one {d K : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : ε ∈ Ioo (0 : ℝ) 1) (hK : 1 ≤ K)
    (hK_le : (K : ℝ) ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2)) :
    ((K : ℝ) * ((K : ℝ) - 1) / 2) * (1 - ε) ^ (d - 1) < 1 := by
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpair_lt_sq : (K : ℝ) * ((K : ℝ) - 1) / 2 < (K : ℝ) ^ 2 := by
    nlinarith
  have hsq_le : (K : ℝ) ^ 2 ≤ (1 - ε) ^ (-((d : ℝ) - 1)) := by
    have hpow := pow_le_pow_left₀ hK_pos.le hK_le 2
    have hrpow : ((1 - ε) ^ (-((d : ℝ) - 1) / 2)) ^ (2 : ℕ) =
        (1 - ε) ^ (-((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1ε_pos.le]
      push_cast
      ring_nf
    rwa [hrpow] at hpow
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : 1 ≤ d := by omega
    simp [Nat.cast_sub this]
  have hprod_eq_one : (1 - ε) ^ (-((d : ℝ) - 1)) * (1 - ε) ^ (d - 1) = 1 := by
    rw [← Real.rpow_natCast (1 - ε) (d - 1), hd_sub, ← Real.rpow_add h1ε_pos]
    simp
  have hcap_pos : 0 < (1 - ε) ^ (d - 1) := pow_pos h1ε_pos (d - 1)
  calc
    ((K : ℝ) * ((K : ℝ) - 1) / 2) * (1 - ε) ^ (d - 1)
      < (K : ℝ) ^ 2 * (1 - ε) ^ (d - 1) :=
        mul_lt_mul_of_pos_right hpair_lt_sq hcap_pos
    _ ≤ (1 - ε) ^ (-((d : ℝ) - 1)) * (1 - ε) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hsq_le hcap_pos.le
    _ = 1 := hprod_eq_one

/-- Inductive single-step union bound: if $(m + 1) \le (1 - \varepsilon)^{-(d - 1) / 2}$ with
$d \ge 2$ and $\varepsilon \in (0, 1)$, then $m (1 - \varepsilon)^{d - 1} < 1$. -/
private lemma step_union_bound_lt_one {d m : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hm_le : ((m + 1 : ℕ) : ℝ) ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2)) :
    (m : ℝ) * (1 - ε) ^ (d - 1) < 1 := by
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hm_lt_sq : (m : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hm1_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
  have hsq_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 - ε) ^ (-((d : ℝ) - 1)) := by
    have hpow := pow_le_pow_left₀ hm1_nonneg hm_le 2
    have hrpow : ((1 - ε) ^ (-((d : ℝ) - 1) / 2)) ^ (2 : ℕ) =
        (1 - ε) ^ (-((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1ε_pos.le]
      push_cast
      ring_nf
    rwa [hrpow] at hpow
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : 1 ≤ d := by omega
    simp [Nat.cast_sub this]
  have hprod_eq_one : (1 - ε) ^ (-((d : ℝ) - 1)) * (1 - ε) ^ (d - 1) = 1 := by
    rw [← Real.rpow_natCast (1 - ε) (d - 1), hd_sub, ← Real.rpow_add h1ε_pos]
    simp
  have hcap_pos : 0 < (1 - ε) ^ (d - 1) := pow_pos h1ε_pos (d - 1)
  calc
    (m : ℝ) * (1 - ε) ^ (d - 1)
      < ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - ε) ^ (d - 1) :=
        mul_lt_mul_of_pos_right hm_lt_sq hcap_pos
    _ ≤ (1 - ε) ^ (-((d : ℝ) - 1)) * (1 - ε) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hsq_le hcap_pos.le
    _ = 1 := hprod_eq_one

/-- **Finite-dimensional record packing, exponential random packing existence**:
for every $d \ge 2$, every fixed $\varepsilon \in (0, 1)$, and every integer
$$K \le (1 - \varepsilon)^{-(d - 1) / 2},$$
there exists a family of $K$ unit vectors $R_1, \dots, R_K \in \mathbb{C}^d$ with all pairwise
squared fidelities at most $\varepsilon$. -/
theorem exists_exponential_record_packing {d K : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hK : (K : ℝ) ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2)) :
    ∃ R : Fin K → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖R i‖ = 1) ∧ ∀ i j : Fin K, i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε := by
  induction K with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    have hm_le : (m : ℝ) ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2) := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact this.trans hK
    obtain ⟨R, hR_norm, hR_pair⟩ := ih hm_le
    have : Nonempty (Fin d × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d × Fin 2)) := inferInstance
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d × Fin 2))
    let badCap : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1) :=
      fun i => {w | ε < ‖⟪R i, (complexToRealEuclidean d).symm w.val⟫‖ ^ 2}
    have hbad_sum : μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), badCap i) < 1 := by
      calc
        μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), badCap i)
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), μ.real (badCap i) :=
            measureReal_biUnion_finset_le _ _
        _ = ∑ _i : Fin m, (1 - ε) ^ (d - 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact uniformSphereMeasure_sq_inner_gt hd (hR_norm i) hε
        _ = (m : ℝ) * (1 - ε) ^ (d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < 1 := step_union_bound_lt_one hd hε hK
    have huniv : μ.real univ = 1 := probReal_univ
    have hne_univ : (⋃ i ∈ (Finset.univ : Finset (Fin m)), badCap i) ≠ univ := by
      intro heq
      rw [heq, huniv] at hbad_sum
      exact lt_irrefl 1 hbad_sum
    obtain ⟨w, hw⟩ := nonempty_compl.mpr hne_univ
    let v : EuclideanSpace ℂ (Fin d) := (complexToRealEuclidean d).symm w.val
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v]
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp w.property
    have hw_le : ∀ i : Fin m, ‖⟪R i, v⟫‖ ^ 2 ≤ ε := by
      intro i
      by_contra hlt
      have hmem : w ∈ ⋃ j ∈ (Finset.univ : Finset (Fin m)), badCap j :=
        mem_biUnion (Finset.mem_univ i) (not_le.mp hlt)
      exact hw hmem
    refine ⟨Fin.snoc R v, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hv_norm
      | cast j => simpa using hR_norm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact False.elim (hij rfl)
        | cast j =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [norm_inner_symm]
          exact hw_le j
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hw_le i
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact hR_pair i j fun h => hij (congrArg Fin.castSucc h)

/-- Existence of a `RecordFamily (Fin K) (EuclideanSpace ℂ (Fin d))` of exponential size
$K \le (1 - \varepsilon)^{-(d - 1) / 2}$ with all distinct pairwise squared two-point fidelities at
most $\varepsilon$. -/
theorem exists_exponential_recordFamily_packing {d K : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hK : (K : ℝ) ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2)) :
    ∃ r : RecordFamily (Fin K) (EuclideanSpace ℂ (Fin d)),
      ∀ i j : Fin K, i ≠ j → r.twoPointFidelity i j ^ 2 ≤ ε := by
  obtain ⟨R, hR_norm, hR_pair⟩ := exists_exponential_record_packing hd hε hK
  exact ⟨⟨R, hR_norm⟩, hR_pair⟩

/-- **Explicit exponential floor corollary**:
for every $d \ge 2$ and $\varepsilon \in (0, 1)$, there exists a family of
$$K = \left\lfloor (1 - \varepsilon)^{-(d - 1) / 2} \right\rfloor$$
unit vectors in $\mathbb{C}^d$ with all pairwise squared fidelities at most $\varepsilon$. -/
theorem exists_floor_exponential_record_packing {d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let K := ⌊(1 - ε) ^ (-((d : ℝ) - 1) / 2)⌋₊
    ∃ R : Fin K → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖R i‖ = 1) ∧ ∀ i j : Fin K, i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε := by
  intro K
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hpos : 0 ≤ (1 - ε) ^ (-((d : ℝ) - 1) / 2) := Real.rpow_nonneg h1ε_pos.le _
  exact exists_exponential_record_packing hd hε (Nat.floor_le hpos)

/-! ### 3. Branching Depth Bounds in the Finite Permutation Bath -/

/-- **Near-orthogonal Welch bound on branching tree size**:
if $M$ steps of $A$-ary branching ($K = A^M$ histories) are represented by unit record vectors in
$\mathbb{C}^{d_{\mathcal{P}}}$ ($d_{\mathcal{P}} \ge 1$) with pairwise squared overlap
$\varepsilon \le c / d_{\mathcal{P}}$ for some $0 \le c < 1$, then
$$A^M \le \frac{d_{\mathcal{P}}}{1 - c}.$$ -/
theorem branching_tree_welch_card_bound {dP A M : ℕ} {ε c : ℝ}
    (hdP : 1 ≤ dP) (hc : c < 1)
    {R : Fin (A ^ M) → EuclideanSpace ℂ (Fin dP)} (hR : ∀ i, ‖R i‖ = 1)
    (hε : ∀ i j : Fin (A ^ M), i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε)
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ c / (dP : ℝ)) :
    (A : ℝ) ^ M ≤ (dP : ℝ) / (1 - c) := by
  have hdP_pos : (0 : ℝ) < (dP : ℝ) := by
    have : 0 < dP := by omega
    exact_mod_cast this
  have hε_lt : ε < 1 / (dP : ℝ) :=
    hε_le.trans_lt ((div_lt_div_iff_of_pos_right hdP_pos).mpr hc)
  have hwelch := record_packing_welch_bound hdP hR hε hε_lt
  rw [Nat.cast_pow] at hwelch
  have hdP_ε : (dP : ℝ) * ε ≤ c := (le_div_iff₀' hdP_pos).mp hε_le
  have h1c_pos : 0 < 1 - c := by linarith
  have hdenom_ge : 1 - c ≤ 1 - (dP : ℝ) * ε := by linarith
  have hdenom_pos : 0 < 1 - (dP : ℝ) * ε := by linarith
  have hnum_le : (dP : ℝ) * (1 - ε) ≤ (dP : ℝ) := by
    nlinarith
  calc
    (A : ℝ) ^ M ≤ (dP : ℝ) * (1 - ε) / (1 - (dP : ℝ) * ε) := hwelch
    _ ≤ (dP : ℝ) / (1 - (dP : ℝ) * ε) :=
        div_le_div_of_nonneg_right hnum_le hdenom_pos.le
    _ ≤ (dP : ℝ) / (1 - c) :=
        div_le_div_of_nonneg_left hdP_pos.le h1c_pos hdenom_ge

/-- **Near-orthogonal Welch logarithmic bound on branching depth**:
if $A \ge 2$ and $M$ steps of $A$-ary branching ($K = A^M$) admit unit record vectors in
$\mathbb{C}^{d_{\mathcal{P}}}$ ($d_{\mathcal{P}} \ge 1$) with pairwise squared overlap
$\varepsilon \le c / d_{\mathcal{P}}$ ($0 \le c < 1$), then
$$M \le \frac{\log(d_{\mathcal{P}} / (1 - c))}{\log A}.$$ -/
theorem branching_tree_welch_depth_bound {dP A M : ℕ} {ε c : ℝ}
    (hdP : 1 ≤ dP) (hA : 2 ≤ A) (hc : c < 1)
    {R : Fin (A ^ M) → EuclideanSpace ℂ (Fin dP)} (hR : ∀ i, ‖R i‖ = 1)
    (hε : ∀ i j : Fin (A ^ M), i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε)
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ c / (dP : ℝ)) :
    (M : ℝ) ≤ Real.log ((dP : ℝ) / (1 - c)) / Real.log (A : ℝ) := by
  have hcard := branching_tree_welch_card_bound hdP hc hR hε hε_nonneg hε_le
  have hA_gt_one : (1 : ℝ) < (A : ℝ) := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA_gt_one
  have hpow_pos : (0 : ℝ) < (A : ℝ) ^ M := pow_pos hA_pos M
  have hlog_le := Real.log_le_log hpow_pos hcard
  rw [Real.log_pow] at hlog_le
  rwa [le_div_iff₀ hlogA_pos]

/-- If the branching depth $M$ satisfies
$$M \le \frac{d_{\mathcal{P}} - 1}{2 \log A} \log \frac{1}{1 - \varepsilon}$$
for $d_{\mathcal{P}} \ge 2$, $A \ge 2$, and $\varepsilon \in (0, 1)$, then the number of
histories $K = A^M$ satisfies $A^M \le (1 - \varepsilon)^{-(d_{\mathcal{P}} - 1) / 2}$. -/
theorem branching_tree_exponential_card_le {dP A M : ℕ} {ε : ℝ}
    (hA : 2 ≤ A) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hM : (M : ℝ) ≤
      ((dP : ℝ) - 1) / (2 * Real.log (A : ℝ)) * Real.log (1 / (1 - ε))) :
    ((A ^ M : ℕ) : ℝ) ≤ (1 - ε) ^ (-((dP : ℝ) - 1) / 2) := by
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hA_gt_one : (1 : ℝ) < (A : ℝ) := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA_gt_one
  have h2logA_pos : 0 < 2 * Real.log (A : ℝ) := by positivity
  have hmul : (M : ℝ) * Real.log (A : ℝ) ≤
      (-((dP : ℝ) - 1) / 2) * Real.log (1 - ε) := by
    have hlog_inv : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv] at hM
    have h1 := mul_le_mul_of_nonneg_right hM hlogA_pos.le
    have h2 : ((dP : ℝ) - 1) / (2 * Real.log (A : ℝ)) * (-Real.log (1 - ε)) *
        Real.log (A : ℝ) = (-((dP : ℝ) - 1) / 2) * Real.log (1 - ε) := by
      field_simp [hlogA_pos.ne']
    linarith
  rw [Nat.cast_pow]
  have hLHS : (A : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log (A : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hA_pos, mul_comm]
  have hRHS : (1 - ε) ^ (-((dP : ℝ) - 1) / 2) =
      Real.exp ((-((dP : ℝ) - 1) / 2) * Real.log (1 - ε)) := by
    rw [Real.rpow_def_of_pos h1ε_pos, mul_comm]
  rw [hLHS, hRHS]
  exact Real.exp_le_exp.mpr hmul

/-- **Dimensional non-obstruction for linear branching depth at fixed fidelity threshold**:
for every $d_{\mathcal{P}} \ge 2$, $A \ge 2$, $\varepsilon \in (0, 1)$, and branching depth
$$M \le \frac{d_{\mathcal{P}} - 1}{2 \log A} \log \frac{1}{1 - \varepsilon},$$
there exists a family of $K = A^M$ unit record vectors in $\mathbb{C}^{d_{\mathcal{P}}}$ with all
pairwise squared fidelities at most $\varepsilon$. -/
theorem exists_branching_tree_record_packing {dP A M : ℕ} {ε : ℝ}
    (hdP : 2 ≤ dP) (hA : 2 ≤ A) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hM : (M : ℝ) ≤
      ((dP : ℝ) - 1) / (2 * Real.log (A : ℝ)) * Real.log (1 / (1 - ε))) :
    ∃ R : Fin (A ^ M) → EuclideanSpace ℂ (Fin dP),
      (∀ i, ‖R i‖ = 1) ∧ ∀ i j : Fin (A ^ M), i ≠ j → ‖⟪R i, R j⟫‖ ^ 2 ≤ ε :=
  exists_exponential_record_packing hdP hε (branching_tree_exponential_card_le hA hε hM)

end Papers.arxiv_2609_37375
