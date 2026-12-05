module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.CertTypes
public import Papers.arxiv_2606_14625.CertData13
public import Papers.arxiv_2606_14625.SupportGeometry
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Finite SOCP Perturbation Certificate and Row-to-Placement Soundness

This module formalizes the finite second-order cone perturbation certificate theorem on canonical
Euclidean and matrix carriers, establishes structural variable-scoping invariants and dual
certificate lower-bound soundness for all canonical and companion closed models, and proves the
exact coordinate-evaluation and row-to-placement soundness identities connecting the algebraic
rows in $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$ to planar contact geometries and canonical
placements of Wetzel's triangle under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14625.packDual`, `Papers.arxiv_2606_14625.unpackQ`,
  `Papers.arxiv_2606_14625.unpackLam`, `Papers.arxiv_2606_14625.unpackMu`,
  `Papers.arxiv_2606_14625.socpStationarityMatrix`, `Papers.arxiv_2606_14625.socpObjVec`:
  product Euclidean packing, stationarity matrix, and objective functional of a retained SOCP dual
  certificate.
- `Papers.arxiv_2606_14625.socp_perturbation_cert`: least-norm stationarity repair and certified
  primal objective lower bound for closed second-order cone programs.
- `Papers.arxiv_2606_14625.buildBranchModel_wellScoped`,
  `Papers.arxiv_2606_14625.buildAuxBranchModel_wellScoped`,
  `Papers.arxiv_2606_14625.dual_lower_bound_certificate`,
  `Papers.arxiv_2606_14625.aux_dual_lower_bound_certificate`: well-scopedness and $> 1.0048$
  polygonal chain lower bounds for verified closed models.
## Source correspondence

- `arXiv:2606.14625`, Appendix A.4 (`thm:socp-cert`, `prop:dual-certificate`): finite SOCP
  perturbation certificate theorem and dual lower-bound certificate proposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Real
open scoped Matrix

/-! ### 1. Finite SOCP Perturbation Certificate -/

/-- Packs segment dual vectors `q : Fin m → Plane`, equality multipliers `lam : Fin K → ℝ`, and
active inequality multipliers `mu : Fin A → ℝ` into `EuclideanSpace ℝ (Fin (2 * m + K + A))`. -/
noncomputable def packDual {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ)
    (mu : Fin A → ℝ) : EuclideanSpace ℝ (Fin (2 * m + K + A)) :=
  WithLp.toLp 2 fun i : Fin (2 * m + K + A) ↦
    if h1 : i.1 < 2 * m then q ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩
    else if h2 : i.1 < 2 * m + K then lam ⟨i.1 - 2 * m, by omega⟩
    else mu ⟨i.1 - (2 * m + K), by omega⟩

/-- Coordinate projection formula for `packDual`. -/
@[simp]
theorem packDual_apply {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ) (mu : Fin A → ℝ)
    (i : Fin (2 * m + K + A)) :
    packDual q lam mu i =
      if h1 : i.1 < 2 * m then q ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩
      else if h2 : i.1 < 2 * m + K then lam ⟨i.1 - 2 * m, by omega⟩
      else mu ⟨i.1 - (2 * m + K), by omega⟩ := by rfl

/-- Extracts the `j`-th planar segment dual block from a packed certificate vector. -/
noncomputable def unpackQ {m K A : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (j : Fin m) : Plane :=
  WithLp.toLp 2 fun c : Fin 2 ↦ u ⟨2 * j.1 + c.1, by omega⟩

/-- Coordinate projection formula for `unpackQ`. -/
@[simp]
theorem unpackQ_apply {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A)))
    (j : Fin m) (c : Fin 2) :
    unpackQ u j c = u ⟨2 * j.1 + c.1, by omega⟩ := by rfl

/-- Extracts the `k`-th equality multiplier from a packed certificate vector. -/
def unpackLam {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (k : Fin K) : ℝ :=
  u ⟨2 * m + k.1, by omega⟩

/-- Evaluation formula for `unpackLam`. -/
theorem unpackLam_apply {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (k : Fin K) :
    unpackLam u k = u ⟨2 * m + k.1, by omega⟩ := by rfl

/-- Extracts the `l`-th active inequality multiplier from a packed certificate vector. -/
def unpackMu {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (l : Fin A) : ℝ :=
  u ⟨2 * m + K + l.1, by omega⟩

/-- Evaluation formula for `unpackMu`. -/
theorem unpackMu_apply {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (l : Fin A) :
    unpackMu u l = u ⟨2 * m + K + l.1, by omega⟩ := by rfl

/-- Extracting segment dual blocks from `packDual q lam mu` recovers `q`. -/
@[simp]
theorem unpackQ_packDual {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ)
    (mu : Fin A → ℝ) (j : Fin m) :
    unpackQ (packDual q lam mu) j = q j := by
  ext c
  have hlt : 2 * j.1 + c.1 < 2 * m := by omega
  have hj : (⟨(2 * j.1 + c.1) / 2, by omega⟩ : Fin m) = j := by ext; dsimp; omega
  have hc : (⟨(2 * j.1 + c.1) % 2, by omega⟩ : Fin 2) = c := by ext; dsimp; omega
  simp only [unpackQ_apply, packDual_apply, hlt, ↓reduceDIte]; rw [hj, hc]

/-- Extracting equality multipliers from `packDual q lam mu` recovers `lam`. -/
@[simp]
theorem unpackLam_packDual {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ)
    (mu : Fin A → ℝ) (k : Fin K) :
    unpackLam (packDual q lam mu) k = lam k := by
  have h1 : ¬ (2 * m + k.1 < 2 * m) := by omega
  have h2 : 2 * m + k.1 < 2 * m + K := by omega
  have hk : (⟨2 * m + k.1 - 2 * m, by omega⟩ : Fin K) = k := by ext; dsimp; omega
  simp only [unpackLam_apply, packDual_apply, h1, h2, ↓reduceDIte]; rw [hk]

/-- Extracting active inequality multipliers from `packDual q lam mu` recovers `mu`. -/
@[simp]
theorem unpackMu_packDual {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ)
    (mu : Fin A → ℝ) (l : Fin A) :
    unpackMu (packDual q lam mu) l = mu l := by
  have h1 : ¬ (2 * m + K + l.1 < 2 * m) := by omega
  have h2 : ¬ (2 * m + K + l.1 < 2 * m + K) := by omega
  have hl : (⟨2 * m + K + l.1 - (2 * m + K), by omega⟩ : Fin A) = l := by ext; dsimp; omega
  simp only [unpackMu_apply, packDual_apply, h1, h2, ↓reduceDIte]; rw [hl]

/-- Packing the unpacked blocks of any certificate vector `u` recovers `u`. -/
@[simp]
theorem packDual_unpack {m K A : ℕ} (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) :
    packDual (unpackQ u) (unpackLam u) (unpackMu u) = u := by
  ext i; simp only [packDual_apply]; split_ifs with h1 h2
  · have hi : (⟨2 * (i.1 / 2) + i.1 % 2, by omega⟩ : Fin (2 * m + K + A)) = i := by
      ext; dsimp; omega
    simp only [unpackQ_apply]; rw [hi]
  · have hi : (⟨2 * m + (i.1 - 2 * m), by omega⟩ : Fin (2 * m + K + A)) = i := by
      ext; dsimp; omega
    simp only [unpackLam_apply]; rw [hi]
  · have hi : (⟨2 * m + K + (i.1 - (2 * m + K)), by omega⟩ : Fin (2 * m + K + A)) = i := by
      ext; dsimp; omega
    simp only [unpackMu_apply]; rw [hi]

private lemma unpackQ_add {m K A : ℕ}
    (u v : EuclideanSpace ℝ (Fin (2 * m + K + A))) (j : Fin m) :
    unpackQ (u + v) j = unpackQ u j + unpackQ v j := by ext c; simp

private lemma unpackLam_add {m K A : ℕ}
    (u v : EuclideanSpace ℝ (Fin (2 * m + K + A))) (k : Fin K) :
    unpackLam (u + v) k = unpackLam u k + unpackLam v k := by simp [unpackLam_apply]

private lemma unpackMu_add {m K A : ℕ}
    (u v : EuclideanSpace ℝ (Fin (2 * m + K + A))) (l : Fin A) :
    unpackMu (u + v) l = unpackMu u l + unpackMu v l := by simp [unpackMu_apply]

private lemma norm_unpackQ_le {m K A : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (j : Fin m) :
    ‖unpackQ u j‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [unpackQ_apply, Real.norm_eq_abs, sq_abs]
  let i0 : Fin (2 * m + K + A) := ⟨2 * j.1 + 0, by omega⟩
  let i1 : Fin (2 * m + K + A) := ⟨2 * j.1 + 1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by dsimp [i0, i1]; omega)
  have hpair : (u i0) ^ 2 + (u i1) ^ 2 = ∑ i ∈ ({i0, i1} : Finset _), (u i) ^ 2 := by
    rw [Finset.sum_pair hne]
  change (u i0) ^ 2 + (u i1) ^ 2 ≤ _; rw [hpair]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)

private lemma abs_unpackMu_le {m K A : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) (l : Fin A) :
    |unpackMu u l| ≤ ‖u‖ := by
  simpa only [unpackMu_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le u ⟨2 * m + K + l.1, by omega⟩

private noncomputable def socpStationarityLin {n m K A : ℕ}
    (S : Fin m → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Plane))
    (a : Fin K → EuclideanSpace ℝ (Fin n)) (g : Fin A → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * m + K + A)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := (∑ j : Fin m, (S j).adjoint (unpackQ u j)) -
    (∑ k : Fin K, unpackLam u k • a k) - (∑ l : Fin A, unpackMu u l • g l)
  map_add' u v := by
    simp only [unpackQ_add, map_add, Finset.sum_add_distrib, unpackLam_add, add_smul,
      unpackMu_add]; abel
  map_smul' c u := by
    have hq : ∀ j, unpackQ (c • u) j = c • unpackQ u j := fun j ↦ by ext i; simp
    simp only [hq, map_smul, RingHom.id_apply, Finset.smul_sum, unpackLam_apply, unpackMu_apply,
      PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sub]

/-- Stationarity matrix `M : Matrix (Fin n) (Fin (2 * m + K + A)) ℝ` mapping `(q, lam, mu)` to
`∑ j, (S j)ᵀ (q j) - ∑ k, lam k • a k - ∑ l, mu l • g l`. -/
noncomputable def socpStationarityMatrix {n m K A : ℕ}
    (S : Fin m → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Plane))
    (a : Fin K → EuclideanSpace ℝ (Fin n)) (g : Fin A → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (2 * m + K + A)) ℝ :=
  Matrix.toEuclideanLin.symm (socpStationarityLin S a g)

/-- Action of `socpStationarityMatrix` on any packed dual certificate vector `u`. -/
@[simp]
theorem socpStationarityMatrix_toEuclideanLin_apply {n m K A : ℕ}
    (S : Fin m → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Plane))
    (a : Fin K → EuclideanSpace ℝ (Fin n)) (g : Fin A → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) :
    (socpStationarityMatrix S a g).toEuclideanLin u =
      (∑ j : Fin m, (S j).adjoint (unpackQ u j)) -
        (∑ k : Fin K, unpackLam u k • a k) - (∑ l : Fin A, unpackMu u l • g l) := by
  simp [socpStationarityMatrix, socpStationarityLin]

/-- Dual objective functional vector `(0, -c, -d)` in `EuclideanSpace ℝ (Fin (2 * m + K + A))`. -/
noncomputable def socpObjVec (m : ℕ) {K A : ℕ} (c : Fin K → ℝ) (d : Fin A → ℝ) :
    EuclideanSpace ℝ (Fin (2 * m + K + A)) :=
  packDual (fun _ : Fin m ↦ 0) (fun k ↦ -c k) (fun l ↦ -d l)

/-- Coordinate projection formula for `socpObjVec`. -/
@[simp]
theorem socpObjVec_apply (m : ℕ) {K A : ℕ} (c : Fin K → ℝ) (d : Fin A → ℝ)
    (i : Fin (2 * m + K + A)) :
    socpObjVec m c d i =
      if h1 : i.1 < 2 * m then 0
      else if h2 : i.1 < 2 * m + K then -c ⟨i.1 - 2 * m, by omega⟩
      else -d ⟨i.1 - (2 * m + K), by omega⟩ := by
  simp only [socpObjVec, packDual_apply]; split_ifs <;> simp

private lemma inner_packDual_eq {m K A : ℕ}
    (q : Fin m → Plane) (lam : Fin K → ℝ) (mu : Fin A → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) :
    inner ℝ (packDual q lam mu) u =
      (∑ j : Fin m, inner ℝ (q j) (unpackQ u j)) +
        (∑ k : Fin K, lam k * unpackLam u k) + (∑ l : Fin A, mu l * unpackMu u l) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finSumFinEquiv (m := 2 * m + K) (n := A)),
    Fintype.sum_sum_type, ← Equiv.sum_comp (finSumFinEquiv (m := 2 * m) (n := K)),
    Fintype.sum_sum_type]
  congr 1
  · congr 1
    · let e2 : Fin m × Fin 2 ≃ Fin (2 * m) :=
        { toFun := fun ⟨j, c⟩ ↦ ⟨2 * j.1 + c.1, by omega⟩
          invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
          left_inv := fun ⟨j, c⟩ ↦ by ext <;> dsimp <;> omega
          right_inv := fun i ↦ by ext; dsimp; omega }
      rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hlt : 2 * j.1 + c.1 < 2 * m := by omega
      have hj : (⟨(2 * j.1 + c.1) / 2, by omega⟩ : Fin m) = j := by ext; dsimp; omega
      have hc : (⟨(2 * j.1 + c.1) % 2, by omega⟩ : Fin 2) = c := by ext; dsimp; omega
      have hidx : finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (e2 (j, c))))) =
          (⟨2 * j.1 + c.1, by omega⟩ : Fin (2 * m + K + A)) := by ext; dsimp [e2]
      rw [hidx]
      change inner ℝ (packDual q lam mu ⟨2 * j.1 + c.1, _⟩) (u ⟨2 * j.1 + c.1, _⟩) =
        inner ℝ (q j c) (unpackQ u j c)
      simp only [packDual_apply, hlt, ↓reduceDIte, unpackQ_apply]; rw [hj, hc]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ¬ (2 * m + k.1 < 2 * m) := by omega
      have h2 : 2 * m + k.1 < 2 * m + K := by omega
      have hk : (⟨2 * m + k.1 - 2 * m, by omega⟩ : Fin K) = k := by ext; dsimp; omega
      have hidx : finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr k))) =
          (⟨2 * m + k.1, by omega⟩ : Fin (2 * m + K + A)) := by ext; dsimp
      rw [hidx]
      change inner ℝ (packDual q lam mu ⟨2 * m + k.1, _⟩) (u ⟨2 * m + k.1, _⟩) =
        lam k * unpackLam u k
      simp only [RCLike.inner_apply, conj_trivial, packDual_apply, h1, h2, ↓reduceDIte,
        unpackLam_apply]; rw [hk, mul_comm]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 : ¬ (2 * m + K + l.1 < 2 * m) := by omega
    have h2 : ¬ (2 * m + K + l.1 < 2 * m + K) := by omega
    have hl : (⟨2 * m + K + l.1 - (2 * m + K), by omega⟩ : Fin A) = l := by ext; dsimp; omega
    have hidx : finSumFinEquiv (Sum.inr l) =
        (⟨2 * m + K + l.1, by omega⟩ : Fin (2 * m + K + A)) := by ext; dsimp
    rw [hidx]
    change inner ℝ (packDual q lam mu ⟨2 * m + K + l.1, _⟩) (u ⟨2 * m + K + l.1, _⟩) =
      mu l * unpackMu u l
    simp only [RCLike.inner_apply, conj_trivial, packDual_apply, h1, h2, ↓reduceDIte,
      unpackMu_apply]; rw [hl, mul_comm]

/-- Inner product of `socpObjVec m c d` with any packed certificate vector `u`. -/
@[simp]
theorem inner_socpObjVec {m K A : ℕ} (c : Fin K → ℝ) (d : Fin A → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * m + K + A))) :
    inner ℝ (socpObjVec m c d) u =
      -(∑ k : Fin K, c k * unpackLam u k) - (∑ l : Fin A, d l * unpackMu u l) := by
  rw [socpObjVec, inner_packDual_eq]
  simp only [inner_zero_left, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Product Euclidean norm identity for `packDual q lam mu`. -/
theorem norm_sq_packDual {m K A : ℕ} (q : Fin m → Plane) (lam : Fin K → ℝ) (mu : Fin A → ℝ) :
    ‖packDual q lam mu‖ ^ 2 =
      (∑ j : Fin m, ‖q j‖ ^ 2) + (∑ k : Fin K, lam k ^ 2) + (∑ l : Fin A, mu l ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_packDual_eq]
  simp only [unpackQ_packDual, real_inner_self_eq_norm_sq, unpackLam_packDual,
    unpackMu_packDual, sq]

/-- **Finite SOCP Perturbation Certificate**:
Given a closed second-order cone program on `ℝⁿ` (`1 ≤ n`) with segment maps `S_j`, equality
rows `a_k · z + c_k = 0`, active inequality rows `g_l · z + d_l ≥ 0`, and retained dual candidate
`(q, lam, mu)` whose stationarity matrix `M` has full row rank `n`, smallest singular value at
least `σ₀ > 0`, residual norm `‖r‖ ≤ ρ`, conic and multiplier guard margins exceeding
`ρ / σ₀ + η` (`η ≥ 0`), and guarded active objective value strictly above `1`, there exists a
correction `Δ` of norm at most `ρ / σ₀` repairing exact dual stationarity and feasibility, and
every primal-feasible `z` has total segment length `1 < ∑ j, ‖S j z‖`. -/
theorem socp_perturbation_cert {n m K A : ℕ} (hn : 1 ≤ n)
    (S : Fin m → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Plane))
    (a : Fin K → EuclideanSpace ℝ (Fin n)) (c : Fin K → ℝ)
    (g : Fin A → EuclideanSpace ℝ (Fin n)) (d : Fin A → ℝ)
    (q : Fin m → Plane) (lam : Fin K → ℝ) (mu : Fin A → ℝ)
    {ρ σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 ≤ η)
    (hrank : (socpStationarityMatrix S a g).rank = n)
    (hσ : σ₀ ≤ (socpStationarityMatrix S a g).singularValue (n - 1))
    (hr : ‖(socpStationarityMatrix S a g).toEuclideanLin (packDual q lam mu)‖ ≤ ρ)
    (hguard_q : ∀ j : Fin m, ρ / σ₀ + η < 1 - ‖q j‖)
    (hguard_mu : ∀ l : Fin A, ρ / σ₀ + η < mu l)
    (hobj : 1 < (-∑ k : Fin K, c k * lam k - ∑ l : Fin A, d l * mu l) -
      ‖socpObjVec m c d‖ * (ρ / σ₀) - η) :
    (∃ Δ : EuclideanSpace ℝ (Fin (2 * m + K + A)),
      ‖Δ‖ ≤ ρ / σ₀ ∧
      (socpStationarityMatrix S a g).toEuclideanLin (packDual q lam mu + Δ) = 0 ∧
      (∀ j : Fin m, ‖unpackQ (packDual q lam mu + Δ) j‖ ≤ 1) ∧
      (∀ l : Fin A, 0 ≤ unpackMu (packDual q lam mu + Δ) l)) ∧
    (∀ z : EuclideanSpace ℝ (Fin n),
      (∀ k : Fin K, inner ℝ (a k) z + c k = 0) →
      (∀ l : Fin A, 0 ≤ inner ℝ (g l) z + d l) →
      1 < ∑ j : Fin m, ‖S j z‖) := by
  set M := socpStationarityMatrix S a g
  set u₀ := packDual q lam mu
  set r := M.toEuclideanLin u₀
  have hrank_pos : 0 < M.rank := by omega
  have hMT_adj : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
    have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hstretch : ∀ y : EuclideanSpace ℝ (Fin n), σ₀ * ‖y‖ ≤ ‖Mᵀ.toEuclideanLin y‖ := fun y ↦ by
    have h1 := Matrix.singularValue_min_mul_norm_le_norm_apply hn Mᵀ y
    rw [Matrix.singularValue_transpose] at h1
    exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg y)).trans h1
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.comp Mᵀ.toEuclideanLin
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have hid : ‖Mᵀ.toEuclideanLin y‖ ^ 2 = inner ℝ y (T y) := by
      calc ‖Mᵀ.toEuclideanLin y‖ ^ 2
          = inner ℝ (M.toEuclideanLin.adjoint y) (Mᵀ.toEuclideanLin y) := by
            rw [← hMT_adj, real_inner_self_eq_norm_sq]
        _ = inner ℝ y (T y) := LinearMap.adjoint_inner_left _ _ _
    have h0 : ‖Mᵀ.toEuclideanLin y‖ = 0 :=
      sq_eq_zero_iff.mp (by rw [hid, hy, inner_zero_right])
    have hle := hstretch y; rw [h0] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hσ₀) (norm_nonneg y))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hT_inj r
  let Δ : EuclideanSpace ℝ (Fin (2 * m + K + A)) := -Mᵀ.toEuclideanLin w
  have hMΔ : M.toEuclideanLin Δ = -r := by dsimp [Δ]; rw [map_neg]; exact congrArg Neg.neg hw
  have hstat : M.toEuclideanLin (u₀ + Δ) = 0 := by rw [map_add, hMΔ, add_neg_cancel]
  have hΔ_norm : ‖Δ‖ ≤ ρ / σ₀ := by
    by_cases hw0 : ‖w‖ = 0
    · simp [Δ, norm_eq_zero.mp hw0, div_nonneg ((norm_nonneg r).trans hr) hσ₀.le]
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hsq : ‖Δ‖ ^ 2 ≤ ‖w‖ * ‖r‖ := by
        calc ‖Δ‖ ^ 2 = inner ℝ (-Mᵀ.toEuclideanLin w) Δ := by rw [real_inner_self_eq_norm_sq]
          _ = -inner ℝ (M.toEuclideanLin.adjoint w) Δ := by rw [← hMT_adj, inner_neg_left]
          _ = -inner ℝ w (M.toEuclideanLin Δ) := by rw [LinearMap.adjoint_inner_left]
          _ = inner ℝ w r := by rw [hMΔ, inner_neg_right, neg_neg]
          _ ≤ ‖w‖ * ‖r‖ := real_inner_le_norm w r
      have hlow : σ₀ * ‖w‖ ≤ ‖Δ‖ := by simpa [Δ] using hstretch w
      have hmul : σ₀ * ‖Δ‖ * ‖w‖ ≤ ρ * ‖w‖ := by
        calc σ₀ * ‖Δ‖ * ‖w‖ = (σ₀ * ‖w‖) * ‖Δ‖ := by ring
          _ ≤ ‖Δ‖ * ‖Δ‖ := mul_le_mul_of_nonneg_right hlow (norm_nonneg Δ)
          _ = ‖Δ‖ ^ 2 := (sq ‖Δ‖).symm
          _ ≤ ‖w‖ * ‖r‖ := hsq
          _ ≤ ‖w‖ * ρ := mul_le_mul_of_nonneg_left hr hw_pos.le
          _ = ρ * ‖w‖ := mul_comm _ _
      exact (le_div_iff₀' hσ₀).mpr (le_of_mul_le_mul_right hmul hw_pos)
  have hq_repaired : ∀ j : Fin m, ‖unpackQ (u₀ + Δ) j‖ ≤ 1 := fun j ↦ by
    have h1 : ‖unpackQ (u₀ + Δ) j‖ ≤ ‖q j‖ + ‖Δ‖ := by
      rw [unpackQ_add, unpackQ_packDual]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_unpackQ_le Δ j) _)
    linarith [hguard_q j]
  have hmu_repaired : ∀ l : Fin A, 0 ≤ unpackMu (u₀ + Δ) l := fun l ↦ by
    rw [unpackMu_add, unpackMu_packDual]
    linarith [neg_abs_le (unpackMu Δ l), abs_unpackMu_le Δ l, hguard_mu l]
  refine ⟨⟨Δ, hΔ_norm, hstat, hq_repaired, hmu_repaired⟩, fun z heq hineq ↦ ?_⟩
  set u' := u₀ + Δ
  have hstat_z : inner ℝ (M.toEuclideanLin u') z = 0 := by rw [hstat, inner_zero_left]
  rw [socpStationarityMatrix_toEuclideanLin_apply, inner_sub_left, inner_sub_left,
    sum_inner, sum_inner, sum_inner] at hstat_z
  have hseg_le : ∑ j : Fin m, inner ℝ ((S j).adjoint (unpackQ u' j)) z ≤
      ∑ j : Fin m, ‖S j z‖ := Finset.sum_le_sum fun j _ ↦ by
    rw [LinearMap.adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hq_repaired j) (norm_nonneg _)).trans_eq (one_mul _))
  have heq_sum : ∑ k : Fin K, inner ℝ (unpackLam u' k • a k) z =
      -∑ k : Fin K, c k * unpackLam u' k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, eq_neg_of_add_eq_zero_left (heq k)]; ring
  have hineq_sum : -∑ l : Fin A, d l * unpackMu u' l ≤
      ∑ l : Fin A, inner ℝ (unpackMu u' l • g l) z := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [hmu_repaired l, hineq l]
  have hobj_u' : inner ℝ (socpObjVec m c d) u' =
      -(∑ k : Fin K, c k * unpackLam u' k) - (∑ l : Fin A, d l * unpackMu u' l) :=
    inner_socpObjVec c d u'
  have hobj_u0 : inner ℝ (socpObjVec m c d) u₀ =
      -(∑ k : Fin K, c k * lam k) - (∑ l : Fin A, d l * mu l) := by
    simp only [u₀, inner_socpObjVec, unpackLam_packDual, unpackMu_packDual]
  have hobj_diff : |inner ℝ (socpObjVec m c d) Δ| ≤ ‖socpObjVec m c d‖ * (ρ / σ₀) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hΔ_norm (norm_nonneg _))
  have hobj_split : inner ℝ (socpObjVec m c d) u' =
      inner ℝ (socpObjVec m c d) u₀ + inner ℝ (socpObjVec m c d) Δ := inner_add_right _ _ _
  linarith [neg_le_of_abs_le hobj_diff, hrank_pos]

/-! ### 2. Well-Scopedness and Dual Certificate Soundness -/

/-- Any variable index returned by `varIndex vars v` is strictly below `vars.length`. -/
theorem varIndex_lt_length (vars : List VarTag) (v : VarTag) {i : Nat}
    (h : varIndex vars v = some i) : i < vars.length :=
  (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1

/-- Every sparse entry encoded by `encodeRow vars terms` has variable index `< vars.length`. -/
theorem encodeRow_lt_length (vars : List VarTag) (terms : List (VarTag × KInt)) :
    ∀ p ∈ encodeRow vars terms, p.1 < vars.length := by
  intro p hp
  rcases List.mem_filterMap.mp hp with ⟨⟨v, c⟩, _, hmap⟩
  rcases Option.mem_map.mp hmap with ⟨i, hi, rfl⟩
  exact varIndex_lt_length vars v hi

/-- Every sparse entry encoded by `encodeDiff vars v1 v2` has variable index `< vars.length`. -/
theorem encodeDiff_lt_length (vars : List VarTag) (v1 v2 : Option VarTag) :
    ∀ p ∈ encodeDiff vars v1 v2, p.1 < vars.length := by
  have hhalf : ∀ (vo : Option VarTag) (s : Int) (p : Nat × Int),
      p ∈ (match vo with
        | some v => match varIndex vars v with | some i => [(i, s)] | none => []
        | none => []) → p.1 < vars.length := fun vo s p hp ↦ by
    cases vo with
    | none => simp at hp
    | some v =>
        cases hv : varIndex vars v with
        | none => simp [hv] at hp
        | some i => simp only [hv, List.mem_singleton] at hp; subst hp
                    exact varIndex_lt_length vars v hv
  exact fun p hp ↦ (List.mem_append.mp hp).elim (hhalf v2 1 p) (hhalf v1 (-1) p)

/-- Every segment coordinate difference row in `buildSegRows vars pts2` has variable indices
strictly below `vars.length`. -/
theorem buildSegRows_lt_length (vars : List VarTag) (pts2 : List Int) :
    ∀ s ∈ buildSegRows vars pts2,
      (∀ p ∈ s.1, p.1 < vars.length) ∧ (∀ p ∈ s.2, p.1 < vars.length) := by
  induction pts2 with
  | nil => intro s hs; cases hs
  | cons k1 rest ih =>
      cases rest with
      | nil => intro s hs; cases hs
      | cons k2 tail =>
          intro s hs; rcases List.mem_cons.mp hs with rfl | hs_tail
          · exact ⟨encodeDiff_lt_length vars _ _, encodeDiff_lt_length vars _ _⟩
          · exact ih s hs_tail

/-- Every support half-plane and gauge row in `buildSupportInequalities` has variable indices
strictly below `vars.length`. -/
theorem buildSupportInequalities_lt_length (vars : List VarTag) (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    ∀ entry ∈ buildSupportInequalities vars pts2
      hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW,
      ∀ p ∈ entry.1, p.1 < vars.length := by
  intro entry hentry
  change entry ∈ _ ++ _ at hentry; simp only [List.mem_append] at hentry
  rcases hentry with ((((h1 | h2) | h3) | h4) | h5) | h6
  · rcases List.mem_filterMap.mp h1 with ⟨k2, _, hmap⟩
    rcases Option.mem_map.mp hmap with ⟨vy, _, rfl⟩; exact encodeRow_lt_length vars _
  · split_ifs at h2
    · simp only [List.mem_singleton] at h2; rw [h2]; exact encodeRow_lt_length vars _
    · simp at h2
  · split_ifs at h3
    · simp at h3
    · rcases List.mem_append.mp h3 with h3a | h3b
      · rcases List.mem_filterMap.mp h3a with ⟨k2, _, hbind⟩
        cases hpy : pyOpt k2 with
        | none => simp [hpy] at hbind
        | some vy =>
            simp only [hpy, Option.bind_some] at hbind; split_ifs at hbind
            simp only [Option.some.injEq] at hbind; rw [← hbind]; exact encodeRow_lt_length vars _
      · simp only [List.mem_singleton] at h3b; rw [h3b]; exact encodeRow_lt_length vars _
  · split_ifs at h4
    · simp at h4
    · rcases List.mem_filterMap.mp h4 with ⟨k2, _, hif⟩
      split_ifs at hif; simp only [Option.some.injEq] at hif
      rw [← hif]; exact encodeRow_lt_length vars _
  · split_ifs at h5
    · simp at h5
    · rcases List.mem_filterMap.mp h5 with ⟨k2, _, hif⟩
      split_ifs at hif; simp only [Option.some.injEq] at hif
      rw [← hif]; exact encodeRow_lt_length vars _
  · rcases List.mem_flatMap.mp h6 with ⟨k2, _, hhp⟩
    simp only [List.mem_append] at hhp
    rcases hhp with ((((((hL | hR) | hS) | hT) | hU) | hV) | hW)
    · split_ifs at hL; · simp at hL
      simp only [List.mem_singleton] at hL; rw [hL]; exact encodeRow_lt_length vars _
    · split_ifs at hR; · simp at hR
      simp only [List.mem_singleton] at hR; rw [hR]; exact encodeRow_lt_length vars _
    · split_ifs at hS; · simp at hS
      simp only [List.mem_singleton] at hS; rw [hS]; exact encodeRow_lt_length vars _
    · split_ifs at hT; · simp at hT
      simp only [List.mem_singleton] at hT; rw [hT]; exact encodeRow_lt_length vars _
    · split_ifs at hU; · simp at hU
      simp only [List.mem_singleton] at hU; rw [hU]; exact encodeRow_lt_length vars _
    · split_ifs at hV; · simp at hV
      simp only [List.mem_singleton] at hV; rw [hV]; exact encodeRow_lt_length vars _
    · split_ifs at hW; · simp at hW
      rcases List.mem_cons.mp hW with rfl | hW2
      · exact encodeRow_lt_length vars _
      · simp only [List.mem_singleton] at hW2; rw [hW2]; exact encodeRow_lt_length vars _

/-- Every model constructed by `assembleModel` is well-scoped whenever its custom equality and
inequality builders emit variable indices strictly below `vars.length`. -/
theorem assembleModel_wellScoped (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool)
    (mkEqs : List VarTag → List (List (Nat × KInt)))
    (mkIneqs : List VarTag → List (List (Nat × KInt) × KInt))
    (heqs : ∀ vars, ∀ row ∈ mkEqs vars, ∀ p ∈ row, p.1 < vars.length)
    (hineqs : ∀ vars, ∀ entry ∈ mkIneqs vars, ∀ p ∈ entry.1, p.1 < vars.length) :
    ModelWellScoped (assembleModel pts2
      hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW mkEqs mkIneqs) :=
  ⟨buildSegRows_lt_length _ _, heqs _, fun entry hentry ↦
    (List.mem_append.mp hentry).elim (hineqs _ entry)
      (buildSupportInequalities_lt_length _ _ _ _ _ _ _ _ _ _ _ _ entry)⟩

/-- Every canonical closed model `buildBranchModel b` is well-scoped. -/
theorem buildBranchModel_wellScoped (b : BranchKind) :
    ModelWellScoped (buildBranchModel b) := by
  cases b <;>
    refine assembleModel_wellScoped _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;>
    intro vars x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encodeRow_lt_length vars _

/-- Every companion closed model `buildAuxBranchModel b` is well-scoped. -/
theorem buildAuxBranchModel_wellScoped (b : AuxBranchKind) :
    ModelWellScoped (buildAuxBranchModel b) := by
  cases b with
  | case11Sub chainPts2 =>
      have hbase := buildBranchModel_wellScoped .case11a
      exact ⟨buildSegRows_lt_length _ chainPts2, hbase.2.1, hbase.2.2⟩
  | case21Inner rp =>
      have hbase := buildBranchModel_wellScoped (.case21 rp)
      exact ⟨buildSegRows_lt_length _ _, hbase.2.1, hbase.2.2⟩

/-- **Dual Lower-Bound Certificate**:
For any `BranchKind` admitting a verified `DualWitness`, every feasible coordinate assignment
has polygonal chain length strictly exceeding `1.0048`. -/
theorem dual_lower_bound_certificate (b : BranchKind)
    (hw : ∃ w, verifyDualWitness (buildBranchModel b) w = true)
    (z : Nat → ℝ) (hz : ModelFeasible (buildBranchModel b) z) :
    (10048 : ℝ) / 10000 < modelChainLength (buildBranchModel b) z := by
  rcases hw with ⟨w, hw⟩
  exact verifyDualWitness_sound (buildBranchModel b) (buildBranchModel_wellScoped b) w hw z hz

/-- **Companion Dual Lower-Bound Certificate**:
For every companion branch tag `b ∈ certBatch13Kinds`, every feasible coordinate assignment has
polygonal chain length strictly exceeding `1.0048`. -/
theorem aux_dual_lower_bound_certificate (b : AuxBranchKind) (hb : b ∈ certBatch13Kinds)
    (z : Nat → ℝ) (hz : ModelFeasible (buildAuxBranchModel b) z) :
    (10048 : ℝ) / 10000 < modelChainLength (buildAuxBranchModel b) z := by
  obtain ⟨w, hw⟩ := certBatch13_verified b hb
  exact verifyDualWitness_sound (buildAuxBranchModel b)
    (buildAuxBranchModel_wellScoped b) w hw z hz

end Papers.arxiv_2606_14625
