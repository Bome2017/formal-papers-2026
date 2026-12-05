module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs
public import Papers.arxiv_2610_04136.PlanarPolygons

import Mathlib.Analysis.Complex.Isometry

/-!
# Single-Block Orthogonal Symmetry and All-$\sigma$ Centrality

Formalization of the single-block symmetry criterion and regular-polygon centrality argument in
Section 1.6 (`\label{eq:symmetric-block-force-equivariance}`, lines 786--836) of
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

1. **Orthogonal force equivariance and general single-block symmetry criterion**
   (`SymmetryCriterion`: `homogeneousAccel_perm_equivariant`,
   `homogeneousAccel_eq_map_of_apply_eq`,
   `exists_homogeneousAccel_eq_smul_of_transitive_stabilizer_span`,
   `isHomogeneousCentralConfig_of_transitive_stabilizer_span`,
   `isHomogeneousCentralConfig_const_mass`, `isHomogeneousCentralConfig_smul`): any orthogonal
   symmetry $g \in O(V)$ permuting a weighted configuration $(m, q)$ satisfies
   $F_j^{(\sigma)}(q) = g F_i^{(\sigma)}(q)$ whenever $g q_i = q_j$. If $G \subset O(V)$ preserves
   $(m, q)$, acts transitively on the vertices, and the stabilizer $G_{q_{i_0}}$ fixes only the
   radial line $\mathbb{R} q_{i_0}$, then $F_i^{(\sigma)}(q) = \lambda q_i$ with a single scalar
   $\lambda$ for every exponent $\sigma \in \mathbb{R}$; centering at $c(m, q) = 0$ yields a
   central configuration for every $\sigma \in \mathbb{R}$, preserved under equal-mass and radial
   rescaling.
2. **Regular polygons for every exponent $\sigma \in \mathbb{R}$** (`RegularPolygons`:
   `isHomogeneousCentralConfig_regularPolygon_unit`, `isHomogeneousCentralConfig_regularPolygon`):
   every regular $n$-gon ($n \ge 2$) with equal masses $\mu$ and radius $R > 0$ is a homogeneous
   central configuration for **all** $\sigma \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2610_04136.homogeneousAccel_perm_equivariant`,
  `Papers.arxiv_2610_04136.homogeneousAccel_eq_map_of_apply_eq`.
* `Papers.arxiv_2610_04136.exists_homogeneousAccel_eq_smul_of_transitive_stabilizer_span`,
  `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_of_transitive_stabilizer_span`,
  `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_const_mass`,
  `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_smul`.
* `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_regularPolygon_unit`,
  `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_regularPolygon`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:symmetric-block-force-equivariance}` and Section 1.6 (lines 786--836).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, arXiv:2610.04136v1 (2026).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset Set
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics
open scoped RealInnerProductSpace

/-! ### 1. Orthogonal force equivariance and general single-block symmetry theorem -/

section SymmetryCriterion

private theorem homogeneousAccel_smul_linearIsometry' {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ρ : ℝ} (hρ : 0 < ρ) (R : V ≃ₗᵢ[ℝ] V) (σ : ℝ) (m : Fin N → ℝ)
    (q : Fin N → V) (i : Fin N) :
    homogeneousAccel σ m (fun j ↦ ρ • R (q j)) i =
      (ρ ^ (σ - 1)) • R (homogeneousAccel σ m q i) := by
  simp only [homogeneousAccel_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : q j = q i
  · simp [hji]
  · have hsub : q j - q i ≠ 0 := sub_ne_zero.mpr hji
    have hnorm : 0 < ‖q j - q i‖ := norm_pos_iff.mpr hsub
    have hdiff : ρ • R (q j) - ρ • R (q i) = ρ • R (q j - q i) := by
      rw [← smul_sub, ← map_sub]
    have hnorm_eq : ‖ρ • R (q j - q i)‖ = ρ * ‖q j - q i‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, R.norm_map]
    rw [hdiff, hnorm_eq, Real.mul_rpow hρ.le hnorm.le, map_smul, smul_smul, smul_smul]
    congr 1
    calc
      m j * (ρ ^ (σ - 2) * ‖q j - q i‖ ^ (σ - 2)) * ρ
        = (ρ ^ (σ - 2) * ρ ^ (1 : ℝ)) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            rw [Real.rpow_one]; ring
      _ = ρ ^ ((σ - 2) + 1) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            rw [← Real.rpow_add hρ]
      _ = ρ ^ (σ - 1) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            ring_nf

/-- Orthogonal force equivariance: if a linear
isometry $g \in O(V)$ permutes a weighted configuration $(m, q)$ via $\tau \in S_N$ with
$m \circ \tau = m$ and $g(q_k) = q_{\tau(k)}$, then
$F_{\tau(i)}^{(\sigma)}(q) = g(F_i^{(\sigma)}(q))$ for every $\sigma \in \mathbb{R}$. -/
theorem homogeneousAccel_perm_equivariant {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (g : V ≃ₗᵢ[ℝ] V)
    (τ : Equiv.Perm (Fin N)) (hm : ∀ k, m (τ k) = m k) (hq : ∀ k, g (q k) = q (τ k))
    (i : Fin N) :
    homogeneousAccel σ m q (τ i) = g (homogeneousAccel σ m q i) := by
  have hhom := homogeneousAccel_smul_linearIsometry' (one_pos) g σ m q i
  rw [Real.one_rpow, one_smul] at hhom
  simp only [one_smul, hq] at hhom
  rw [← hhom, homogeneousAccel_apply, homogeneousAccel_apply]
  refine (Finset.sum_equiv τ (fun j ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp [Finset.mem_erase, τ.injective.ne_iff]
  · rw [hm j]

/-- Vertex-indexed orthogonal force equivariance: for a collision-free configuration $q$, if
$g \in O(V)$ preserves $(m, q)$ and $g(q_i) = q_j$, then
$F_j^{(\sigma)}(q) = g(F_i^{(\sigma)}(q))$. -/
theorem homogeneousAccel_eq_map_of_apply_eq {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} (hcol : IsCollisionFree q)
    {g : V ≃ₗᵢ[ℝ] V}
    (hpres : ∃ τ : Equiv.Perm (Fin N), (∀ k, m (τ k) = m k) ∧ ∀ k, g (q k) = q (τ k))
    {i j : Fin N} (hij : g (q i) = q j) :
    homogeneousAccel σ m q j = g (homogeneousAccel σ m q i) := by
  obtain ⟨τ, hm, hq⟩ := hpres
  have hτi : τ i = j := by
    by_contra hne
    exact hcol.ne hne ((hq i).symm.trans hij)
  rw [← hτi]
  exact homogeneousAccel_perm_equivariant σ m q g τ hm hq i

/-- **All-$\sigma$ symmetry eigenvalue theorem**: if a collision-free weighted configuration
$(m, q)$ admits a vertex-transitive symmetry set $G \subset O(V)$ preserving $(m, q)$ whose
stabilizer at a base vertex $q_{i_0}$ fixes only the line $\mathbb{R} q_{i_0}$, then for every
$\sigma \in \mathbb{R}$ there is a common radial scalar $\lambda \in \mathbb{R}$ with
$F_i^{(\sigma)}(q) = \lambda q_i$ for all $i$. -/
theorem exists_homogeneousAccel_eq_smul_of_transitive_stabilizer_span {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Fin N → ℝ} {q : Fin N → V}
    (hcol : IsCollisionFree q)
    (G : Set (V ≃ₗᵢ[ℝ] V))
    (hpres : ∀ g ∈ G, ∃ τ : Equiv.Perm (Fin N), (∀ k, m (τ k) = m k) ∧ ∀ k, g (q k) = q (τ k))
    (htrans : ∀ i j : Fin N, ∃ g ∈ G, g (q i) = q j)
    (i₀ : Fin N)
    (hstab : ∀ v : V, (∀ g ∈ G, g (q i₀) = q i₀ → g v = v) → v ∈ ℝ ∙ q i₀)
    (σ : ℝ) :
    ∃ lam : ℝ, ∀ i : Fin N, homogeneousAccel σ m q i = lam • q i := by
  have hfix : ∀ g ∈ G,
      g (q i₀) = q i₀ → g (homogeneousAccel σ m q i₀) = homogeneousAccel σ m q i₀ :=
    fun g hgG hg₀ ↦ (homogeneousAccel_eq_map_of_apply_eq hcol (hpres g hgG) hg₀).symm
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hstab (homogeneousAccel σ m q i₀) hfix)
  refine ⟨lam, fun j ↦ ?_⟩
  obtain ⟨g, hgG, hgj⟩ := htrans i₀ j
  rw [homogeneousAccel_eq_map_of_apply_eq hcol (hpres g hgG) hgj, ← hlam, map_smul, hgj]

/-- **All-$\sigma$ central configuration criterion**: under the hypotheses of
`exists_homogeneousAccel_eq_smul_of_transitive_stabilizer_span`, if additionally $c(m, q) = 0$,
then $(m, q)$ is a homogeneous central configuration for **every** $\sigma \in \mathbb{R}$. -/
theorem isHomogeneousCentralConfig_of_transitive_stabilizer_span {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Fin N → ℝ} {q : Fin N → V}
    (hcol : IsCollisionFree q) (hbar : barycenter m q = 0)
    (G : Set (V ≃ₗᵢ[ℝ] V))
    (hpres : ∀ g ∈ G, ∃ τ : Equiv.Perm (Fin N), (∀ k, m (τ k) = m k) ∧ ∀ k, g (q k) = q (τ k))
    (htrans : ∀ i j : Fin N, ∃ g ∈ G, g (q i) = q j)
    (i₀ : Fin N)
    (hstab : ∀ v : V, (∀ g ∈ G, g (q i₀) = q i₀ → g v = v) → v ∈ ℝ ∙ q i₀)
    (σ : ℝ) :
    IsHomogeneousCentralConfig σ m q := by
  obtain ⟨lam, hlam⟩ :=
    exists_homogeneousAccel_eq_smul_of_transitive_stabilizer_span hcol G hpres htrans i₀ hstab σ
  rw [isHomogeneousCentralConfig_iff]
  refine ⟨lam, isHomogeneousCentralConfigWith_iff.mpr ⟨hcol, fun i ↦ ?_⟩⟩
  rw [hbar, sub_zero]
  exact hlam i

/-- Scaling a unit-mass central configuration to any common vertex mass $\mu \in \mathbb{R}$
preserves `IsHomogeneousCentralConfig`. -/
theorem isHomogeneousCentralConfig_const_mass {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : ℝ} {q : Fin N → V} (μ : ℝ)
    (hq : IsHomogeneousCentralConfig σ (fun _ : Fin N ↦ (1 : ℝ)) q) :
    IsHomogeneousCentralConfig σ (fun _ : Fin N ↦ μ) q := by
  rw [isHomogeneousCentralConfig_iff] at hq ⊢
  rcases hq with ⟨lam, hq⟩
  rw [isHomogeneousCentralConfigWith_iff] at hq
  rcases hq with ⟨hcol, haccel⟩
  by_cases hμ : μ = 0
  · subst hμ
    refine ⟨0, isHomogeneousCentralConfigWith_iff.mpr ⟨hcol, fun i ↦ ?_⟩⟩
    simp [homogeneousAccel_apply]
  · refine ⟨μ * lam, isHomogeneousCentralConfigWith_iff.mpr ⟨hcol, fun i ↦ ?_⟩⟩
    have hmass : (fun _ : Fin N ↦ μ) = μ • (fun _ : Fin N ↦ (1 : ℝ)) := by ext; simp
    have hbar : barycenter (fun _ : Fin N ↦ μ) q = barycenter (fun _ : Fin N ↦ (1 : ℝ)) q := by
      rw [hmass]
      exact barycenter_smul_mass hμ _ q
    have hF :
        homogeneousAccel σ (fun _ : Fin N ↦ μ) q i =
          μ • homogeneousAccel σ (fun _ : Fin N ↦ (1 : ℝ)) q i := by
      simp only [homogeneousAccel_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, one_mul]
    rw [hF, haccel i, hbar, smul_smul]

/-- Scaling any homogeneous central configuration radially by $R > 0$ preserves
`IsHomogeneousCentralConfig`. -/
theorem isHomogeneousCentralConfig_smul {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    {R : ℝ} (hR : 0 < R) (hq : IsHomogeneousCentralConfig σ m q) :
    IsHomogeneousCentralConfig σ m (fun i ↦ R • q i) := by
  rw [isHomogeneousCentralConfig_iff] at hq ⊢
  rcases hq with ⟨lam, hq⟩
  rw [isHomogeneousCentralConfigWith_iff] at hq
  rcases hq with ⟨hcol, haccel⟩
  have hcol' : IsCollisionFree (fun i ↦ R • q i) := by
    rw [isCollisionFree_iff]
    intro i j hij heq
    exact hcol.ne hij (smul_right_injective V hR.ne' heq)
  refine ⟨R ^ (σ - 2) * lam, isHomogeneousCentralConfigWith_iff.mpr ⟨hcol', fun i ↦ ?_⟩⟩
  have hhom := homogeneousAccel_smul_linearIsometry' hR
    (LinearIsometryEquiv.refl ℝ V) σ m q i
  change homogeneousAccel σ m (fun j ↦ R • q j) i =
    (R ^ (σ - 1)) • homogeneousAccel σ m q i at hhom
  have hbar : barycenter m (fun i ↦ R • q i) = R • barycenter m q := barycenter_smul m R q
  have hpow : R ^ (σ - 1) = R ^ (σ - 2) * R := by
    conv_lhs => rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add hR, Real.rpow_one]
  rw [hhom, haccel i, hbar, ← smul_sub, smul_smul, smul_smul, hpow, mul_assoc, mul_comm R lam,
    ← mul_assoc]

private def vertexSymmSubgroup {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : Fin N → V) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {g | ∃ τ : Equiv.Perm (Fin N), ∀ k, g (q k) = q (τ k)}
  one_mem' := ⟨Equiv.refl (Fin N), fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
    exact ⟨τ₂.trans τ₁, fun k ↦ by
      change g₁ (g₂ (q k)) = q (τ₁ (τ₂ k))
      rw [h₂ k, h₁ (τ₂ k)]⟩
  inv_mem' := by
    rintro g ⟨τ, h⟩
    refine ⟨τ.symm, fun k ↦ g.injective ?_⟩
    change g (g.symm (q k)) = g (q (τ.symm k))
    rw [g.apply_symm_apply, h (τ.symm k), τ.apply_symm_apply]

private lemma isHomogeneousCentralConfig_unit_of_orbit_stabilizer {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Fin N → V}
    (hcol : IsCollisionFree q) (hbar : barycenter (fun _ : Fin N ↦ (1 : ℝ)) q = 0)
    (i₀ : Fin N) (horbit : ∀ j : Fin N, ∃ g ∈ vertexSymmSubgroup q, g (q i₀) = q j)
    (hstab : ∀ v : V, (∀ g ∈ vertexSymmSubgroup q, g (q i₀) = q i₀ → g v = v) → v ∈ ℝ ∙ q i₀)
    (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin N ↦ (1 : ℝ)) q := by
  let G := vertexSymmSubgroup q
  have hpres : ∀ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)),
      ∃ τ : Equiv.Perm (Fin N), (∀ k : Fin N, (1 : ℝ) = (1 : ℝ)) ∧ ∀ k, g (q k) = q (τ k) :=
    fun _ ⟨τ, hτ⟩ ↦ ⟨τ, fun _ ↦ rfl, hτ⟩
  have htrans : ∀ i j : Fin N, ∃ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)), g (q i) = q j := by
    intro i j
    obtain ⟨gᵢ, hgᵢ, hqi⟩ := horbit i
    obtain ⟨gⱼ, hgⱼ, hqj⟩ := horbit j
    refine ⟨gⱼ * gᵢ⁻¹, G.mul_mem hgⱼ (G.inv_mem hgᵢ), ?_⟩
    change gⱼ (gᵢ.symm (q i)) = q j
    rw [← hqi, gᵢ.symm_apply_apply, hqj]
  exact isHomogeneousCentralConfig_of_transitive_stabilizer_span hcol hbar (G : Set (V ≃ₗᵢ[ℝ] V))
    hpres htrans i₀ hstab σ

end SymmetryCriterion

/-! ### 2. Regular polygons for every homogeneous exponent $\sigma \in \mathbb{R}$ -/

section RegularPolygons

private lemma regularPolygon_mul_regularPolygon {n : ℕ} [NeZero n] (i k : Fin n) :
    regularPolygon n i * regularPolygon n k = regularPolygon n (i + k) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hdiv : i.val + k.val = n * ((i.val + k.val) / n) + (i + k).val := by
    rw [Fin.val_add, Nat.div_add_mod]
  have hdivR : (i.val : ℝ) + (k.val : ℝ) =
      (n : ℝ) * (((i.val + k.val) / n : ℕ) : ℝ) + ((i + k).val : ℝ) := by
    exact_mod_cast hdiv
  have hexp_eq :
      2 * (Real.pi : ℂ) * (i : ℝ) / (n : ℝ) * Complex.I +
          2 * (Real.pi : ℂ) * (k : ℝ) / (n : ℝ) * Complex.I =
        2 * (Real.pi : ℂ) * ((i + k : Fin n) : ℝ) / (n : ℝ) * Complex.I +
          (((i.val + k.val) / n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc
      2 * (Real.pi : ℂ) * (i : ℝ) / (n : ℝ) * Complex.I +
          2 * (Real.pi : ℂ) * (k : ℝ) / (n : ℝ) * Complex.I
        = 2 * (Real.pi : ℂ) * (((i.val : ℝ) + (k.val : ℝ) : ℝ) : ℂ) / (n : ℝ) * Complex.I := by
            push_cast; ring
      _ = 2 * (Real.pi : ℂ) *
            (((n : ℝ) * (((i.val + k.val) / n : ℕ) : ℝ) + ((i + k).val : ℝ) : ℝ) : ℂ) /
            (n : ℝ) * Complex.I := by
            rw [hdivR]
      _ = 2 * (Real.pi : ℂ) * ((i + k : Fin n) : ℝ) / (n : ℝ) * Complex.I +
            (((i.val + k.val) / n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; field_simp [hnC]; ring
  rw [regularPolygon_def, regularPolygon_def, regularPolygon_def, ← Complex.exp_add, hexp_eq,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma conj_regularPolygon {n : ℕ} [NeZero n] (j : Fin n) :
    Complex.conjLIE (regularPolygon n j) = regularPolygon n (-j) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have harg : (2 : ℂ) * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I =
      ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.conjLIE_apply, regularPolygon_def, harg, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]
  by_cases hj : j = 0
  · subst hj; simp [regularPolygon_apply]
  · have hval : (-j).val = n - j.val := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    have hvalR : ((-j : Fin n).val : ℝ) = (n : ℝ) - (j.val : ℝ) := by
      rw [hval, Nat.cast_sub j.isLt.le]
    have hexp_eq :
        2 * (Real.pi : ℂ) * ((-j : Fin n) : ℝ) / (n : ℝ) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I +
            -(((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hvalR]; push_cast; field_simp [hnC]; ring
    rw [regularPolygon_def, hexp_eq, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- A unit regular $n$-gon ($n \ge 2$) with unit masses is a homogeneous central configuration
for **every** $\sigma \in \mathbb{R}$. -/
theorem isHomogeneousCentralConfig_regularPolygon_unit (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin n ↦ (1 : ℝ)) (regularPolygon n) := by
  have : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  have hi₀ : regularPolygon n i₀ = 1 := regularPolygon_zero (by omega)
  let rot : Fin n → (ℂ ≃ₗᵢ[ℝ] ℂ) := fun k ↦
    rotation (Circle.exp (2 * Real.pi * (k : ℝ) / (n : ℝ)))
  have hexp_rot (x : Fin n) :
      ((2 * Real.pi * (x : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * (x : ℝ) / (n : ℝ) * Complex.I := by
    push_cast; ring
  have hrot_mem (k : Fin n) : rot k ∈ vertexSymmSubgroup (regularPolygon n) := by
    let τk : Equiv.Perm (Fin n) :=
      { toFun := (· + k)
        invFun := (· - k)
        left_inv := fun j ↦ add_sub_cancel_right j k
        right_inv := fun j ↦ sub_add_cancel j k }
    refine ⟨τk, fun j ↦ ?_⟩
    dsimp only [rot, τk]
    rw [rotation_apply, Circle.coe_exp, hexp_rot k, ← regularPolygon_def n k, mul_comm]
    exact regularPolygon_mul_regularPolygon j k
  have hconj_mem : Complex.conjLIE ∈ vertexSymmSubgroup (regularPolygon n) :=
    ⟨Equiv.neg (Fin n), fun j ↦ conj_regularPolygon j⟩
  refine isHomogeneousCentralConfig_unit_of_orbit_stabilizer (isCollisionFree_regularPolygon n)
    (barycenter_regularPolygon hn) i₀ (fun j ↦ ⟨rot j, hrot_mem j, ?_⟩) (fun v hv ↦ ?_) σ
  · dsimp only [rot]
    rw [rotation_apply, Circle.coe_exp, hi₀, mul_one, hexp_rot j]
    exact (regularPolygon_def n j).symm
  · have hfix_conj : Complex.conjLIE v = v :=
      hv Complex.conjLIE hconj_mem (by rw [hi₀, Complex.conjLIE_apply, map_one])
    have him : v.im = 0 := by
      have h1 := congrArg Complex.im hfix_conj
      rw [Complex.conjLIE_apply, starRingEnd_apply, Complex.star_def, Complex.conj_im] at h1
      linarith
    refine Submodule.mem_span_singleton.mpr ⟨v.re, ?_⟩
    rw [hi₀, Complex.real_smul, mul_one]
    exact Complex.ext rfl him.symm

/-- Every regular $n$-gon ($n \ge 2$) of radius $R > 0$ with equal vertex masses
$\mu \in \mathbb{R}$ is a homogeneous central configuration for **every** $\sigma \in \mathbb{R}$.
-/
theorem isHomogeneousCentralConfig_regularPolygon (n : ℕ) (hn : 2 ≤ n) (σ : ℝ)
    {μ R : ℝ} (hR : 0 < R) :
    IsHomogeneousCentralConfig σ (fun _ : Fin n ↦ μ) (fun j ↦ R • regularPolygon n j) :=
  isHomogeneousCentralConfig_const_mass μ
    (isHomogeneousCentralConfig_smul hR (isHomogeneousCentralConfig_regularPolygon_unit n hn σ))

end RegularPolygons

end Papers.arxiv_2610_04136
