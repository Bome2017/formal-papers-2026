module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09671.BasisOrdering

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial Space `V` and Its Three-Block Homogeneous Basis

Constructs the polynomial space `V = ∑_{k=0}^n \Hk^k_{\R^d} + ∑_{l=0}^{n-1} ‖x‖^{2(n-l)} \Hk^l`
and proves linear independence, spanning, basis construction, and the dimension identity
`dim V = R_d^n` for the three-block homogeneous family `basisFun d n`.

## Main declarations

* **Norm-squared polynomial and basis elements**:
  `Papers.«arxiv-2607.09671».normSqPoly`, `Papers.«arxiv-2607.09671».basisPoly`,
  `Papers.«arxiv-2607.09671».basisFun`,
  `Papers.«arxiv-2607.09671».isHomogeneous_basisFun`.
* **Polynomial space `V` and its basis**:
  `Papers.«arxiv-2607.09671».kelvinSubspace`, `Papers.«arxiv-2607.09671».spaceV`,
  `Papers.«arxiv-2607.09671».spaceV_eq_restrictTotalDegree_sup`,
  `Papers.«arxiv-2607.09671».linearIndependent_basisFun`,
  `Papers.«arxiv-2607.09671».span_basisFun`,
  `Papers.«arxiv-2607.09671».basisSpaceV`,
  `Papers.«arxiv-2607.09671».finrank_spaceV`.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\label{eq:V}`): `Papers.«arxiv-2607.09671».kelvinSubspace`,
    `Papers.«arxiv-2607.09671».spaceV`.
  - Section 3.1 (`\label{sec:basis}`, `\label{def:blocks}`):
    `Papers.«arxiv-2607.09671».normSqPoly`, `Papers.«arxiv-2607.09671».basisPoly`,
    `Papers.«arxiv-2607.09671».basisFun`, `Papers.«arxiv-2607.09671».linearIndependent_basisFun`,
    `Papers.«arxiv-2607.09671».span_basisFun`, `Papers.«arxiv-2607.09671».basisSpaceV`,
    `Papers.«arxiv-2607.09671».finrank_spaceV`.
-/

public section

namespace Papers.arxiv_2607_09671

section PolynomialBasis

/-- The Euclidean norm-squared polynomial `∑ i, X i ^ 2` in `d` variables. -/
noncomputable def normSqPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.X i ^ 2

theorem normSqPoly_def (d : ℕ) :
    normSqPoly d = ∑ i : Fin d, MvPolynomial.X i ^ 2 :=
  (rfl)

/-- `normSqPoly d` is homogeneous of degree `2`. -/
theorem isHomogeneous_normSqPoly (d : ℕ) : (normSqPoly d).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i 2

/-- For `d > 0`, `normSqPoly d` is nonzero. -/
theorem normSqPoly_ne_zero (d : ℕ) (hd : 0 < d) : normSqPoly d ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ))) h
  simp only [normSqPoly, map_sum, map_pow, MvPolynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, map_zero] at hev
  exact (Nat.cast_ne_zero.mpr hd.ne') hev

@[simp]
theorem eval_normSqPoly {d : ℕ} (x : Fin d → ℝ) :
    MvPolynomial.eval x (normSqPoly d) = ∑ i : Fin d, x i ^ 2 := by
  rw [normSqPoly_def, map_sum]
  simp

theorem eval_normSqPoly_coe {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (WithLp.ofLp x) (normSqPoly d) = ‖x‖ ^ 2 := by
  rw [normSqPoly_def, map_sum, euclidean_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Basis polynomial `φ_{r, α}(x) = (normSqPoly d) ^ r * x ^ α`. -/
noncomputable def basisPoly (d r : ℕ) (α : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℝ :=
  normSqPoly d ^ r * MvPolynomial.monomial α 1

theorem basisPoly_def (d r : ℕ) (α : Fin d →₀ ℕ) :
    basisPoly d r α = normSqPoly d ^ r * MvPolynomial.monomial α 1 :=
  (rfl)

/-- `basisPoly d r α` is homogeneous of degree `2 * r + α.degree`. -/
theorem isHomogeneous_basisPoly (d r : ℕ) (α : Fin d →₀ ℕ) :
    (basisPoly d r α).IsHomogeneous (2 * r + α.degree) :=
  ((isHomogeneous_normSqPoly d).pow r).mul (MvPolynomial.isHomogeneous_monomial 1 rfl)

@[simp]
theorem eval_basisPoly {d r : ℕ} (α : Fin d →₀ ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (WithLp.ofLp x) (basisPoly d r α) =
      ‖x‖ ^ (2 * r) * ∏ i : Fin d, x i ^ α i := by
  rw [basisPoly_def, map_mul, map_pow, eval_normSqPoly_coe, ← pow_mul,
    MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

/-- Polynomial basis function indexed by the three-block index type `BasisIdx d n`. -/
noncomputable def basisFun (d n : ℕ) : BasisIdx d n → MvPolynomial (Fin d) ℝ
  | .blockA _ α => basisPoly d 0 α.1
  | .blockB α => basisPoly d 0 α.1
  | .blockC k α => basisPoly d (n - k.1) α.1

theorem basisFun_def (d n : ℕ) (i : BasisIdx d n) :
    basisFun d n i = match i with
      | .blockA _ α => basisPoly d 0 α.1
      | .blockB α => basisPoly d 0 α.1
      | .blockC k α => basisPoly d (n - k.1) α.1 :=
  (rfl)

@[simp]
theorem basisFun_blockA {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    basisFun d n (.blockA k α) = basisPoly d 0 α.1 :=
  (rfl)

@[simp]
theorem basisFun_blockB {d n : ℕ} (α : BlockBIdx d n) :
    basisFun d n (.blockB α) = basisPoly d 0 α.1 :=
  (rfl)

@[simp]
theorem basisFun_blockC {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    basisFun d n (.blockC k α) = basisPoly d (n - k.1) α.1 :=
  (rfl)

/-- Every basis function `basisFun d n i` is homogeneous of degree `basisDeg d n i`. -/
theorem isHomogeneous_basisFun (d n : ℕ) (i : BasisIdx d n) :
    (basisFun d n i).IsHomogeneous (basisDeg d n i) := by
  cases i with
  | blockA k α => simpa [α.2] using isHomogeneous_basisPoly d 0 α.1
  | blockB α => simpa [α.2] using isHomogeneous_basisPoly d 0 α.1
  | blockC k α =>
    have hdeg : 2 * (n - k.1) + α.1.degree = 2 * n - k.1 := by
      rw [α.2]
      have hk : k.1 < n := k.isLt
      omega
    simpa [hdeg] using isHomogeneous_basisPoly d (n - k.1) α.1

/-- The Kelvin subspace `∑_{l=0}^{n-1} ‖x‖^{2(n-l)} H^l`. -/
noncomputable def kelvinSubspace (d n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  ⨆ l : Fin n, (MvPolynomial.homogeneousSubmodule (Fin d) ℝ l.1).map
    (LinearMap.mul ℝ (MvPolynomial (Fin d) ℝ) (normSqPoly d ^ (n - l.1)))

theorem kelvinSubspace_def (d n : ℕ) :
    kelvinSubspace d n =
      ⨆ l : Fin n, (MvPolynomial.homogeneousSubmodule (Fin d) ℝ l.1).map
        (LinearMap.mul ℝ (MvPolynomial (Fin d) ℝ) (normSqPoly d ^ (n - l.1))) :=
  (rfl)

/-- The polynomial space `V = ∑_{k=0}^n H^k + ∑_{l=0}^{n-1} ‖x‖^{2(n-l)} H^l`. -/
noncomputable def spaceV (d n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  (⨆ k : Fin (n + 1), MvPolynomial.homogeneousSubmodule (Fin d) ℝ k.1) ⊔ kelvinSubspace d n

theorem spaceV_def (d n : ℕ) :
    spaceV d n =
      (⨆ k : Fin (n + 1), MvPolynomial.homogeneousSubmodule (Fin d) ℝ k.1) ⊔
        kelvinSubspace d n :=
  (rfl)

private theorem iSup_homogeneousSubmodule_eq_restrictTotalDegree (d n : ℕ) :
    (⨆ k : Fin (n + 1), MvPolynomial.homogeneousSubmodule (Fin d) ℝ k.1) =
      MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
  apply le_antisymm
  · refine iSup_le fun k ↦ MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin d) ℝ ?_
    exact Nat.lt_succ_iff.mp k.isLt
  · rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hdeg : α.degree < n + 1 := Nat.lt_succ_of_le hα
    exact Submodule.mem_iSup_of_mem ⟨α.degree, hdeg⟩
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_monomial 1 rfl))

/-- `spaceV d n` equals `P^n + kelvinSubspace d n`. -/
theorem spaceV_eq_restrictTotalDegree_sup (d n : ℕ) :
    spaceV d n = MvPolynomial.restrictTotalDegree (Fin d) ℝ n ⊔ kelvinSubspace d n := by
  rw [spaceV_def, iSup_homogeneousSubmodule_eq_restrictTotalDegree]

/-- For `d > 0`, the three-block basis family `basisFun d n` is linearly independent over `ℝ`. -/
theorem linearIndependent_basisFun (d n : ℕ) (hd : 0 < d) :
    LinearIndependent ℝ (basisFun d n) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  have hcomp := congrArg (MvPolynomial.homogeneousComponent (basisDeg d n i₀)) hc
  rw [map_sum, map_zero] at hcomp
  have hterm : ∀ i ∈ s, MvPolynomial.homogeneousComponent (basisDeg d n i₀)
      (c i • basisFun d n i) =
      if basisDeg d n i = basisDeg d n i₀ then c i • basisFun d n i else 0 := by
    intro i _
    rw [map_smul, MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (isHomogeneous_basisFun d n i))]
    by_cases h : basisDeg d n i = basisDeg d n i₀
    · simp only [h, ↓reduceIte]
    · have h' : basisDeg d n i₀ ≠ basisDeg d n i := Ne.symm h
      simp only [h, h', ↓reduceIte, smul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hcomp
  cases i₀ with
  | blockA k₀ α₀ =>
    have hsub : ∀ i ∈ s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockA k₀ α₀)),
        ∃ α : HomogIdx d k₀, i = .blockA k₀ α := by
      intro i hi
      rw [Finset.mem_filter] at hi
      cases i with
      | blockA k α =>
        have hk : k = k₀ := Fin.ext (by simpa using hi.2)
        subst hk
        exact ⟨α, rfl⟩
      | blockB α =>
        have hk := hi.2
        rw [basisDeg_blockB, basisDeg_blockA] at hk
        exact absurd hk k₀.isLt.ne'
      | blockC k α =>
        have hk := hi.2
        rw [basisDeg_blockC, basisDeg_blockA] at hk
        have : k₀.1 < n := k₀.isLt
        have : k.1 < n := k.isLt
        omega
    have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff α₀.1) hcomp
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hsum_eq : ∑ i ∈ s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockA k₀ α₀)),
        (c i • basisFun d n i).coeff α₀.1 = c (.blockA k₀ α₀) := by
      rw [Finset.sum_eq_single (.blockA k₀ α₀)]
      · simp [basisPoly_def]
      · intro i hi hne
        obtain ⟨α, rfl⟩ := hsub i hi
        have hne' : α.1 ≠ α₀.1 :=
          fun heq ↦ hne (congrArg (BasisIdx.blockA k₀) (Subtype.ext heq))
        simp [basisPoly_def, MvPolynomial.coeff_monomial, hne']
      · intro hmem
        exfalso
        apply hmem
        exact Finset.mem_filter.mpr ⟨hi₀, rfl⟩
    rw [hsum_eq] at hcoeff
    exact hcoeff
  | blockB α₀ =>
    have hsub : ∀ i ∈ s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockB α₀)),
        ∃ α : BlockBIdx d n, i = .blockB α := by
      intro i hi
      rw [Finset.mem_filter] at hi
      cases i with
      | blockA k α =>
        have hk := hi.2
        rw [basisDeg_blockA, basisDeg_blockB] at hk
        exact absurd hk k.isLt.ne
      | blockB α => exact ⟨α, rfl⟩
      | blockC k α =>
        have hk := hi.2
        rw [basisDeg_blockC, basisDeg_blockB] at hk
        have : k.1 < n := k.isLt
        omega
    have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff α₀.1) hcomp
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hsum_eq :
        ∑ i ∈ s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockB α₀)),
          (c i • basisFun d n i).coeff α₀.1 = c (.blockB α₀) := by
      rw [Finset.sum_eq_single (.blockB α₀)]
      · simp [basisPoly_def]
      · intro i hi hne
        obtain ⟨α, rfl⟩ := hsub i hi
        have hne' : α.1 ≠ α₀.1 :=
          fun heq ↦ hne (congrArg BasisIdx.blockB (Subtype.ext heq))
        simp [basisPoly_def, MvPolynomial.coeff_monomial, hne']
      · intro hmem
        exfalso
        apply hmem
        exact Finset.mem_filter.mpr ⟨hi₀, rfl⟩
    rw [hsum_eq] at hcoeff
    exact hcoeff
  | blockC k₀ α₀ =>
    have hsub : ∀ i ∈ s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockC k₀ α₀)),
        ∃ α : HomogIdx d k₀, i = .blockC k₀ α := by
      intro i hi
      rw [Finset.mem_filter] at hi
      cases i with
      | blockA k α =>
        have hk := hi.2
        rw [basisDeg_blockA, basisDeg_blockC] at hk
        have : k.1 < n := k.isLt
        have : k₀.1 < n := k₀.isLt
        omega
      | blockB α =>
        have hk := hi.2
        rw [basisDeg_blockB, basisDeg_blockC] at hk
        have : k₀.1 < n := k₀.isLt
        omega
      | blockC k α =>
        have hk := hi.2
        rw [basisDeg_blockC, basisDeg_blockC] at hk
        have hk1 : k.1 < n := k.isLt
        have hk2 : k₀.1 < n := k₀.isLt
        have hkeq : k = k₀ := Fin.ext (by omega)
        subst hkeq
        exact ⟨α, rfl⟩
    let t := s.filter (fun i ↦ basisDeg d n i = basisDeg d n (.blockC k₀ α₀))
    let monOf : BasisIdx d n → MvPolynomial (Fin d) ℝ
      | .blockC _ α => MvPolynomial.monomial α.1 1
      | _ => 0
    have hfact : ∑ i ∈ t, c i • basisFun d n i =
        normSqPoly d ^ (n - k₀.1) * ∑ i ∈ t, c i • monOf i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨α, rfl⟩ := hsub i hi
      simp only [basisFun_blockC, basisPoly_def, monOf, Algebra.smul_def,
        MvPolynomial.algebraMap_eq]
      ring
    rw [hfact] at hcomp
    have hpow_ne : normSqPoly d ^ (n - k₀.1) ≠ 0 := pow_ne_zero _ (normSqPoly_ne_zero d hd)
    have hinner := eq_zero_of_ne_zero_of_mul_left_eq_zero hpow_ne hcomp
    have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff α₀.1) hinner
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hsum_eq : ∑ i ∈ t, (c i • monOf i).coeff α₀.1 = c (.blockC k₀ α₀) := by
      rw [Finset.sum_eq_single (.blockC k₀ α₀)]
      · simp [monOf]
      · intro i hi hne
        obtain ⟨α, rfl⟩ := hsub i hi
        have hne' : α.1 ≠ α₀.1 :=
          fun heq ↦ hne (congrArg (BasisIdx.blockC k₀) (Subtype.ext heq))
        simp [monOf, MvPolynomial.coeff_monomial, hne']
      · intro hmem
        exfalso
        apply hmem
        exact Finset.mem_filter.mpr ⟨hi₀, rfl⟩
    rw [hsum_eq] at hcoeff
    exact hcoeff

/-- The three-block basis `basisFun d n` spans `spaceV d n`. -/
theorem span_basisFun (d n : ℕ) :
    Submodule.span ℝ (Set.range (basisFun d n)) = spaceV d n := by
  rw [spaceV_eq_restrictTotalDegree_sup]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | blockA k α =>
      refine Submodule.mem_sup_left ?_
      rw [basisFun_blockA, basisPoly_def, pow_zero, one_mul]
      exact MvPolynomial.monomial_mem_restrictTotalDegree (by rw [α.2]; exact k.isLt.le) 1
    | blockB α =>
      refine Submodule.mem_sup_left ?_
      rw [basisFun_blockB, basisPoly_def, pow_zero, one_mul]
      exact MvPolynomial.monomial_mem_restrictTotalDegree α.2.le 1
    | blockC k α =>
      refine Submodule.mem_sup_right ?_
      rw [kelvinSubspace_def]
      refine Submodule.mem_iSup_of_mem k ?_
      refine ⟨MvPolynomial.monomial α.1 1, ?_, rfl⟩
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_monomial 1 α.2)
  · refine sup_le ?_ ?_
    · rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]
      rintro _ ⟨α, hα, rfl⟩
      have hα' : α.degree ≤ n := hα
      rcases lt_or_eq_of_le hα' with hlt | heq
      · exact Submodule.subset_span ⟨.blockA ⟨α.degree, hlt⟩ ⟨α, rfl⟩, by
          simp [basisPoly_def]⟩
      · exact Submodule.subset_span ⟨.blockB ⟨α, heq⟩, by
          simp [basisPoly_def]⟩
    · rw [kelvinSubspace_def, iSup_le_iff]
      intro k
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule] at hp
      rw [LinearMap.mul_apply']
      nth_rw 1 [p.as_sum]
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hdeg : α.degree = k.1 := by
        have h1 := hp (MvPolynomial.mem_support_iff.mp hα)
        rwa [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      rw [← mul_one (p.coeff α), ← MvPolynomial.C_mul_monomial, mul_left_comm,
        ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨.blockC k ⟨α, hdeg⟩, by simp [basisPoly_def]⟩)

/-- The basis of `spaceV d n` indexed by `BasisIdx d n` for `d > 0`. -/
noncomputable def basisSpaceV (d n : ℕ) (hd : 0 < d) :
    Module.Basis (BasisIdx d n) ℝ (spaceV d n) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨basisFun d n i, (span_basisFun d n ▸ Submodule.subset_span ⟨i, rfl⟩)⟩)
    ((linearIndependent_basisFun d n hd).of_comp (spaceV d n).subtype)
    (by
      have hmap : Submodule.map (spaceV d n).subtype
          (Submodule.span ℝ (Set.range (fun i : BasisIdx d n ↦
            (⟨basisFun d n i, (span_basisFun d n ▸ Submodule.subset_span ⟨i, rfl⟩)⟩ :
              spaceV d n)))) =
          Submodule.map (spaceV d n).subtype ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp]
        simp only [Function.comp_def, Submodule.coe_subtype, Submodule.map_top,
          Submodule.range_subtype]
        exact span_basisFun d n
      exact (Submodule.map_injective_of_injective (spaceV d n).injective_subtype hmap).ge)

@[simp]
theorem coe_basisSpaceV_apply (d n : ℕ) (hd : 0 < d) (i : BasisIdx d n) :
    (basisSpaceV d n hd i : MvPolynomial (Fin d) ℝ) = basisFun d n i := by
  simp [basisSpaceV]

/-- For `d > 0`, `Module.finrank ℝ (spaceV d n) = rankBound d n`. -/
theorem finrank_spaceV (d n : ℕ) (hd : 0 < d) :
    Module.finrank ℝ (spaceV d n) = rankBound d n := by
  rw [Module.finrank_eq_card_basis (basisSpaceV d n hd), card_basisIdx d n hd]

end PolynomialBasis

end Papers.arxiv_2607_09671
