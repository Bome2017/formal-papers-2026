module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.SupportGeometry
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Max-Phase Kernel, Support Orthogonality Preservation, and Finite-Rank Recognition

This module formalizes the max-phase kernel `maxPhaseKernel`, surjective max-phase isometries
`IsMaxPhaseIsometry`, support-orthogonality complements `orthComplement`, norm and
support-orthogonality preservation, rank-one recognition, and finite-rank recognition and
invariance on Schatten $p$-quasi-classes ($0 < p < 1$) in Lean with standard axioms.

## Main declarations

- `maxPhaseKernel` and `maxPhaseKernel_rpow_eq_iff_supportOrthogonal`: the max-phase kernel
  $\mathfrak{M}_p(A, B) = \max\{\|A + B\|_p, \|A - B\|_p\}$ and its $p$-power equality
  characterization of two-sided support orthogonality $A \perp_s B$ for $0 < p < 1$.
- `IsMaxPhaseIsometry`, `orthComplement`, and `prop_norm_orth`: surjective max-phase isometries
  map $0$ to $0$, preserve the Schatten $p$-quasi-norm, preserve two-sided support orthogonality
  in both directions, and induce order isomorphisms on support-orthogonality complements.
- `rank_range_eq_one_iff_orthComplement_maximal` and `IsMaxPhaseIsometry.rank_range_eq_one_iff`:
  intrinsic recognition of rank-one operators via maximality of $A^\perp$ and preservation of
  rank-one operators (and rank-one partial isometries) under surjective max-phase isometries.
- `hasFiniteRange_iff_bddAbove_orthRankOneSystem`, `finrank_range_eq_iff_max_orthRankOneSystem`,
  `IsMaxPhaseIsometry.hasFiniteRange_iff`, `IsMaxPhaseIsometry.finrank_range_eq`,
  `IsMaxPhaseIsometry.finrank_leftSupport_eq`, and `IsMaxPhaseIsometry.finrank_rightSupport_eq`:
  recognition of finite rank via maximal systems of pairwise support-orthogonal rank-one partial
  isometries and preservation of finite rank and singular support dimensions.

## Source correspondence

- Definition 2.2 (`def:maxphase`): `IsMaxPhaseIsometry`.
- Equation (2.4) (`eq:orth-max-character`): `maxPhaseKernel_rpow_eq_iff_supportOrthogonal`.
- Proposition 2.3 (`prop:norm-orth`): `prop_norm_orth`, `IsMaxPhaseIsometry.map_zero`,
  `IsMaxPhaseIsometry.norm_map`, `IsMaxPhaseIsometry.supportOrthogonal_iff`, and
  `IsMaxPhaseIsometry.orthComplement_subset_iff`.
- Lemma 2.4 (`lem:rankone-recognition`): `rank_range_eq_one_iff_orthComplement_maximal` and
  `IsMaxPhaseIsometry.rank_range_eq_one_iff`.
- Lemma 2.5 (`lem:finite-rank-recognition`): `hasFiniteRange_iff_bddAbove_orthRankOneSystem`,
  `finrank_range_eq_iff_max_orthRankOneSystem`, `IsMaxPhaseIsometry.hasFiniteRange_iff`,
  `IsMaxPhaseIsometry.finrank_range_eq`, `IsMaxPhaseIsometry.finrank_leftSupport_eq`, and
  `IsMaxPhaseIsometry.finrank_rightSupport_eq`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### 1. Max-Phase Kernel and Two-Sided Support Orthogonality (Equation 2.4) -/

section MaxPhaseKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **max-phase kernel** $\mathfrak{M}_p(A, B) = \max\{\|A + B\|_p, \|A - B\|_p\}$ on
`SchattenClass p H`. -/
def maxPhaseKernel (p : ℝ) (A B : SchattenClass p H) : ℝ :=
  max (schattenQuasiNorm (A + B)) (schattenQuasiNorm (A - B))

/-- Definitional unfolding of `maxPhaseKernel`. -/
theorem maxPhaseKernel_def (p : ℝ) (A B : SchattenClass p H) :
    maxPhaseKernel p A B = max (schattenQuasiNorm (A + B)) (schattenQuasiNorm (A - B)) := by
  rw [maxPhaseKernel]

theorem maxPhaseKernel_nonneg (p : ℝ) (A B : SchattenClass p H) :
    0 ≤ maxPhaseKernel p A B :=
  le_max_of_le_left (schattenQuasiNorm_nonneg (A + B))

theorem maxPhaseKernel_symm (p : ℝ) (A B : SchattenClass p H) :
    maxPhaseKernel p A B = maxPhaseKernel p B A := by
  rw [maxPhaseKernel_def, maxPhaseKernel_def, add_comm, schattenQuasiNorm_sub_comm]

theorem maxPhaseKernel_self (p : ℝ) (A : SchattenClass p H) :
    maxPhaseKernel p A A = 2 * schattenQuasiNorm A := by
  have htwo : A + A = (2 : ℝ) • A := by rw [two_smul]
  rw [maxPhaseKernel_def, htwo, schattenQuasiNorm_real_smul, abs_of_pos two_pos,
    sub_self, schattenQuasiNorm_zero,
    max_eq_left (mul_nonneg two_pos.le (schattenQuasiNorm_nonneg A))]

theorem maxPhaseKernel_neg_right (p : ℝ) (A B : SchattenClass p H) :
    maxPhaseKernel p A (-B) = maxPhaseKernel p A B := by
  rw [maxPhaseKernel_def, maxPhaseKernel_def, ← sub_eq_add_neg, sub_neg_eq_add, max_comm]

theorem maxPhaseKernel_neg_left (p : ℝ) (A B : SchattenClass p H) :
    maxPhaseKernel p (-A) B = maxPhaseKernel p A B := by
  rw [maxPhaseKernel_symm, maxPhaseKernel_neg_right, maxPhaseKernel_symm]

@[simp]
theorem maxPhaseKernel_zero_left (p : ℝ) (B : SchattenClass p H) :
    maxPhaseKernel p 0 B = schattenQuasiNorm B := by
  rw [maxPhaseKernel_def, zero_add, zero_sub, schattenQuasiNorm_neg, max_self]

@[simp]
theorem maxPhaseKernel_zero_right (p : ℝ) (A : SchattenClass p H) :
    maxPhaseKernel p A 0 = schattenQuasiNorm A := by
  rw [maxPhaseKernel_symm, maxPhaseKernel_zero_left]

section CompleteKernel

variable [CompleteSpace H]

/-- For $0 < p \le 1$, $\mathfrak{M}_p(A, B)^p \le \|A\|_p^p + \|B\|_p^p$. -/
theorem maxPhaseKernel_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : SchattenClass p H) :
    maxPhaseKernel p A B ^ p ≤ schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p := by
  rw [maxPhaseKernel_def]
  rcases le_total (schattenQuasiNorm (A + B)) (schattenQuasiNorm (A - B)) with hle | hle
  · rw [max_eq_right hle]
    exact schattenQuasiNorm_sub_rpow_le hp0 hp1 A B
  · rw [max_eq_left hle]
    exact schattenQuasiNorm_add_rpow_le hp0 hp1 A B

/-- **Equation (2.4)** (`eq:orth-max-character`): for $0 < p < 1$,
$\mathfrak{M}_p(A, B)^p = \|A\|_p^p + \|B\|_p^p \iff A \perp_s B$. -/
theorem maxPhaseKernel_rpow_eq_iff_supportOrthogonal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (A B : SchattenClass p H) :
    maxPhaseKernel p A B ^ p = schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p ↔
      SupportOrthogonal A B := by
  constructor
  · intro heq
    rw [maxPhaseKernel_def] at heq
    rcases le_total (schattenQuasiNorm (A + B)) (schattenQuasiNorm (A - B)) with hle | hle
    · rw [max_eq_right hle] at heq
      exact (schattenQuasiNorm_sub_rpow_eq_iff_supportOrthogonal hp0 hp1 A B).mp heq
    · rw [max_eq_left hle] at heq
      exact (schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal hp0 hp1 A B).mp heq
  · intro horth
    have hadd := (schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal hp0 hp1 A B).mpr horth
    have hsub := (schattenQuasiNorm_sub_rpow_eq_iff_supportOrthogonal hp0 hp1 A B).mpr horth
    have heq_norm : schattenQuasiNorm (A + B) = schattenQuasiNorm (A - B) := by
      have hpow : schattenQuasiNorm (A + B) ^ p = schattenQuasiNorm (A - B) ^ p :=
        hadd.trans hsub.symm
      calc schattenQuasiNorm (A + B)
          = (schattenQuasiNorm (A + B) ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (schattenQuasiNorm_nonneg _), mul_one_div_cancel hp0.ne',
                Real.rpow_one]
        _ = (schattenQuasiNorm (A - B) ^ p) ^ (1 / p) := by rw [hpow]
        _ = schattenQuasiNorm (A - B) := by
              rw [← Real.rpow_mul (schattenQuasiNorm_nonneg _), mul_one_div_cancel hp0.ne',
                Real.rpow_one]
    rw [maxPhaseKernel_def, heq_norm, max_self, hsub]

end CompleteKernel

end MaxPhaseKernel

/-! ### 2. Max-Phase Isometries and Support-Orthogonality Complements (Def. 2.2 & Prop. 2.3) -/

section MaxPhaseIsometry

/-- **Definition 2.2** (`def:maxphase`): a map $f : \mathcal{S}_p(H_1) \to \mathcal{S}_p(H_2)$ is a
**max-phase isometry** if $\mathfrak{M}_p(f(A), f(B)) = \mathfrak{M}_p(A, B)$ for all
$A, B \in \mathcal{S}_p(H_1)$. -/
def IsMaxPhaseIsometry (p : ℝ) {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (f : SchattenClass p H₁ → SchattenClass p H₂) : Prop :=
  ∀ A B : SchattenClass p H₁, maxPhaseKernel p (f A) (f B) = maxPhaseKernel p A B

theorem isMaxPhaseIsometry_def {p : ℝ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (f : SchattenClass p H₁ → SchattenClass p H₂) :
    IsMaxPhaseIsometry p f ↔
      ∀ A B : SchattenClass p H₁, maxPhaseKernel p (f A) (f B) = maxPhaseKernel p A B := by
  rw [IsMaxPhaseIsometry]

@[simp]
theorem isMaxPhaseIsometry_iff {p : ℝ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {f : SchattenClass p H₁ → SchattenClass p H₂} :
    IsMaxPhaseIsometry p f ↔
      ∀ A B : SchattenClass p H₁, maxPhaseKernel p (f A) (f B) = maxPhaseKernel p A B :=
  isMaxPhaseIsometry_def f

/-- The **support-orthogonality complement**
$A^\perp := \{B \in \mathcal{S}_p(H) : A \perp_s B\}$. -/
def orthComplement {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) : Set (SchattenClass p H) :=
  {B | SupportOrthogonal A B}

theorem orthComplement_def {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    orthComplement A = {B | SupportOrthogonal A B} := by
  rw [orthComplement]

@[simp]
theorem mem_orthComplement_iff {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : SchattenClass p H} :
    B ∈ orthComplement A ↔ SupportOrthogonal A B := by
  rw [orthComplement_def, Set.mem_ofPred_eq]

theorem zero_mem_orthComplement {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    (0 : SchattenClass p H) ∈ orthComplement A :=
  supportOrthogonal_zero_right A

theorem self_mem_orthComplement_iff {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    A ∈ orthComplement A ↔ A = 0 := by
  rw [mem_orthComplement_iff, supportOrthogonal_self_iff]

@[simp]
theorem orthComplement_zero {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    orthComplement (0 : SchattenClass p H) = Set.univ := by
  ext B
  rw [mem_orthComplement_iff]
  simp

@[simp]
theorem orthComplement_eq_univ_iff {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    orthComplement A = Set.univ ↔ A = 0 := by
  refine ⟨fun h ↦ (self_mem_orthComplement_iff A).mp ?_, fun h ↦ h ▸ orthComplement_zero⟩
  rw [h]
  trivial

theorem orthComplement_ne_univ_iff {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    orthComplement A ≠ Set.univ ↔ A ≠ 0 :=
  (orthComplement_eq_univ_iff A).not

section PropNormOrth

variable {p : ℝ} {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {f : SchattenClass p H₁ → SchattenClass p H₂}

/-- **Proposition 2.3 (i)** (`prop:norm-orth`): any max-phase isometry preserves the Schatten
$p$-quasi-norm. -/
theorem IsMaxPhaseIsometry.norm_map (hf : IsMaxPhaseIsometry p f) (A : SchattenClass p H₁) :
    schattenQuasiNorm (f A) = schattenQuasiNorm A := by
  have h := hf A A
  rw [maxPhaseKernel_self, maxPhaseKernel_self] at h
  linarith

/-- **Proposition 2.3 (i)** (`prop:norm-orth`): any max-phase isometry maps $0$ to $0$. -/
theorem IsMaxPhaseIsometry.map_zero (hf : IsMaxPhaseIsometry p f) :
    f 0 = 0 := by
  rw [← schattenQuasiNorm_eq_zero_iff, hf.norm_map 0, schattenQuasiNorm_zero]

theorem IsMaxPhaseIsometry.map_eq_zero_iff (hf : IsMaxPhaseIsometry p f)
    (A : SchattenClass p H₁) :
    f A = 0 ↔ A = 0 := by
  rw [← schattenQuasiNorm_eq_zero_iff, ← schattenQuasiNorm_eq_zero_iff, hf.norm_map]

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- **Proposition 2.3 (ii)** (`prop:norm-orth`): for $0 < p < 1$, a max-phase isometry preserves
two-sided support orthogonality in both directions. -/
theorem IsMaxPhaseIsometry.supportOrthogonal_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (A B : SchattenClass p H₁) :
    SupportOrthogonal (f A) (f B) ↔ SupportOrthogonal A B := by
  rw [← maxPhaseKernel_rpow_eq_iff_supportOrthogonal hp0 hp1 (f A) (f B),
    ← maxPhaseKernel_rpow_eq_iff_supportOrthogonal hp0 hp1 A B,
    hf A B, hf.norm_map A, hf.norm_map B]

/-- For $0 < p < 1$, a surjective max-phase isometry carries $A^\perp$ onto $f(A)^\perp$. -/
theorem IsMaxPhaseIsometry.image_orthComplement (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (A : SchattenClass p H₁) :
    f '' orthComplement A = orthComplement (f A) := by
  ext W
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact mem_orthComplement_iff.mpr
      ((hf.supportOrthogonal_iff hp0 hp1 A C).mpr (mem_orthComplement_iff.mp hC))
  · intro hW
    obtain ⟨C, rfl⟩ := hsurj W
    exact ⟨C, mem_orthComplement_iff.mpr
      ((hf.supportOrthogonal_iff hp0 hp1 A C).mp (mem_orthComplement_iff.mp hW)), rfl⟩

/-- **Proposition 2.3 (iii)** (`prop:norm-orth`): for $0 < p < 1$ and surjective $f$,
$f(A)^\perp \subseteq f(B)^\perp \iff A^\perp \subseteq B^\perp$. -/
theorem IsMaxPhaseIsometry.orthComplement_subset_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (A B : SchattenClass p H₁) :
    orthComplement (f A) ⊆ orthComplement (f B) ↔ orthComplement A ⊆ orthComplement B := by
  constructor
  · intro hsub C hC
    have hfC : f C ∈ orthComplement (f B) :=
      hsub (mem_orthComplement_iff.mpr
        ((hf.supportOrthogonal_iff hp0 hp1 A C).mpr (mem_orthComplement_iff.mp hC)))
    exact mem_orthComplement_iff.mpr
      ((hf.supportOrthogonal_iff hp0 hp1 B C).mp (mem_orthComplement_iff.mp hfC))
  · intro hsub W hW
    obtain ⟨C, rfl⟩ := hsurj W
    have hC : C ∈ orthComplement B :=
      hsub (mem_orthComplement_iff.mpr
        ((hf.supportOrthogonal_iff hp0 hp1 A C).mp (mem_orthComplement_iff.mp hW)))
    exact mem_orthComplement_iff.mpr
      ((hf.supportOrthogonal_iff hp0 hp1 B C).mpr (mem_orthComplement_iff.mp hC))

/-- **Proposition 2.3** (`prop:norm-orth`): bundled preservation of zero, quasi-norm, support
orthogonality, and inclusion of support-orthogonality complements for a surjective max-phase
isometry ($0 < p < 1$). -/
theorem prop_norm_orth (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f) :
    (f 0 = 0 ∧ ∀ A : SchattenClass p H₁, schattenQuasiNorm (f A) = schattenQuasiNorm A) ∧
    (∀ A B : SchattenClass p H₁, SupportOrthogonal (f A) (f B) ↔ SupportOrthogonal A B) ∧
    (∀ A B : SchattenClass p H₁, A ≠ 0 →
      (orthComplement (f A) ⊆ orthComplement (f B) ↔ orthComplement A ⊆ orthComplement B)) :=
  ⟨⟨hf.map_zero, hf.norm_map⟩,
   hf.supportOrthogonal_iff hp0 hp1,
   fun A B _ ↦ hf.orthComplement_subset_iff hp0 hp1 hsurj A B⟩

end PropNormOrth

end MaxPhaseIsometry

/-! ### 3. Support-Complement Inclusion and Rank-One Recognition (Lemma 2.4) -/

section SupportHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A submodule and its orthogonal complement have trivial intersection. -/
private lemma disjoint_orthogonal_self (U : Submodule ℂ H) : Disjoint U Uᗮ := by
  rw [Submodule.disjoint_def]
  intro x hxU hxOrth
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal U x).mp hxOrth x hxU)

/-- A complex vector space is finite-dimensional if and only if its rank is $< \aleph_0$. -/
private lemma finiteDimensional_iff_rank_lt_aleph0 (V : Type*) [AddCommGroup V] [Module ℂ V] :
    FiniteDimensional ℂ V ↔ Module.rank ℂ V < Cardinal.aleph0 := by
  let b := Module.Basis.ofVectorSpace ℂ V
  rw [← b.mk_eq_rank'', Cardinal.lt_aleph0_iff_finite]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ Module.Finite.of_basis b⟩

/-- Build an orthonormal family of length $m$ inside a submodule $U \subseteq H$ whenever
$m \le \mathrm{rank}_{\mathbb{C}}(U)$. -/
private lemma exists_orthonormal_fin_of_le_rank [CompleteSpace H] (U : Submodule ℂ H) :
    ∀ m : ℕ, (m : Cardinal) ≤ Module.rank ℂ U →
      ∃ u : Fin m → H, Orthonormal ℂ u ∧ ∀ j : Fin m, u j ∈ U
  | 0, _ => ⟨Fin.elim0, ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩, fun j ↦ Fin.elim0 j⟩
  | m + 1, hm => by
      have hm' : (m : Cardinal) ≤ Module.rank ℂ U :=
        (Nat.cast_le.mpr (Nat.le_succ m)).trans hm
      obtain ⟨u, hu_orth, huU⟩ := exists_orthonormal_fin_of_le_rank U m hm'
      let S : Submodule ℂ U :=
        Submodule.span ℂ (Set.range fun j : Fin m ↦ (⟨u j, huU j⟩ : U))
      have hfinS : FiniteDimensional ℂ S :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      have hrankS : Module.rank ℂ S ≤ (m : Cardinal) := by
        let φ : (Fin m → ℂ) →ₗ[ℂ] U :=
          Fintype.linearCombination ℂ (fun j : Fin m ↦ (⟨u j, huU j⟩ : U))
        have hrange_φ : LinearMap.range φ = S :=
          Fintype.range_linearCombination ℂ (fun j : Fin m ↦ (⟨u j, huU j⟩ : U))
        rw [← hrange_φ, ← Module.finrank_eq_rank]
        have hle := LinearMap.finrank_range_le φ
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
        exact Nat.cast_le.mpr hle
      have hne_top : S ≠ ⊤ := by
        intro htop
        have hlt : Module.rank ℂ S < Module.rank ℂ U :=
          hrankS.trans_lt ((Nat.cast_lt.mpr (Nat.lt_succ_self m)).trans_le hm)
        rw [htop, rank_top] at hlt
        exact lt_irrefl _ hlt
      have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
      have horth_ne_bot : Sᗮ ≠ ⊥ := by
        intro hbot
        have htop : S = ⊤ := by
          rw [← S.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
        exact hne_top htop
      obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
      let z : U := (‖w‖⁻¹ : ℂ) • w
      have hz_norm : ‖(z : H)‖ = 1 := by
        change ‖z‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have hz_inner (j : Fin m) : ⟪u j, (z : H)⟫_ℂ = 0 := by
        have hmem : (⟨u j, huU j⟩ : U) ∈ S := Submodule.subset_span ⟨j, rfl⟩
        have hz_mem : z ∈ Sᗮ := Submodule.smul_mem _ _ hw_orth
        exact (Submodule.mem_orthogonal S z).mp hz_mem ⟨u j, huU j⟩ hmem
      refine ⟨Fin.snoc u (z : H), ?_, ?_⟩
      · rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [hz_norm]
        · simp [inner_eq_zero_symm.mpr (hz_inner j'), (Fin.castSucc_ne_last j').symm]
        · simp [hz_inner i', Fin.castSucc_ne_last i']
        · simp [(orthonormal_iff_ite.mp hu_orth) i' j']
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp
        · simp [huU j']

/-- For unit vectors $\xi, \eta \in H$, `mkRankOne hp0 ξ η` is a rank-one partial isometry. -/
private lemma isPartialIsometry_and_rank_one_mkRankOne {p : ℝ} (hp0 : 0 < p) [CompleteSpace H]
    {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    (mkRankOne hp0 ξ η).op.IsPartialIsometry ∧
      Module.rank ℂ (LinearMap.range ((mkRankOne hp0 ξ η).op : H →ₗ[ℂ] H)) = 1 := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isPartialIsometry_iff]
    ext x
    simp only [op_mkRankOne, ContinuousLinearMap.comp_apply, rankOne_apply]
    have hadj : ((rankOne ℂ ξ η)†) (⟪η, x⟫_ℂ • ξ) = ⟪η, x⟫_ℂ • η := by
      apply ext_inner_left ℂ fun z ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, inner_smul_left,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
      norm_num
      rw [inner_smul_right, mul_comm]
    rw [hadj, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]
    norm_num
  · have hrange : LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        Submodule.span ℂ {ξ} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ ⟪η, x⟫_ℂ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨η, ?_⟩
        change rankOne ℂ ξ η η = ξ
        rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hη]
        norm_num
    rw [op_mkRankOne, hrange, ← Module.finrank_eq_rank, finrank_span_singleton hξ_ne, Nat.cast_one]

/-- Left and right supports of `mkRankOne hp0 ξ η` lie inside the spans of $\xi$ and $\eta$. -/
private lemma supports_mkRankOne_le {p : ℝ} (hp0 : 0 < p) (ξ η : H) [CompleteSpace H] :
    leftSupport (mkRankOne hp0 ξ η) ≤ Submodule.span ℂ {ξ} ∧
      rightSupport (mkRankOne hp0 ξ η) ≤ Submodule.span ℂ {η} := by
  constructor
  · rw [leftSupport_def]
    refine (Submodule.isClosed_of_finiteDimensional
      (Submodule.span ℂ {ξ})).submodule_topologicalClosure_eq ▸
      Submodule.topologicalClosure_mono ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ ⟪η, x⟫_ℂ (Submodule.subset_span rfl)
  · rw [rightSupport_def]
    refine (Submodule.isClosed_of_finiteDimensional
      (Submodule.span ℂ {η})).submodule_topologicalClosure_eq ▸
      Submodule.topologicalClosure_mono ?_
    rintro _ ⟨x, rfl⟩
    have hadj : ((mkRankOne hp0 ξ η).op†) x = ⟪ξ, x⟫_ℂ • η := by
      apply ext_inner_left ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, op_mkRankOne, rankOne_apply,
        inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    exact hadj ▸ Submodule.smul_mem _ ⟪ξ, x⟫_ℂ (Submodule.subset_span rfl)

/-- If $\xi \in U^\perp$ and $\eta \in V^\perp$, then `mkRankOne hp0 ξ η` has left support
in $U^\perp$ and right support in $V^\perp$. -/
private lemma supportOrthogonal_mkRankOne_of_mem_orthogonal {p : ℝ} (hp0 : 0 < p)
    [CompleteSpace H] (A : SchattenClass p H)
    {ξ η : H} (hξ : ξ ∈ (leftSupport A)ᗮ) (hη : η ∈ (rightSupport A)ᗮ) :
    SupportOrthogonal A (mkRankOne hp0 ξ η) := by
  rw [supportOrthogonal_iff_support_le_orthogonal]
  obtain ⟨hl, hr⟩ := supports_mkRankOne_le hp0 ξ η
  exact ⟨hl.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hξ),
    hr.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hη)⟩

/-- Exact characterization of $A^\perp \subseteq B^\perp$ for $p > 0$: either $\ell(A) = H$ or
$r(A) = H$ (in which case $A^\perp = \{0\}$), or $\ell(B) \le \ell(A)$ and $r(B) \le r(A)$. -/
private lemma orthComplement_subset_iff {p : ℝ} (hp0 : 0 < p) [CompleteSpace H]
    (A B : SchattenClass p H) :
    orthComplement A ⊆ orthComplement B ↔
      (leftSupport A = ⊤ ∨ rightSupport A = ⊤) ∨
        (leftSupport B ≤ leftSupport A ∧ rightSupport B ≤ rightSupport A) := by
  constructor
  · intro hsub
    by_cases htop : leftSupport A = ⊤ ∨ rightSupport A = ⊤
    · exact Or.inl htop
    · push Not at htop
      refine Or.inr ⟨?_, ?_⟩
      · have hr_orth_ne : (rightSupport A)ᗮ ≠ ⊥ := by
          intro hbot
          apply htop.2
          rw [← (rightSupport A).orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
        obtain ⟨η₀, hη₀_mem, hη₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_orth_ne
        rw [← (leftSupport A).orthogonal_orthogonal, ← (leftSupport B).orthogonal_orthogonal]
        refine Submodule.orthogonal_le fun ξ hξ ↦ ?_
        have hC : mkRankOne hp0 ξ η₀ ∈ orthComplement B :=
          hsub (supportOrthogonal_mkRankOne_of_mem_orthogonal hp0 A hξ hη₀_mem)
        have hker : (B.op†) ((rankOne ℂ ξ η₀) η₀) = 0 :=
          DFunLike.congr_fun hC.1 η₀
        rw [rankOne_apply, map_smul] at hker
        have hinner_ne : ⟪η₀, η₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hη₀_ne
        have hξ_ker : ξ ∈ (B.op†).ker := (smul_eq_zero.mp hker).resolve_left hinner_ne
        rwa [← orthogonal_leftSupport] at hξ_ker
      · have hl_orth_ne : (leftSupport A)ᗮ ≠ ⊥ := by
          intro hbot
          apply htop.1
          rw [← (leftSupport A).orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
        obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl_orth_ne
        rw [← (rightSupport A).orthogonal_orthogonal, ← (rightSupport B).orthogonal_orthogonal]
        refine Submodule.orthogonal_le fun η hη ↦ ?_
        have hC : mkRankOne hp0 ξ₀ η ∈ orthComplement B :=
          hsub (supportOrthogonal_mkRankOne_of_mem_orthogonal hp0 A hξ₀_mem hη)
        have hker : B.op (((rankOne ℂ ξ₀ η)†) ξ₀) = 0 :=
          DFunLike.congr_fun hC.2 ξ₀
        have hadj_ξ₀ : ((rankOne ℂ ξ₀ η)†) ξ₀ = ⟪ξ₀, ξ₀⟫_ℂ • η := by
          apply ext_inner_left ℂ fun y ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply,
            inner_smul_left, inner_smul_right, inner_conj_symm]
          ring
        rw [hadj_ξ₀, map_smul] at hker
        have hinner_ne : ⟪ξ₀, ξ₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ₀_ne
        have hη_ker : η ∈ B.op.ker := (smul_eq_zero.mp hker).resolve_left hinner_ne
        rwa [← orthogonal_rightSupport] at hη_ker
  · rintro ((hl_top | hr_top) | ⟨hl_le, hr_le⟩) C hC
    · have hC0 : C = 0 := by
        rw [mem_orthComplement_iff, supportOrthogonal_iff_support_le_orthogonal,
          hl_top, Submodule.top_orthogonal_eq_bot, le_bot_iff, leftSupport_eq_bot_iff] at hC
        exact hC.1
      rw [hC0]
      exact zero_mem_orthComplement B
    · have hC0 : C = 0 := by
        rw [mem_orthComplement_iff, supportOrthogonal_iff_support_le_orthogonal,
          hr_top, Submodule.top_orthogonal_eq_bot, le_bot_iff, rightSupport_eq_bot_iff] at hC
        exact hC.2
      rw [hC0]
      exact zero_mem_orthComplement B
    · rw [mem_orthComplement_iff, supportOrthogonal_iff_support_le_orthogonal] at hC ⊢
      exact ⟨hC.1.trans (Submodule.orthogonal_le hl_le),
        hC.2.trans (Submodule.orthogonal_le hr_le)⟩

/-- Any rank-one operator `A : SchattenClass p H` ($p > 0$) has left and right supports of
dimension $1$ and factors as $A = \sigma (\xi \otimes \eta)$ with $\sigma > 0$ and unit vectors
$\xi, \eta$. -/
private lemma rank_one_structure {p : ℝ} (hp0 : 0 < p) [CompleteSpace H]
    {A : SchattenClass p H} (hrank : Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) = 1) :
    Module.rank ℂ (leftSupport A) = 1 ∧ Module.rank ℂ (rightSupport A) = 1 ∧
      ∃ (σ : ℝ) (ξ η : H), 0 < σ ∧ ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ A = σ • mkRankOne hp0 ξ η := by
  have hfin_ran : Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) = 1 :=
    Module.finrank_eq_of_rank_eq hrank
  have hfd_ran : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.finite_of_finrank_pos (by omega)
  have hl_eq : leftSupport A = LinearMap.range (A.op : H →ₗ[ℂ] H) :=
    (LinearMap.range (A.op : H →ₗ[ℂ]
      H)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
  have hl_rank : Module.rank ℂ (leftSupport A) = 1 := by rwa [hl_eq]
  obtain ⟨u, hu_orth, hu_mem⟩ :=
    exists_orthonormal_fin_of_le_rank (leftSupport A) 1 (by simp [hl_rank])
  set ξ : H := u 0
  have hξ_norm : ‖ξ‖ = 1 := hu_orth.1 0
  have hξ_mem : ξ ∈ leftSupport A := hu_mem 0
  have hfd_l : FiniteDimensional ℂ (leftSupport A) := hl_eq ▸ hfd_ran
  have hspan_ξ : Submodule.span ℂ {ξ} = leftSupport A := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem ξ (leftSupport A)).mpr hξ_mem) ?_
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hξ_norm]; exact one_ne_zero)),
      hl_eq, hfin_ran]
  set y : H := (A.op†) ξ
  have hA_op : A.op = rankOne ℂ ξ y := by
    ext x
    have hx_mem : A.op x ∈ Submodule.span ℂ {ξ} := by
      rw [hspan_ξ, hl_eq]
      exact ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_mem
    have hc_eq : c = ⟪y, x⟫_ℂ := by
      calc c = c * ⟪ξ, ξ⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K, hξ_norm]; norm_num
        _ = ⟪ξ, c • ξ⟫_ℂ := by rw [inner_smul_right]
        _ = ⟪ξ, A.op x⟫_ℂ := by rw [hc]
        _ = ⟪y, x⟫_ℂ := by
              dsimp [y]
              rw [ContinuousLinearMap.adjoint_inner_left]
    rw [rankOne_apply, ← hc_eq, hc]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hA0 : A.op = 0 := by
      rw [hA_op, hy0]
      ext x
      simp
    rw [hA0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, rank_bot] at hrank
    exact zero_ne_one hrank
  let σ : ℝ := ‖y‖
  have hσ_pos : 0 < σ := norm_pos_iff.mpr hy_ne
  let η : H := (σ⁻¹ : ℂ) • y
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η, σ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  have hA_eq : A = σ • mkRankOne hp0 ξ η := by
    apply SchattenClass.ext
    rw [SchattenClass.op_real_smul, op_mkRankOne, hA_op]
    ext x
    simp only [FunLike.coe_smul, Pi.smul_apply, rankOne_apply, η, inner_smul_left,
      Complex.conj_inv, Complex.conj_ofReal]
    rw [← Complex.coe_smul, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
  have hadj_op : A.op† = rankOne ℂ y ξ := by
    rw [hA_op]
    ext x
    apply ext_inner_left ℂ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hadj_ran : LinearMap.range ((A.op† : H →L[ℂ] H) : H →ₗ[ℂ] H) = Submodule.span ℂ {y} := by
    rw [hadj_op]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ ⟪ξ, x⟫_ℂ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨ξ, ?_⟩
      change rankOne ℂ y ξ ξ = y
      rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hξ_norm]
      norm_num
  have hr_eq : rightSupport A = Submodule.span ℂ {y} := by
    rw [rightSupport_def, hadj_ran]
    exact (Submodule.isClosed_of_finiteDimensional
      (Submodule.span ℂ {y})).submodule_topologicalClosure_eq
  have hr_rank : Module.rank ℂ (rightSupport A) = 1 := by
    rw [hr_eq, ← Module.finrank_eq_rank, finrank_span_singleton hy_ne, Nat.cast_one]
  exact ⟨hl_rank, hr_rank, σ, ξ, η, hσ_pos, hξ_norm, hη_norm, hA_eq⟩

/-- Rank-one partial isometries are precisely the rank-one operators of quasi-norm $1$. -/
private lemma isPartialIsometry_and_rank_one_iff_norm_eq_one {p : ℝ} (hp0 : 0 < p)
    [CompleteSpace H] (e : SchattenClass p H) :
    (e.op.IsPartialIsometry ∧ Module.rank ℂ (LinearMap.range (e.op : H →ₗ[ℂ] H)) = 1) ↔
      (Module.rank ℂ (LinearMap.range (e.op : H →ₗ[ℂ] H)) = 1 ∧ schattenQuasiNorm e = 1) := by
  constructor
  · rintro ⟨hpi, hrank⟩
    obtain ⟨_, _, σ, ξ, η, hσ_pos, hξ, hη, he⟩ := rank_one_structure hp0 hrank
    have he_op : e.op = (σ : ℂ) • rankOne ℂ ξ η := by
      rw [he, SchattenClass.op_real_smul, op_mkRankOne, Complex.coe_smul]
    have hcomp : e.op ∘L e.op† ∘L e.op = e.op :=
      ContinuousLinearMap.isPartialIsometry_iff.mp hpi
    have hval : (e.op ∘L e.op† ∘L e.op) η = e.op η := DFunLike.congr_fun hcomp η
    have hlhs : (e.op ∘L e.op† ∘L e.op) η = ((σ ^ 3 : ℝ) : ℂ) • ξ := by
      rw [he_op]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal]
      have h1 : (rankOne ℂ ξ η) η = ξ := by
        rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hη]; norm_num
      have h2 : ((rankOne ℂ ξ η)†) ((σ : ℂ) • ξ) = (σ : ℂ) • η := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, inner_smul_left,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hξ, inner_smul_right, inner_conj_symm]
        norm_num
        ring
      have h3 : (rankOne ℂ ξ η) ((σ : ℂ) • ((σ : ℂ) • η)) = ((σ : ℂ) * (σ : ℂ)) • ξ := by
        rw [rankOne_apply, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]
        norm_num
      rw [h1, h2, h3, smul_smul]
      push_cast
      ring_nf
    have hrhs : e.op η = (σ : ℂ) • ξ := by
      rw [he_op, FunLike.coe_smul, Pi.smul_apply, rankOne_apply,
        inner_self_eq_norm_sq_to_K, hη]
      norm_num
    rw [hlhs, hrhs] at hval
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
    have hσ_cube : ((σ ^ 3 : ℝ) : ℂ) = (σ : ℂ) := smul_left_injective ℂ hξ_ne hval
    have hσ_cube_real : σ ^ 3 = σ := Complex.ofReal_injective hσ_cube
    have hσ_one : σ = 1 := by
      have hsq : σ ^ 2 = 1 := by nlinarith
      nlinarith
    refine ⟨hrank, ?_⟩
    rw [he, hσ_one, one_smul, schattenQuasiNorm_mkRankOne hp0 ξ η, hξ, hη, mul_one]
  · rintro ⟨hrank, hnorm⟩
    obtain ⟨_, _, σ, ξ, η, hσ_pos, hξ, hη, he⟩ := rank_one_structure hp0 hrank
    have hσ_one : σ = 1 := by
      rw [he, schattenQuasiNorm_real_smul, abs_of_pos hσ_pos, schattenQuasiNorm_mkRankOne hp0 ξ η,
        hξ, hη, mul_one, mul_one] at hnorm
      exact hnorm
    rw [he, hσ_one, one_smul]
    exact isPartialIsometry_and_rank_one_mkRankOne hp0 hξ hη

/-- Inequality $\mathrm{rank}_{\mathbb{C}}(\mathrm{ran}\, A) \le
\mathrm{rank}_{\mathbb{C}}(r(A))$ via restriction to the right support. -/
private lemma rank_range_le_rank_rightSupport {p : ℝ} [CompleteSpace H] (A : SchattenClass p H) :
    Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) ≤ Module.rank ℂ (rightSupport A) := by
  have hrange_eq : LinearMap.range (A.op : H →ₗ[ℂ] H) =
      LinearMap.range ((A.op.comp (rightSupport A).subtypeL : rightSupport A →L[ℂ] H) :
        rightSupport A →ₗ[ℂ] H) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let u : rightSupport A := ⟨(rightSupport A).starProjection x,
        (rightSupport A).starProjection_apply_mem x⟩
      refine ⟨u, ?_⟩
      change A.op ((rightSupport A).starProjection x) = A.op x
      have hdiff : x - (rightSupport A).starProjection x ∈ A.op.ker := by
        rw [← orthogonal_rightSupport]
        exact (rightSupport A).sub_starProjection_mem_orthogonal x
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
      exact hdiff.symm
    · rintro _ ⟨u, rfl⟩
      exact ⟨(u : H), rfl⟩
  rw [hrange_eq]
  exact rank_range_le _

end SupportHelpers

section RankOneRecognition

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.4** (`lem:rankone-recognition`): for $\dim H \ge 2$ and $0 \ne A \in \mathcal{S}_p(H)$
($p > 0$), $\mathrm{rank}(A) = 1$ if and only if $A^\perp$ is maximal among proper sets
$B^\perp$ ($B \ne 0$). -/
theorem rank_range_eq_one_iff_orthComplement_maximal (hp0 : 0 < p)
    (hdim : 2 ≤ Module.rank ℂ H) {A : SchattenClass p H} (hA : A ≠ 0) :
    Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) = 1 ↔
      ∀ B : SchattenClass p H, B ≠ 0 →
        orthComplement A ⊆ orthComplement B → orthComplement B = orthComplement A := by
  constructor
  · intro hrank B hB hsub
    obtain ⟨hl_rank, hr_rank, _⟩ := rank_one_structure hp0 hrank
    have hl_ne_top : leftSupport A ≠ ⊤ := by
      intro htop
      rw [htop, rank_top] at hl_rank
      rw [hl_rank] at hdim
      norm_num at hdim
    have hr_ne_top : rightSupport A ≠ ⊤ := by
      intro htop
      rw [htop, rank_top] at hr_rank
      rw [hr_rank] at hdim
      norm_num at hdim
    rcases (orthComplement_subset_iff hp0 A B).mp hsub with (ht | ht) | ⟨hl_le, hr_le⟩
    · exact absurd ht hl_ne_top
    · exact absurd ht hr_ne_top
    · have hfin_l : Module.finrank ℂ (leftSupport A) = 1 := Module.finrank_eq_of_rank_eq hl_rank
      have hfin_r : Module.finrank ℂ (rightSupport A) = 1 := Module.finrank_eq_of_rank_eq hr_rank
      have hfd_l : FiniteDimensional ℂ (leftSupport A) := Module.finite_of_finrank_pos (by omega)
      have hfd_r : FiniteDimensional ℂ (rightSupport A) := Module.finite_of_finrank_pos (by omega)
      have hfd_lB : FiniteDimensional ℂ (leftSupport B) :=
        Module.Finite.of_injective (Submodule.inclusion hl_le) (Submodule.inclusion_injective hl_le)
      have hfd_rB : FiniteDimensional ℂ (rightSupport B) :=
        Module.Finite.of_injective (Submodule.inclusion hr_le) (Submodule.inclusion_injective hr_le)
      have hlB_ne_bot : leftSupport B ≠ ⊥ := by rwa [ne_eq, leftSupport_eq_bot_iff]
      have hrB_ne_bot : rightSupport B ≠ ⊥ := by rwa [ne_eq, rightSupport_eq_bot_iff]
      have hl_eq : leftSupport B = leftSupport A := by
        refine Submodule.eq_of_le_of_finrank_eq hl_le ?_
        have hle := Submodule.finrank_mono hl_le
        have hpos : 0 < Module.finrank ℂ (leftSupport B) := by
          by_contra h0
          exact hlB_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
        omega
      have hr_eq : rightSupport B = rightSupport A := by
        refine Submodule.eq_of_le_of_finrank_eq hr_le ?_
        have hle := Submodule.finrank_mono hr_le
        have hpos : 0 < Module.finrank ℂ (rightSupport B) := by
          by_contra h0
          exact hrB_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
        omega
      refine subset_antisymm ?_ hsub
      exact (orthComplement_subset_iff hp0 B A).mpr
        (Or.inr ⟨hl_eq.symm.le, hr_eq.symm.le⟩)
  · intro hmax
    by_contra hne_one
    have hex_x : ∃ x : H, A.op x ≠ 0 := by
      by_contra! hall
      exact hA (SchattenClass.ext (ContinuousLinearMap.ext hall))
    obtain ⟨x₀, hx₀⟩ := hex_x
    let y₀ : LinearMap.range (A.op : H →ₗ[ℂ] H) := ⟨A.op x₀, ⟨x₀, rfl⟩⟩
    have hy₀ : y₀ ≠ 0 := Subtype.coe_ne_coe.mp hx₀
    have hge1 : (1 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
      have hspan : Module.rank ℂ (Submodule.span ℂ ({y₀} : Set _)) = 1 := by
        rw [← Module.finrank_eq_rank, finrank_span_singleton hy₀, Nat.cast_one]
      exact hspan.symm.trans_le
        ((Submodule.rank_mono le_top).trans_eq (rank_top ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H))))
    have htwo_ran : (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
      have hlt : (1 : Cardinal) < Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
        lt_of_le_of_ne hge1 (Ne.symm hne_one)
      by_cases hfin_ran : Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) < Cardinal.aleph0
      · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin_ran
        rw [hn] at hlt ⊢
        norm_cast at hlt ⊢
      · exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (not_lt.mp hfin_ran)
    have htwo_l : (2 : Cardinal) ≤ Module.rank ℂ (leftSupport A) :=
      htwo_ran.trans (Submodule.rank_mono (Submodule.le_topologicalClosure _))
    have htwo_r : (2 : Cardinal) ≤ Module.rank ℂ (rightSupport A) :=
      htwo_ran.trans (rank_range_le_rank_rightSupport A)
    obtain ⟨u, hu_orth, hu_mem⟩ :=
      exists_orthonormal_fin_of_le_rank (leftSupport A) 2 (by simpa using htwo_l)
    obtain ⟨v, hv_orth, hv_mem⟩ :=
      exists_orthonormal_fin_of_le_rank (rightSupport A) 2 (by simpa using htwo_r)
    let B : SchattenClass p H := mkRankOne hp0 (u 0) (v 0)
    let C : SchattenClass p H := mkRankOne hp0 (u 1) (v 1)
    have hB_ne : B ≠ 0 := by
      rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0,
        hu_orth.1 0, hv_orth.1 0, mul_one]
      exact one_ne_zero
    have hsub_AB : orthComplement A ⊆ orthComplement B := by
      obtain ⟨hlB, hrB⟩ := supports_mkRankOne_le hp0 (u 0) (v 0)
      exact (orthComplement_subset_iff hp0 A B).mpr
        (Or.inr ⟨hlB.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (hu_mem 0)),
          hrB.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv_mem 0))⟩)
    have hC_in_B : C ∈ orthComplement B := by
      rw [mem_orthComplement_iff, supportOrthogonal_iff]
      constructor
      · ext x
        simp only [B, C, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
        have hadj : ((rankOne ℂ (u 0) (v 0))†) ((rankOne ℂ (u 1) (v 1)) x) =
            (⟪v 1, x⟫_ℂ * ⟪u 0, u 1⟫_ℂ) • v 0 := by
          apply ext_inner_left ℂ fun z ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
            inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm]
          ring
        rw [hadj, hu_orth.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_smul]
      · ext x
        simp only [B, C, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
        have hadj : ((rankOne ℂ (u 1) (v 1))†) x = ⟪u 1, x⟫_ℂ • v 1 := by
          apply ext_inner_left ℂ fun z ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply,
            inner_smul_left, inner_smul_right, inner_conj_symm]
          ring
        rw [hadj, rankOne_apply, inner_smul_right, hv_orth.2 (by decide : (0 : Fin 2) ≠ 1),
          mul_zero, zero_smul]
    have hC_not_A : C ∉ orthComplement A := by
      intro hCA
      rw [mem_orthComplement_iff, supportOrthogonal_iff_support_le_orthogonal] at hCA
      have hu1_in_C : u 1 ∈ leftSupport C := by
        refine Submodule.le_topologicalClosure _ ⟨v 1, ?_⟩
        change rankOne ℂ (u 1) (v 1) (v 1) = u 1
        rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hv_orth.1 1]
        norm_num
      have hu1_orth : u 1 ∈ (leftSupport A)ᗮ := hCA.1 hu1_in_C
      have hzero : u 1 = 0 :=
        Submodule.disjoint_def.mp (disjoint_orthogonal_self (leftSupport A)) (u 1)
          (hu_mem 1) hu1_orth
      have hnorm1 : ‖u 1‖ = 1 := hu_orth.1 1
      rw [hzero, norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    have hBA : orthComplement B = orthComplement A := hmax B hB_ne hsub_AB
    exact hC_not_A (hBA ▸ hC_in_B)

section IsometryRankOne

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {f : SchattenClass p H₁ → SchattenClass p H₂}

/-- A max-phase isometry ($0 < p < 1$) from a Hilbert space of dimension $\ge 2$ forces the
target Hilbert space to also have dimension $\ge 2$. -/
private lemma two_le_rank_target_of_isMaxPhaseIsometry (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hdim : 2 ≤ Module.rank ℂ H₁) :
    2 ≤ Module.rank ℂ H₂ := by
  obtain ⟨u, hu_orth, _⟩ :=
    exists_orthonormal_fin_of_le_rank (⊤ : Submodule ℂ H₁) 2 (by simpa using hdim)
  let A₀ : SchattenClass p H₁ := mkRankOne hp0 (u 0) (u 0)
  let A₁ : SchattenClass p H₁ := mkRankOne hp0 (u 1) (u 1)
  have hA₀_ne : A₀ ≠ 0 := by
    rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hu_orth.1 0,
      mul_one]
    exact one_ne_zero
  have hA₁_ne : A₁ ≠ 0 := by
    rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hu_orth.1 1,
      mul_one]
    exact one_ne_zero
  have horth_A : SupportOrthogonal A₀ A₁ := by
    rw [supportOrthogonal_iff]
    constructor
    · ext x
      simp only [A₀, A₁, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (u 0) (u 0))†) ((rankOne ℂ (u 1) (u 1)) x) =
          (⟪u 1, x⟫_ℂ * ⟪u 0, u 1⟫_ℂ) • u 0 := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, hu_orth.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_smul]
    · ext x
      simp only [A₀, A₁, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (u 1) (u 1))†) x = ⟪u 1, x⟫_ℂ • u 1 := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, rankOne_apply, inner_smul_right, hu_orth.2 (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, zero_smul]
  have hfA₀_ne : f A₀ ≠ 0 := (hf.map_eq_zero_iff A₀).not.mpr hA₀_ne
  have hfA₁_ne : f A₁ ≠ 0 := (hf.map_eq_zero_iff A₁).not.mpr hA₁_ne
  have horth_f : SupportOrthogonal (f A₀) (f A₁) :=
    (hf.supportOrthogonal_iff hp0 hp1 A₀ A₁).mpr horth_A
  obtain ⟨w₀, _, hw₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((leftSupport_eq_bot_iff (f A₀)).not.mpr hfA₀_ne)
  obtain ⟨w₁, hw₁_mem, hw₁_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((leftSupport_eq_bot_iff (f A₁)).not.mpr hfA₁_ne)
  have hinner0 : ⟪w₀, w₁⟫_ℂ = 0 := by
    have hw₁_orth : w₁ ∈ (leftSupport (f A₀))ᗮ :=
      ((supportOrthogonal_iff_support_le_orthogonal.mp horth_f).1) hw₁_mem
    exact (Submodule.mem_orthogonal _ w₁).mp hw₁_orth w₀ ‹_›
  let z₀ : H₂ := (‖w₀‖⁻¹ : ℂ) • w₀
  let z₁ : H₂ := (‖w₁‖⁻¹ : ℂ) • w₁
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp [z₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hz₁_norm : ‖z₁‖ = 1 := by
    dsimp [z₁]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w₁),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne)]
  have hz_orth : Orthonormal ℂ ![z₀, z₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hz₀_norm]
    · simp [z₀, z₁, inner_smul_left, inner_smul_right, hinner0]
    · simp [z₀, z₁, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mpr hinner0]
    · simp [hz₁_norm]
  have hfd_span : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![z₀, z₁])) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hspan_rank : Module.rank ℂ (Submodule.span ℂ (Set.range ![z₀, z₁])) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hz_orth.linearIndependent, Fintype.card_fin]
    norm_num
  exact hspan_rank.symm.trans_le ((Submodule.rank_mono le_top).trans_eq (rank_top ℂ H₂))

/-- A surjective max-phase isometry ($0 < p < 1$) preserves $\dim H \ge 2$ in both directions. -/
private lemma two_le_rank_iff_of_surjective_isMaxPhaseIsometry (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f) :
    2 ≤ Module.rank ℂ H₂ ↔ 2 ≤ Module.rank ℂ H₁ := by
  refine ⟨fun hdim₂ ↦ ?_, two_le_rank_target_of_isMaxPhaseIsometry hf hp0 hp1⟩
  obtain ⟨w, hw_orth, _⟩ :=
    exists_orthonormal_fin_of_le_rank (⊤ : Submodule ℂ H₂) 2 (by simpa using hdim₂)
  let W₀ : SchattenClass p H₂ := mkRankOne hp0 (w 0) (w 0)
  let W₁ : SchattenClass p H₂ := mkRankOne hp0 (w 1) (w 1)
  have hW₀_ne : W₀ ≠ 0 := by
    rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hw_orth.1 0,
      mul_one]
    exact one_ne_zero
  have hW₁_ne : W₁ ≠ 0 := by
    rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hw_orth.1 1,
      mul_one]
    exact one_ne_zero
  have horth_W : SupportOrthogonal W₀ W₁ := by
    rw [supportOrthogonal_iff]
    constructor
    · ext x
      simp only [W₀, W₁, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (w 0) (w 0))†) ((rankOne ℂ (w 1) (w 1)) x) =
          (⟪w 1, x⟫_ℂ * ⟪w 0, w 1⟫_ℂ) • w 0 := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, hw_orth.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_smul]
    · ext x
      simp only [W₀, W₁, op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (w 1) (w 1))†) x = ⟪w 1, x⟫_ℂ • w 1 := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, rankOne_apply, inner_smul_right, hw_orth.2 (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, zero_smul]
  obtain ⟨A₀, hA₀⟩ := hsurj W₀
  obtain ⟨A₁, hA₁⟩ := hsurj W₁
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0; apply hW₀_ne; rw [← hA₀, h0, hf.map_zero]
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply hW₁_ne; rw [← hA₁, h0, hf.map_zero]
  have horth_A : SupportOrthogonal A₀ A₁ :=
    (hf.supportOrthogonal_iff hp0 hp1 A₀ A₁).mp (by rwa [hA₀, hA₁])
  obtain ⟨u₀, _, hu₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((leftSupport_eq_bot_iff A₀).not.mpr hA₀_ne)
  obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((leftSupport_eq_bot_iff A₁).not.mpr hA₁_ne)
  have hinner0 : ⟪u₀, u₁⟫_ℂ = 0 := by
    have hu₁_orth : u₁ ∈ (leftSupport A₀)ᗮ :=
      ((supportOrthogonal_iff_support_le_orthogonal.mp horth_A).1) hu₁_mem
    exact (Submodule.mem_orthogonal _ u₁).mp hu₁_orth u₀ ‹_›
  let z₀ : H₁ := (‖u₀‖⁻¹ : ℂ) • u₀
  let z₁ : H₁ := (‖u₁‖⁻¹ : ℂ) • u₁
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp [z₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hz₁_norm : ‖z₁‖ = 1 := by
    dsimp [z₁]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u₁),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne)]
  have hz_orth : Orthonormal ℂ ![z₀, z₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hz₀_norm]
    · simp [z₀, z₁, inner_smul_left, inner_smul_right, hinner0]
    · simp [z₀, z₁, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mpr hinner0]
    · simp [hz₁_norm]
  have hfd_span : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![z₀, z₁])) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hspan_rank : Module.rank ℂ (Submodule.span ℂ (Set.range ![z₀, z₁])) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hz_orth.linearIndependent, Fintype.card_fin]
    norm_num
  exact hspan_rank.symm.trans_le ((Submodule.rank_mono le_top).trans_eq (rank_top ℂ H₁))

/-- In a Hilbert space of rank $< 2$, an operator has rank $1$ if and only if it is nonzero. -/
private lemma rank_range_eq_one_iff_ne_zero_of_rank_lt_two {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (hdim : ¬ (2 ≤ Module.rank ℂ K))
    (B : SchattenClass p K) :
    Module.rank ℂ (LinearMap.range (B.op : K →ₗ[ℂ] K)) = 1 ↔ B ≠ 0 := by
  have hlt2 : Module.rank ℂ K < 2 := lt_of_not_ge hdim
  have hlt_aleph : Module.rank ℂ K < Cardinal.aleph0 :=
    hlt2.trans (Cardinal.natCast_lt_aleph0 (n := 2))
  have hle1 : Module.rank ℂ K ≤ 1 := by
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt_aleph
    rw [hn] at hlt2 ⊢
    norm_cast at hlt2 ⊢
    omega
  have hfd : FiniteDimensional ℂ K :=
    (finiteDimensional_iff_rank_lt_aleph0 K).mpr hlt_aleph
  have hfin1 : Module.finrank ℂ K ≤ 1 := by
    have hrank_eq := Module.finrank_eq_rank ℂ K
    rw [← hrank_eq] at hle1
    exact Nat.cast_le.mp hle1
  constructor
  · intro hrank hB0
    rw [hB0, SchattenClass.op_zero, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.range_zero, rank_bot] at hrank
    exact zero_ne_one hrank
  · intro hB
    have hne_bot : LinearMap.range (B.op : K →ₗ[ℂ] K) ≠ ⊥ := by
      intro hbot
      apply hB
      apply SchattenClass.ext
      ext x
      have hx : B.op x ∈ (⊥ : Submodule ℂ K) :=
        hbot ▸ LinearMap.mem_range_self (B.op : K →ₗ[ℂ] K) x
      simpa using hx
    have hpos : 0 < Module.finrank ℂ (LinearMap.range (B.op : K →ₗ[ℂ] K)) := by
      by_contra h0
      exact hne_bot (Submodule.finrank_eq_zero.mp (by omega))
    have hle_K : Module.finrank ℂ (LinearMap.range (B.op : K →ₗ[ℂ] K)) ≤ Module.finrank ℂ K :=
      Submodule.finrank_le (LinearMap.range (B.op : K →ₗ[ℂ] K))
    have hfin_eq : Module.finrank ℂ (LinearMap.range (B.op : K →ₗ[ℂ] K)) = 1 := by omega
    rw [← Module.finrank_eq_rank, hfin_eq, Nat.cast_one]

/-- **Lemma 2.4 (corollary)** (`lem:rankone-recognition`): for $0 < p < 1$, every surjective
max-phase isometry $f : \mathcal{S}_p(H_1) \to \mathcal{S}_p(H_2)$ preserves rank-one operators
in both directions. -/
theorem IsMaxPhaseIsometry.rank_range_eq_one_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (A : SchattenClass p H₁) :
    Module.rank ℂ (LinearMap.range ((f A).op : H₂ →ₗ[ℂ] H₂)) = 1 ↔
      Module.rank ℂ (LinearMap.range (A.op : H₁ →ₗ[ℂ] H₁)) = 1 := by
  by_cases hdim : 2 ≤ Module.rank ℂ H₁
  · by_cases hA : A = 0
    · subst hA
      rw [hf.map_zero, SchattenClass.op_zero, ContinuousLinearMap.toLinearMap_zero,
        LinearMap.range_zero, rank_bot]
      simp
    · have hfA : f A ≠ 0 := (hf.map_eq_zero_iff A).not.mpr hA
      have hdim₂ : 2 ≤ Module.rank ℂ H₂ := two_le_rank_target_of_isMaxPhaseIsometry hf hp0 hp1 hdim
      rw [rank_range_eq_one_iff_orthComplement_maximal hp0 hdim₂ hfA,
        rank_range_eq_one_iff_orthComplement_maximal hp0 hdim hA]
      constructor
      · intro hmax B hB hsub
        have hfB : f B ≠ 0 := (hf.map_eq_zero_iff B).not.mpr hB
        have hsub_f : orthComplement (f A) ⊆ orthComplement (f B) :=
          (hf.orthComplement_subset_iff hp0 hp1 hsurj A B).mpr hsub
        have heq_f := hmax (f B) hfB hsub_f
        exact subset_antisymm
          ((hf.orthComplement_subset_iff hp0 hp1 hsurj B A).mp heq_f.le) hsub
      · intro hmax W hW hsub
        obtain ⟨B, rfl⟩ := hsurj W
        have hB : B ≠ 0 := (hf.map_eq_zero_iff B).not.mp hW
        have hsub_A : orthComplement A ⊆ orthComplement B :=
          (hf.orthComplement_subset_iff hp0 hp1 hsurj A B).mp hsub
        have heq_A := hmax B hB hsub_A
        exact subset_antisymm
          ((hf.orthComplement_subset_iff hp0 hp1 hsurj B A).mpr heq_A.le) hsub
  · have hdim₂ : ¬ (2 ≤ Module.rank ℂ H₂) :=
      mt (two_le_rank_iff_of_surjective_isMaxPhaseIsometry hf hp0 hp1 hsurj).mp hdim
    rw [rank_range_eq_one_iff_ne_zero_of_rank_lt_two hdim₂ (f A),
      rank_range_eq_one_iff_ne_zero_of_rank_lt_two hdim A]
    exact (hf.map_eq_zero_iff A).not

/-- A surjective max-phase isometry ($0 < p < 1$) preserves rank-one partial isometries in both
directions. -/
theorem IsMaxPhaseIsometry.isPartialIsometry_and_rank_one_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (e : SchattenClass p H₁) :
    ((f e).op.IsPartialIsometry ∧ Module.rank ℂ (LinearMap.range ((f e).op : H₂ →ₗ[ℂ] H₂)) = 1) ↔
      (e.op.IsPartialIsometry ∧ Module.rank ℂ (LinearMap.range (e.op : H₁ →ₗ[ℂ] H₁)) = 1) := by
  rw [isPartialIsometry_and_rank_one_iff_norm_eq_one hp0 (f e),
    isPartialIsometry_and_rank_one_iff_norm_eq_one hp0 e,
    hf.rank_range_eq_one_iff hp0 hp1 hsurj e, hf.norm_map e]

end IsometryRankOne

end RankOneRecognition

/-! ### 4. Finite-Rank Recognition and Invariance (Lemma 2.5) -/

section FiniteRankRecognition

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Existence of a family of $m$ pairwise support-orthogonal rank-one partial isometries $e_j$
with $A^\perp \subseteq e_j^\perp$ whenever
$m \le \mathrm{rank}_{\mathbb{C}}(\mathrm{ran}\, A)$. -/
private lemma exists_orthRankOneSystem_of_le_rank (hp0 : 0 < p)
    (A : SchattenClass p H) (m : ℕ)
    (hm : (m : Cardinal) ≤ Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H))) :
    ∃ e : Fin m → SchattenClass p H,
      Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)) ∧
      (∀ j : Fin m, (e j).op.IsPartialIsometry ∧
        Module.rank ℂ (LinearMap.range ((e j).op : H →ₗ[ℂ] H)) = 1) ∧
      (∀ j : Fin m, orthComplement A ⊆ orthComplement (e j)) := by
  have hm_l : (m : Cardinal) ≤ Module.rank ℂ (leftSupport A) :=
    hm.trans (Submodule.rank_mono (Submodule.le_topologicalClosure _))
  have hm_r : (m : Cardinal) ≤ Module.rank ℂ (rightSupport A) :=
    hm.trans (rank_range_le_rank_rightSupport A)
  obtain ⟨u, hu_orth, hu_mem⟩ := exists_orthonormal_fin_of_le_rank (leftSupport A) m hm_l
  obtain ⟨v, hv_orth, hv_mem⟩ := exists_orthonormal_fin_of_le_rank (rightSupport A) m hm_r
  refine ⟨fun j ↦ mkRankOne hp0 (u j) (v j), ?_, ?_, ?_⟩
  · intro i j hij
    rw [supportOrthogonal_iff]
    constructor
    · ext x
      simp only [op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (u i) (v i))†) ((rankOne ℂ (u j) (v j)) x) =
          (⟪v j, x⟫_ℂ * ⟪u i, u j⟫_ℂ) • v i := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, hu_orth.2 hij, mul_zero, zero_smul]
    · ext x
      simp only [op_mkRankOne, ContinuousLinearMap.comp_apply, zero_apply]
      have hadj : ((rankOne ℂ (u j) (v j))†) x = ⟪u j, x⟫_ℂ • v j := by
        apply ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply,
          inner_smul_left, inner_smul_right, inner_conj_symm]
        ring
      rw [hadj, rankOne_apply, inner_smul_right, hv_orth.2 hij, mul_zero, zero_smul]
  · intro j
    exact isPartialIsometry_and_rank_one_mkRankOne hp0 (hu_orth.1 j) (hv_orth.1 j)
  · intro j
    obtain ⟨hl, hr⟩ := supports_mkRankOne_le hp0 (u j) (v j)
    exact (orthComplement_subset_iff hp0 A (mkRankOne hp0 (u j) (v j))).mpr
      (Or.inr ⟨hl.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (hu_mem j)),
        hr.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv_mem j))⟩)

omit [CompleteSpace H] in
/-- For a finite-rank operator $A$, `leftSupport A` has finite dimension equal to
$\mathrm{finrank}_{\mathbb{C}}(\mathrm{ran}\, A)$. -/
theorem finrank_leftSupport_eq_finrank_range {A : SchattenClass p H}
    (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) :
    Module.finrank ℂ (leftSupport A) = Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
  have hfd : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hfin
  have hl_eq : leftSupport A = LinearMap.range (A.op : H →ₗ[ℂ] H) :=
    (LinearMap.range (A.op : H →ₗ[ℂ]
      H)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
  rw [hl_eq]

/-- Linear equivalence $r(A) \simeq_{\mathbb{C}} \mathrm{ran}(A)$ induced by restricting $A$ to its
right support. -/
private def rightSupportLinearEquivRange (A : SchattenClass p H) :
    rightSupport A ≃ₗ[ℂ] LinearMap.range (A.op : H →ₗ[ℂ] H) :=
  LinearEquiv.ofBijective
    ({ toFun := fun u ↦ ⟨A.op (u : H), ⟨(u : H), rfl⟩⟩
       map_add' := fun u v ↦ Subtype.ext (map_add A.op _ _)
       map_smul' := fun c u ↦ Subtype.ext (map_smul A.op _ _) } :
      rightSupport A →ₗ[ℂ] LinearMap.range (A.op : H →ₗ[ℂ] H))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Subtype.ext_iff] at hu
      have hker : (u : H) ∈ (rightSupport A)ᗮ := by
        rw [orthogonal_rightSupport]
        exact hu
      exact Subtype.ext (Submodule.disjoint_def.mp
        (disjoint_orthogonal_self (rightSupport A)) (u : H) u.2 hker),
     by
      rintro ⟨_, x, rfl⟩
      refine ⟨⟨(rightSupport A).starProjection x,
        (rightSupport A).starProjection_apply_mem x⟩, ?_⟩
      apply Subtype.ext
      have hdiff : x - (rightSupport A).starProjection x ∈ A.op.ker := by
        rw [← orthogonal_rightSupport]
        exact (rightSupport A).sub_starProjection_mem_orthogonal x
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
      exact hdiff.symm⟩

/-- For a finite-rank operator $A$, `rightSupport A` has finite dimension equal to
$\mathrm{finrank}_{\mathbb{C}}(\mathrm{ran}\, A)$. -/
theorem finrank_rightSupport_eq_finrank_range {A : SchattenClass p H}
    (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) :
    Module.finrank ℂ (rightSupport A) = Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
  have hfd_ran : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hfin
  exact (rightSupportLinearEquivRange A).finrank_eq

/-- Upper bound $m \le \mathrm{finrank}_{\mathbb{C}}(\mathrm{ran}\, A)$ for any system of
$m$ pairwise support-orthogonal rank-one partial isometries $e_j$ with $A^\perp \subseteq e_j^\perp$
when $A$ has finite rank ($p > 0$). -/
private lemma card_le_finrank_range_of_orthRankOneSystem (hp0 : 0 < p)
    {A : SchattenClass p H} (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) {m : ℕ}
    (e : Fin m → SchattenClass p H)
    (horth : Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)))
    (hrank1 : ∀ j : Fin m, (e j).op.IsPartialIsometry ∧
      Module.rank ℂ (LinearMap.range ((e j).op : H →ₗ[ℂ] H)) = 1)
    (hsub : ∀ j : Fin m, orthComplement A ⊆ orthComplement (e j)) :
    m ≤ Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
  have hfd_ran : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hfin
  have hl_eq : leftSupport A = LinearMap.range (A.op : H →ₗ[ℂ] H) :=
    (LinearMap.range (A.op : H →ₗ[ℂ]
      H)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
  have hfd_l : FiniteDimensional ℂ (leftSupport A) := hl_eq ▸ hfd_ran
  have hfd_r : FiniteDimensional ℂ (rightSupport A) :=
    Module.Finite.equiv (rightSupportLinearEquivRange A).symm
  have hl_le (j : Fin m) : leftSupport (e j) ≤ leftSupport A := by
    rcases (orthComplement_subset_iff hp0 A (e j)).mp (hsub j) with (ht | ht) | ⟨hl, _⟩
    · rw [ht]
      exact le_top
    · have hfd_H : FiniteDimensional ℂ H :=
        Module.Finite.equiv (LinearEquiv.ofTop (rightSupport A) ht)
      have hfin_eq : Module.finrank ℂ (leftSupport A) = Module.finrank ℂ H := by
        rw [finrank_leftSupport_eq_finrank_range hfin, ← finrank_rightSupport_eq_finrank_range hfin,
          ht, finrank_top]
      have hl_top : leftSupport A = ⊤ := Submodule.eq_top_of_finrank_eq hfin_eq
      rw [hl_top]
      exact le_top
    · exact hl
  have hex_vec (j : Fin m) : ∃ w : H, w ∈ leftSupport A ∧ ‖w‖ = 1 ∧ w ∈ leftSupport (e j) := by
    obtain ⟨_, _, σ, ξ, η, hσ_pos, hξ, hη, he_j⟩ := rank_one_structure hp0 (hrank1 j).2
    have hξ_mem : ξ ∈ leftSupport (e j) := by
      refine Submodule.le_topologicalClosure _ ⟨(σ⁻¹ : ℂ) • η, ?_⟩
      change (e j).op ((σ⁻¹ : ℂ) • η) = ξ
      rw [he_j, SchattenClass.op_real_smul, op_mkRankOne, FunLike.coe_smul,
        Pi.smul_apply, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hη,
        ← Complex.coe_smul, smul_smul]
      norm_num
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_smul]
    exact ⟨ξ, hl_le j hξ_mem, hξ, hξ_mem⟩
  choose w hwA hw_norm hw_ej using hex_vec
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [inner_self_eq_norm_sq_to_K, hw_norm i]
    · simp only [hij, ↓reduceIte]
      have hle := (supportOrthogonal_iff_support_le_orthogonal.mp (horth hij)).1
      exact (Submodule.mem_orthogonal _ (w j)).mp (hle (hw_ej j)) (w i) (hw_ej i)
  let w' : Fin m → leftSupport A := fun j ↦ ⟨w j, hwA j⟩
  have hw'_orth : Orthonormal ℂ w' := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp hw_orth) i j
  have hcard : Fintype.card (Fin m) ≤ Module.finrank ℂ (leftSupport A) :=
    hw'_orth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_leftSupport_eq_finrank_range hfin] at hcard
  exact hcard

/-- **Lemma 2.5 (finite-rank characterization)** (`lem:finite-rank-recognition`): for $p > 0$,
an operator $A \in \mathcal{S}_p(H)$ has finite rank if and only if the cardinalities $m$ of
families of pairwise support-orthogonal rank-one partial isometries $e_1, \dots, e_m$ with
$A^\perp \subseteq e_j^\perp$ are uniformly bounded above. -/
theorem hasFiniteRange_iff_bddAbove_orthRankOneSystem (hp0 : 0 < p) (A : SchattenClass p H) :
    (A.op : H →ₗ[ℂ] H).HasFiniteRange ↔
      ∃ M : ℕ, ∀ m : ℕ,
        (∃ e : Fin m → SchattenClass p H,
          Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)) ∧
          (∀ j : Fin m, (e j).op.IsPartialIsometry ∧
            Module.rank ℂ (LinearMap.range ((e j).op : H →ₗ[ℂ] H)) = 1) ∧
          (∀ j : Fin m, orthComplement A ⊆ orthComplement (e j))) →
        m ≤ M := by
  constructor
  · intro hfin
    refine ⟨Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)), ?_⟩
    rintro m ⟨e, horth, hrank1, hsub⟩
    exact card_le_finrank_range_of_orthRankOneSystem hp0 hfin e horth hrank1 hsub
  · rintro ⟨M, hM⟩
    by_contra hnot_fin
    have hnot_fd : ¬ FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
      mt Module.Finite.iff_fg.mp hnot_fin
    have haleph0 : Cardinal.aleph0 ≤ Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
      not_lt.mp (mt (finiteDimensional_iff_rank_lt_aleph0 _).mpr hnot_fd)
    have hle_M1 : ((M + 1 : ℕ) : Cardinal) ≤
        Module.rank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
      (Cardinal.natCast_lt_aleph0 (n := M + 1)).le.trans haleph0
    have hex := exists_orthRankOneSystem_of_le_rank hp0 A (M + 1) hle_M1
    have hcontra := hM (M + 1) hex
    omega

/-- **Lemma 2.5 (exact rank formula)** (`lem:finite-rank-recognition`): for $p > 0$ and a
finite-rank operator $A \in \mathcal{S}_p(H)$, $\mathrm{rank}(A) = r$ if and only if $r$
is the maximum cardinality of a family of pairwise support-orthogonal rank-one partial isometries
$e_1, \dots, e_r$ satisfying $A^\perp \subseteq e_j^\perp$ for every $j$. -/
theorem finrank_range_eq_iff_max_orthRankOneSystem (hp0 : 0 < p)
    {A : SchattenClass p H} (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) (r : ℕ) :
    Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) = r ↔
      (∃ e : Fin r → SchattenClass p H,
        Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)) ∧
        (∀ j : Fin r, (e j).op.IsPartialIsometry ∧
          Module.rank ℂ (LinearMap.range ((e j).op : H →ₗ[ℂ] H)) = 1) ∧
        (∀ j : Fin r, orthComplement A ⊆ orthComplement (e j))) ∧
      (∀ m : ℕ,
        (∃ e : Fin m → SchattenClass p H,
          Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)) ∧
          (∀ j : Fin m, (e j).op.IsPartialIsometry ∧
            Module.rank ℂ (LinearMap.range ((e j).op : H →ₗ[ℂ] H)) = 1) ∧
          (∀ j : Fin m, orthComplement A ⊆ orthComplement (e j))) →
        m ≤ r) := by
  have hfd_ran : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hfin
  constructor
  · rintro rfl
    refine ⟨exists_orthRankOneSystem_of_le_rank hp0 A _ (by simp [Module.finrank_eq_rank]), ?_⟩
    rintro m ⟨e, horth, hrank1, hsub⟩
    exact card_le_finrank_range_of_orthRankOneSystem hp0 hfin e horth hrank1 hsub
  · rintro ⟨hex_r, hmax⟩
    have hle1 : r ≤ Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := by
      rcases hex_r with ⟨e, horth, hrank1, hsub⟩
      exact card_le_finrank_range_of_orthRankOneSystem hp0 hfin e horth hrank1 hsub
    have hle2 : Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) ≤ r :=
      hmax _ (exists_orthRankOneSystem_of_le_rank hp0 A _ (by simp [Module.finrank_eq_rank]))
    exact le_antisymm hle2 hle1

section IsometryFiniteRank

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {f : SchattenClass p H₁ → SchattenClass p H₂}

/-- Transport of orthogonal rank-one partial-isometry systems across a surjective max-phase
isometry ($0 < p < 1$). -/
private lemma exists_orthRankOneSystem_map_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (A : SchattenClass p H₁) (m : ℕ) :
    (∃ w : Fin m → SchattenClass p H₂,
      Pairwise (fun i j ↦ SupportOrthogonal (w i) (w j)) ∧
      (∀ j : Fin m, (w j).op.IsPartialIsometry ∧
        Module.rank ℂ (LinearMap.range ((w j).op : H₂ →ₗ[ℂ] H₂)) = 1) ∧
      (∀ j : Fin m, orthComplement (f A) ⊆ orthComplement (w j))) ↔
    (∃ e : Fin m → SchattenClass p H₁,
      Pairwise (fun i j ↦ SupportOrthogonal (e i) (e j)) ∧
      (∀ j : Fin m, (e j).op.IsPartialIsometry ∧
        Module.rank ℂ (LinearMap.range ((e j).op : H₁ →ₗ[ℂ] H₁)) = 1) ∧
      (∀ j : Fin m, orthComplement A ⊆ orthComplement (e j))) := by
  constructor
  · rintro ⟨w, horth, hrank1, hsub⟩
    choose e he using fun j : Fin m ↦ hsurj (w j)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i j hij
      exact (hf.supportOrthogonal_iff hp0 hp1 (e i) (e j)).mp (by rw [he i, he j]; exact horth hij)
    · intro j
      exact (hf.isPartialIsometry_and_rank_one_iff hp0 hp1 hsurj (e j)).mp
        (by rw [he j]; exact hrank1 j)
    · intro j
      exact (hf.orthComplement_subset_iff hp0 hp1 hsurj A (e j)).mp (by rw [he j]; exact hsub j)
  · rintro ⟨e, horth, hrank1, hsub⟩
    refine ⟨fun j ↦ f (e j), ?_, ?_, ?_⟩
    · intro i j hij
      exact (hf.supportOrthogonal_iff hp0 hp1 (e i) (e j)).mpr (horth hij)
    · intro j
      exact (hf.isPartialIsometry_and_rank_one_iff hp0 hp1 hsurj (e j)).mpr (hrank1 j)
    · intro j
      exact (hf.orthComplement_subset_iff hp0 hp1 hsurj A (e j)).mpr (hsub j)

/-- **Lemma 2.5 (finite-rank invariance)** (`lem:finite-rank-recognition`): for $0 < p < 1$, a
surjective max-phase isometry $f : \mathcal{S}_p(H_1) \to \mathcal{S}_p(H_2)$ preserves finite
rank in both directions. -/
theorem IsMaxPhaseIsometry.hasFiniteRange_iff (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    (A : SchattenClass p H₁) :
    ((f A).op : H₂ →ₗ[ℂ] H₂).HasFiniteRange ↔ (A.op : H₁ →ₗ[ℂ] H₁).HasFiniteRange := by
  rw [hasFiniteRange_iff_bddAbove_orthRankOneSystem hp0 (f A),
    hasFiniteRange_iff_bddAbove_orthRankOneSystem hp0 A]
  simp_rw [exists_orthRankOneSystem_map_iff hf hp0 hp1 hsurj A]

/-- **Lemma 2.5 (exact rank invariance)** (`lem:finite-rank-recognition`): for $0 < p < 1$, a
surjective max-phase isometry preserves $\mathrm{finrank}_{\mathbb{C}}(\mathrm{ran}\, A)$
for every finite-rank operator $A \in \mathcal{S}_p(H_1)$. -/
theorem IsMaxPhaseIsometry.finrank_range_eq (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    {A : SchattenClass p H₁} (hfin : (A.op : H₁ →ₗ[ℂ] H₁).HasFiniteRange) :
    Module.finrank ℂ (LinearMap.range ((f A).op : H₂ →ₗ[ℂ] H₂)) =
      Module.finrank ℂ (LinearMap.range (A.op : H₁ →ₗ[ℂ] H₁)) := by
  have hfin_f : ((f A).op : H₂ →ₗ[ℂ] H₂).HasFiniteRange :=
    (hf.hasFiniteRange_iff hp0 hp1 hsurj A).mpr hfin
  rw [finrank_range_eq_iff_max_orthRankOneSystem hp0 hfin_f]
  simp_rw [exists_orthRankOneSystem_map_iff hf hp0 hp1 hsurj A]
  exact (finrank_range_eq_iff_max_orthRankOneSystem hp0 hfin _).mp rfl

/-- **Lemma 2.5 (left support dimension invariance)** (`lem:finite-rank-recognition`): for
$0 < p < 1$, a surjective max-phase isometry preserves $\mathrm{finrank}_{\mathbb{C}}(\ell(A))$
for every finite-rank operator $A \in \mathcal{S}_p(H_1)$. -/
theorem IsMaxPhaseIsometry.finrank_leftSupport_eq (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    {A : SchattenClass p H₁} (hfin : (A.op : H₁ →ₗ[ℂ] H₁).HasFiniteRange) :
    Module.finrank ℂ (leftSupport (f A)) = Module.finrank ℂ (leftSupport A) := by
  have hfin_f : ((f A).op : H₂ →ₗ[ℂ] H₂).HasFiniteRange :=
    (hf.hasFiniteRange_iff hp0 hp1 hsurj A).mpr hfin
  rw [finrank_leftSupport_eq_finrank_range hfin_f, finrank_leftSupport_eq_finrank_range hfin,
    hf.finrank_range_eq hp0 hp1 hsurj hfin]

/-- **Lemma 2.5 (right support dimension invariance)** (`lem:finite-rank-recognition`): for
$0 < p < 1$, a surjective max-phase isometry preserves $\mathrm{finrank}_{\mathbb{C}}(r(A))$
for every finite-rank operator $A \in \mathcal{S}_p(H_1)$. -/
theorem IsMaxPhaseIsometry.finrank_rightSupport_eq (hf : IsMaxPhaseIsometry p f)
    (hp0 : 0 < p) (hp1 : p < 1) (hsurj : Function.Surjective f)
    {A : SchattenClass p H₁} (hfin : (A.op : H₁ →ₗ[ℂ] H₁).HasFiniteRange) :
    Module.finrank ℂ (rightSupport (f A)) = Module.finrank ℂ (rightSupport A) := by
  have hfin_f : ((f A).op : H₂ →ₗ[ℂ] H₂).HasFiniteRange :=
    (hf.hasFiniteRange_iff hp0 hp1 hsurj A).mpr hfin
  rw [finrank_rightSupport_eq_finrank_range hfin_f, finrank_rightSupport_eq_finrank_range hfin,
    hf.finrank_range_eq hp0 hp1 hsurj hfin]

end IsometryFiniteRank

end FiniteRankRecognition

end Papers.arxiv_2610_13271
