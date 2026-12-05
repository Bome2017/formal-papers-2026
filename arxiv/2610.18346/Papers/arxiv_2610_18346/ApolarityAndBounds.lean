module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.BertiniPencil
public import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
public import PaperLib.RingTheory.MvPolynomial.Apolarity

import PaperLib.RingTheory.Regular.Permutability
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Apolarity Lemma, `e`-Computability, and Complete-Intersection Lower Bounds

Sections 2 and 3.1–3.2 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`): apolar projective
point sets, the Apolarity Lemma, `e`-computability cardinality lower bounds, colon ideals of
homogeneous regular sequences, reducedness of projective prefix schemes, and Waring rank lower
bounds when a complete-intersection generator is non-reduced.

## Main declarations

* `Papers.«arxiv-2610.18346».not_squarefree_iff_exists_isHomogeneous_sq_mul`,
  `Papers.«arxiv-2610.18346».IsApolarSet`, `Papers.«arxiv-2610.18346».isApolarSet_def`,
  `Papers.«arxiv-2610.18346».isApolarSet_iff`,
  `Papers.«arxiv-2610.18346».projPointIdeal_eq_homogEvalIdeal`,
  `Papers.«arxiv-2610.18346».projPointsIdeal_finset_eq_iInf_homogEvalIdeal`,
  `Papers.«arxiv-2610.18346».projPointsIdeal_eq_iInf_homogEvalIdeal_of_fin`,
  `Papers.«arxiv-2610.18346».apolarity_lemma_finset`,
  `Papers.«arxiv-2610.18346».card_ge_sum_hilbertFun_of_e_computable`.
* `Papers.«arxiv-2610.18346».colon_ofList_eq_self_of_cons_isRegular`,
  `Papers.«arxiv-2610.18346».colon_sup_span_mul_of_isRegular`,
  `Papers.«arxiv-2610.18346».prefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».prefixHomogIdeal_def`,
  `Papers.«arxiv-2610.18346».toIdeal_prefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».omitGeneratorIdeal`,
  `Papers.«arxiv-2610.18346».omitGeneratorIdeal_def`,
  `Papers.«arxiv-2610.18346».isHomogeneous_omitGeneratorIdeal`,
  `Papers.«arxiv-2610.18346».ofList_eq_omitGeneratorIdeal_sup_span`,
  `Papers.«arxiv-2610.18346».isSaturated_prefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».isReduced_proj_prefixHomogIdeal_iff_isRadical`,
  `Papers.«arxiv-2610.18346».isReduced_proj_prefixHomogIdeal_zero`,
  `Papers.«arxiv-2610.18346».isReduced_proj_prefixHomogIdeal_one_of_squarefree`,
  `Papers.«arxiv-2610.18346».squarefree_of_lt_of_isReduced_proj`.
* `Papers.«arxiv-2610.18346».waringRank_ge_prod_succAbove_of_not_squarefree`,
  `Papers.«arxiv-2610.18346».waringRank_ge_prod_div_of_not_squarefree`,
  `Papers.«arxiv-2610.18346».waringRank_ge_prod_div_of_exists_not_squarefree`,
  `Papers.«arxiv-2610.18346».isLeast_not_squarefree_of_isReduced_prefix`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Sections 2–3:
  * `\label{Sec:Background}`: `IsApolarSet` (line 174); `\label{Lemma:Apolarity}` —
    `apolarity_lemma_finset`, `projPointIdeal_eq_homogEvalIdeal`,
    `projPointsIdeal_finset_eq_iInf_homogEvalIdeal`,
    `projPointsIdeal_eq_iInf_homogEvalIdeal_of_fin`; `\label{Thm:Ecomputability}` —
    `card_ge_sum_hilbertFun_of_e_computable`.
  * `\label{Sec:ComputationofWRCI}`: `\label{Lemma:ColonRegularSequence}` —
    `colon_sup_span_mul_of_isRegular`, `colon_ofList_eq_self_of_cons_isRegular`;
    `\label{Theorem:Rank CI non reduced}` — `waringRank_ge_prod_succAbove_of_not_squarefree`,
    `waringRank_ge_prod_div_of_not_squarefree`, `waringRank_ge_prod_div_of_exists_not_squarefree`,
    `isLeast_not_squarefree_of_isReduced_prefix`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial Finset RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Squarefree homogeneous forms and apolar projective point sets -/

section SquarefreeAndApolarSet

/-- Over a field `K`, a homogeneous polynomial `f` in `K[X_0, ..., X_n]` fails to be squarefree iff
`f = h ^ 2 * g` for some homogeneous polynomial `h` of degree `dh ≥ 1` and some polynomial `g`. -/
theorem not_squarefree_iff_exists_isHomogeneous_sq_mul {K : Type*} [Field K] {n a : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous a) :
    ¬ Squarefree f ↔ ∃ (dh : ℕ) (h g : MvPolynomial (Fin (n + 1)) K),
      h.IsHomogeneous dh ∧ 1 ≤ dh ∧ f = h ^ 2 * g := by
  refine ⟨fun hnsq ↦ ?_, ?_⟩
  · by_cases hf0 : f = 0
    · subst hf0; exact ⟨1, X 0, 0, isHomogeneous_X K 0, le_rfl, by simp⟩
    · rw [squarefree_iff_no_irreducibles hf0] at hnsq; push Not at hnsq
      obtain ⟨p, hp_irr, g, hfg⟩ := hnsq
      have hsq_ne : (p * p) * g ≠ 0 := hfg ▸ hf0
      have hpp_ne : p * p ≠ 0 := left_ne_zero_of_mul hsq_ne
      have hp_ne : p ≠ 0 := left_ne_zero_of_mul hpp_ne
      have hg_ne : g ≠ 0 := right_ne_zero_of_mul hsq_ne
      have hp_hom := MvPolynomial.IsHomogeneous.of_mul_left
        (MvPolynomial.IsHomogeneous.of_mul_left (hfg ▸ hf) hg_ne) hp_ne
      have hdeg_pos : 1 ≤ p.totalDegree := by
        by_contra h0
        have hp_c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
        have hc_ne : p.coeff 0 ≠ 0 := fun hc0 ↦ hp_ne (by rw [hp_c, hc0, map_zero])
        exact hp_irr.not_isUnit (hp_c ▸ (IsUnit.mk0 _ hc_ne).map C)
      exact ⟨p.totalDegree, p, g, hp_hom, hdeg_pos, by rwa [sq]⟩
  · rintro ⟨dh, h, g, hh, hdh, rfl⟩ hsq
    obtain ⟨b, hb⟩ := (hsq h ⟨g, by rw [sq]⟩).exists_right_inv
    have h0 := congrArg constantCoeff hb
    rw [map_mul, hh.constantCoeff_eq_zero (by omega), zero_mul, map_one] at h0
    exact zero_ne_one h0

/-- A finite set `X` of projective points in `ℙⁿ(K)` is an *apolar set* of `F` if `I(X) ≤ F^⊥`. -/
def IsApolarSet {K : Type*} [Field K] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K)
    (X : Finset (Projectivization K (Fin (n + 1) → K))) : Prop :=
  (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal ≤ apolarAnnihilator F

/-- Definitional expansion of `IsApolarSet`. -/
theorem isApolarSet_def {K : Type*} [Field K] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K)
    (X : Finset (Projectivization K (Fin (n + 1) → K))) :
    IsApolarSet F X = ((projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal ≤
      apolarAnnihilator F) := rfl

@[simp, grind =]
theorem isApolarSet_iff {K : Type*} [Field K] {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K}
    {X : Finset (Projectivization K (Fin (n + 1) → K))} :
    IsApolarSet F X ↔ (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal ≤
      apolarAnnihilator F := Iff.rfl

end SquarefreeAndApolarSet

/-! ### 2. Projective point ideal bridge, Apolarity Lemma, and `e`-computability -/

section BackgroundApolarity

variable {K : Type*} [Field K] {n : ℕ}

/-- `projPointIdeal P` coincides with `homogEvalIdeal P.rep`. -/
theorem projPointIdeal_eq_homogEvalIdeal (P : Projectivization K (Fin (n + 1) → K)) :
    projPointIdeal P = homogEvalIdeal P.rep := by
  ext g; simp only [HomogeneousIdeal.mem_iff, mem_projPointIdeal_iff, mem_homogEvalIdeal_iff]

/-- For finite `X ⊆ ℙⁿ(K)`, `(projPointsIdeal X).toIdeal = ⨅ P : X, (homogEvalIdeal P.1.rep)`. -/
theorem projPointsIdeal_finset_eq_iInf_homogEvalIdeal
    (X : Finset (Projectivization K (Fin (n + 1) → K))) :
    (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal =
      ⨅ P : X, (homogEvalIdeal P.1.rep).toIdeal := by
  ext g; simp only [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff, Finset.mem_coe,
    Ideal.mem_iInf, projPointIdeal_eq_homogEvalIdeal, Subtype.forall]

/-- Two distinct projective points in `ℙⁿ(K)` do not have proportional representatives. -/
theorem rep_not_smul_of_ne {P Q : Projectivization K (Fin (n + 1) → K)} (hne : P ≠ Q) :
    ¬ ∃ c : K, P.rep = c • Q.rep := fun ⟨c, hc⟩ ↦
  hne (by rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨c, hc.symm⟩)

/-- For `r` nonzero pairwise non-proportional vectors `v : Fin r → (Fin (n + 1) → K)` with
projective image `X`, `X.card = r` and `I(X) = ⨅ i, (homogEvalIdeal (v i)).toIdeal`. -/
theorem projPointsIdeal_eq_iInf_homogEvalIdeal_of_fin {r : ℕ}
    {v : Fin r → (Fin (n + 1) → K)} (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j)
    {X : Finset (Projectivization K (Fin (n + 1) → K))}
    (hX : (X : Set (Projectivization K (Fin (n + 1) → K))) =
      Set.range fun i ↦ Projectivization.mk K (v i) (hv i)) :
    X.card = r ∧ (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal =
      ⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal := by
  classical
  let π : Fin r → Projectivization K (Fin (n + 1) → K) := fun i ↦ Projectivization.mk K (v i) (hv i)
  have hπ_inj : Function.Injective π := fun i j hij ↦ by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (v i) (v j) (hv i) (hv j)).mp hij
    exact hsep i j hne ⟨c, hc.symm⟩
  have hX_eq : X = Finset.univ.image π := Finset.coe_injective (by simpa [π] using hX)
  refine ⟨by rw [hX_eq, Finset.card_image_of_injective _ hπ_inj, Finset.card_fin], ?_⟩
  choose u hu using fun i ↦ Projectivization.exists_smul_eq_mk_rep K (v i) (hv i)
  have hideal_eq : ∀ i : Fin r, homogEvalIdeal (π i).rep = homogEvalIdeal (v i) := fun i ↦ by
    rw [← hu i, Units.smul_def, homogEvalIdeal_smul (v i) (u i).ne_zero]
  rw [projPointsIdeal_finset_eq_iInf_homogEvalIdeal]
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun P ↦ ?_)
  · have hmem : π i ∈ X := by rw [hX_eq]; exact Finset.mem_image_of_mem π (Finset.mem_univ i)
    exact (iInf_le (fun Q : X ↦ (homogEvalIdeal Q.1.rep).toIdeal) ⟨π i, hmem⟩).trans_eq
      (congrArg HomogeneousIdeal.toIdeal (hideal_eq i))
  · obtain ⟨i, hi⟩ : ∃ i, π i = P.1 := by
      have hP : P.1 ∈ (X : Set _) := P.2; rwa [hX, Set.mem_range] at hP
    exact (iInf_le (fun j : Fin r ↦ (homogEvalIdeal (v j)).toIdeal) i).trans_eq
      (by rw [← hideal_eq i, hi])

/-- **The Apolarity Lemma**: over a characteristic-zero field `K`, `IsApolarSet F X` holds for a
degree-`d` homogeneous polynomial `F` iff `F` is a `K`-linear combination of `linearForm P.rep ^ d`
for `P ∈ X`. -/
theorem apolarity_lemma_finset [CharZero K] {F : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (X : Finset (Projectivization K (Fin (n + 1) → K))) :
    IsApolarSet F X ↔ ∃ α : X → K, F = ∑ P : X, C (α P) * linearForm P.1.rep ^ d :=
  apolarity_lemma hF X

private lemma colon_projPointsIdeal_eq_filter
    (X : Finset (Projectivization K (Fin (n + 1) → K)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    ∃ X₁ : Finset (Projectivization K (Fin (n + 1) → K)), X₁ ⊆ X ∧
      (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.colon
        (I : Set (MvPolynomial (Fin (n + 1)) K)) =
      (projPointsIdeal (X₁ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal := by
  classical
  let X₁ := X.filter fun P ↦ ¬ I ≤ (projPointIdeal P).toIdeal
  refine ⟨X₁, Finset.filter_subset _ _, ?_⟩
  ext x; simp only [Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul, HomogeneousIdeal.mem_iff,
    mem_projPointsIdeal_iff, Finset.mem_filter, X₁]
  refine ⟨fun hx P ⟨hPX, hnot_le⟩ ↦ ?_, fun hx y hyI P hPX ↦ ?_⟩
  · obtain ⟨y, hyI, hyP⟩ : ∃ y ∈ I, y ∉ (projPointIdeal P).toIdeal := by
      by_contra! hall; exact hnot_le hall
    exact ((isPrime_projPointIdeal P).mul_mem_iff_mem_or_mem.mp (hx y hyI P hPX)).resolve_right hyP
  · by_cases hle : I ≤ (projPointIdeal P).toIdeal
    · exact Ideal.mul_mem_left _ x (hle hyI)
    · exact Ideal.mul_mem_right y _ (hx P ⟨hPX, hle⟩)

private lemma telescoping_sum_hilbertFun_sup_span {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    {t : MvPolynomial (Fin (n + 1)) K} {e : ℕ} (ht : t.IsHomogeneous e)
    (hreg : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ J) t) (M : ℕ) :
    ∑ m ∈ range (M + e), hilbertFun K n (J ⊔ Ideal.span {t}) m =
      ∑ m ∈ Ico M (M + e), hilbertFun K n J m := by
  have h1 : ∑ m ∈ range (M + e), hilbertFun K n J m =
      ∑ m ∈ range e, hilbertFun K n J m + ∑ m ∈ range M, hilbertFun K n J (m + e) := by
    rw [add_comm M e, sum_range_add]
    exact congrArg (_ + ·) (sum_congr rfl fun m _ ↦ by rw [add_comm e m])
  have h2 : ∑ m ∈ range (M + e), hilbertFun K n (J ⊔ Ideal.span {t}) m =
      ∑ m ∈ range e, hilbertFun K n J m +
        ∑ m ∈ range M, hilbertFun K n (J ⊔ Ideal.span {t}) (m + e) := by
    rw [add_comm M e, sum_range_add]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun m hm ↦ hilbertFun_sup_span_singleton_of_lt hJ ht (Finset.mem_range.mp hm))
      (sum_congr rfl fun m _ ↦ by rw [add_comm e m])
  have h3 : ∑ m ∈ range M, hilbertFun K n (J ⊔ Ideal.span {t}) (m + e) +
      ∑ m ∈ range M, hilbertFun K n J m = ∑ m ∈ range M, hilbertFun K n J (m + e) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ hilbertFun_sup_span_singleton_add hJ ht hreg m
  have h4 := (sum_range_add_sum_Ico (hilbertFun K n J) (Nat.le_add_right M e)).symm
  omega

private lemma hilbertFun_projPointsIdeal_eq_card_of_ge
    (X : Finset (Projectivization K (Fin (n + 1) → K))) {m : ℕ} (hm : X.card ≤ m + 1) :
    hilbertFun K n
      (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal m = X.card := by
  let e : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let v : Fin X.card → (Fin (n + 1) → K) := fun i ↦ (e i).1.rep
  have hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j := fun i j hij ↦
    rep_not_smul_of_ne fun heq ↦ hij (e.injective (Subtype.ext heq))
  rw [projPointsIdeal_finset_eq_iInf_homogEvalIdeal, (Equiv.iInf_congr e (fun _ ↦ rfl)).symm]
  exact hilbertFun_iInf_homogEvalIdeal_eq_of_ge (fun i ↦ (e i).1.rep_ne_zero) hsep hm

/-- **Apolar cardinality bound via `e`-computability**: for a finite apolar set `X ⊆ ℙⁿ(K)` of `F`,
an ideal `I`, and a homogeneous element `t` of degree `e > 0` regular modulo `I(X) : I`, for all
sufficiently large `s : ℕ`,
`(1 / e) * ∑_{i=0}^s HF((F^⊥ : I) + (t), i) ≤ (1 / e) * ∑_{i=0}^s HF((I(X) : I) + (t), i) ≤ |X|`. -/
theorem card_ge_sum_hilbertFun_of_e_computable {F : MvPolynomial (Fin (n + 1)) K}
    {X : Finset (Projectivization K (Fin (n + 1) → K))} (hX : IsApolarSet F X)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {e : ℕ} (he : 0 < e)
    {t : MvPolynomial (Fin (n + 1)) K} (ht_hom : t.IsHomogeneous e)
    (ht_reg : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸
      ((projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.colon
        (I : Set (MvPolynomial (Fin (n + 1)) K)))) t) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ((1 : ℚ) / e) * ∑ i ∈ range (s + 1), (hilbertFun K n
          (((apolarAnnihilator F).colon (I : Set (MvPolynomial (Fin (n + 1)) K))) ⊔
            Ideal.span {t}) i : ℚ) ≤
        ((1 : ℚ) / e) * ∑ i ∈ range (s + 1), (hilbertFun K n
          (((projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.colon
            (I : Set (MvPolynomial (Fin (n + 1)) K))) ⊔ Ideal.span {t}) i : ℚ) ∧
      ((1 : ℚ) / e) * ∑ i ∈ range (s + 1), (hilbertFun K n
          (((projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.colon
            (I : Set (MvPolynomial (Fin (n + 1)) K))) ⊔ Ideal.span {t}) i : ℚ) ≤ (X.card : ℚ) := by
  obtain ⟨X₁, hX₁_sub, hcol⟩ := colon_projPointsIdeal_eq_filter X I
  let IXcol := (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.colon
    (I : Set (MvPolynomial (Fin (n + 1)) K))
  let IX₁ := (projPointsIdeal (X₁ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
  have ht_reg₁ : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ IX₁) t := by
    dsimp only [IX₁]; rwa [hcol] at ht_reg
  refine ⟨X.card + e, fun s hs ↦ ?_⟩
  have hsup_le : IXcol ⊔ Ideal.span {t} ≤
      ((apolarAnnihilator F).colon (I : Set (MvPolynomial (Fin (n + 1)) K))) ⊔ Ideal.span {t} :=
    sup_le_sup_right (Submodule.colon_mono hX (Set.Subset.refl _)) (Ideal.span {t})
  have hsum_nat_le := Finset.sum_le_sum fun i (_ : i ∈ range (s + 1)) ↦ hilbertFun_anti hsup_le i
  refine ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_nat_le)
    (div_nonneg zero_le_one (Nat.cast_nonneg e)), ?_⟩
  let M : ℕ := s + 1 - e
  have hMe : M + e = s + 1 := by omega
  have hsum_eq : ∑ i ∈ range (s + 1), hilbertFun K n (IXcol ⊔ Ideal.span {t}) i = e * X₁.card := by
    dsimp only [IXcol]; rw [hcol, ← hMe,
      telescoping_sum_hilbertFun_sup_span (projPointsIdeal _).isHomogeneous ht_hom ht_reg₁ M]
    have hcard_le_M : X₁.card ≤ M := (Finset.card_le_card hX₁_sub).trans (by omega)
    have hconst : ∀ i ∈ Ico M (M + e), hilbertFun K n IX₁ i = X₁.card := fun i hi ↦
      hilbertFun_projPointsIdeal_eq_card_of_ge X₁ (by have := (Finset.mem_Ico.mp hi).1; omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
      smul_eq_mul]
  have hcast_sum : (∑ i ∈ range (s + 1), (hilbertFun K n (IXcol ⊔ Ideal.span {t}) i : ℚ)) =
      (e : ℚ) * (X₁.card : ℚ) := by exact_mod_cast hsum_eq
  change ((1 : ℚ) / e) * ∑ i ∈ range (s + 1), (hilbertFun K n (IXcol ⊔ Ideal.span {t}) i : ℚ) ≤ _
  rw [hcast_sum, div_mul_eq_mul_div, one_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  exact_mod_cast Finset.card_le_card hX₁_sub

end BackgroundApolarity

/-! ### 3. Regular-sequence colon identity and prefix / omitted-generator ideals -/

section ColonAndPrefixIdeals

variable {K : Type*} [Field K] {n : ℕ}

/-- If `h :: List.ofFn f` is a homogeneous regular sequence in `K[X_0, ..., X_n]`, then
`(Ideal.ofList (List.ofFn f)).colon {h} = Ideal.ofList (List.ofFn f)`. -/
theorem colon_ofList_eq_self_of_cons_isRegular {m dh : ℕ}
    {h : MvPolynomial (Fin (n + 1)) K} (hh : h.IsHomogeneous dh)
    {f : Fin m → MvPolynomial (Fin (n + 1)) K} {af : Fin m → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (af i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (h :: List.ofFn f)) :
    (Ideal.ofList (List.ofFn f)).colon {h} = Ideal.ofList (List.ofFn f) := by
  let fAll : Fin (m + 1) → MvPolynomial (Fin (n + 1)) K := Fin.cons h f
  let aAll : Fin (m + 1) → ℕ := Fin.cons dh af
  have hofFn : List.ofFn fAll = h :: List.ofFn f := List.ofFn_succ
  have hhomAll : ∀ i : Fin (m + 1), (fAll i).IsHomogeneous (aAll i) := Fin.cases hh hf
  have hpos := pos_deg_of_isRegular_mvPolynomial (hofFn ▸ hreg) hhomAll
  have hperm : (h :: List.ofFn f).Perm (List.ofFn f ++ [h]) := by
    simpa using (List.perm_append_comm (l₁ := [h]) (l₂ := List.ofFn f))
  have hreg_app := hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hperm
    fun r hr ↦ by
      rw [← hofFn] at hr; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨aAll i, (hpos i).2, hhomAll i⟩
  have hw := hreg_app.toIsWeaklyRegular
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    Ideal.smul_eq_mul, Ideal.mul_top] at hw
  exact (isSMulRegular_quotient_iff_colon_eq _ h).mp hw.2

/-- **Colon identity for homogeneous regular sequences**: if `h :: List.ofFn f` is a homogeneous
regular sequence and `J := Ideal.ofList (List.ofFn f)`, then for any polynomial `a`,
`(J ⊔ Ideal.span {h * a}).colon {h} = J.colon {h} ⊔ Ideal.span {a}`. -/
theorem colon_sup_span_mul_of_isRegular {m dh : ℕ}
    {h : MvPolynomial (Fin (n + 1)) K} (hh : h.IsHomogeneous dh)
    {f : Fin m → MvPolynomial (Fin (n + 1)) K} {af : Fin m → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (af i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (h :: List.ofFn f))
    (a : MvPolynomial (Fin (n + 1)) K) :
    (Ideal.ofList (List.ofFn f) ⊔ Ideal.span {h * a}).colon {h} =
      (Ideal.ofList (List.ofFn f)).colon {h} ⊔ Ideal.span {a} := by
  let J := Ideal.ofList (List.ofFn f)
  have hcolJ : J.colon {h} = J := colon_ofList_eq_self_of_cons_isRegular hh hf hreg
  have hreg_h : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ J) h :=
    (isSMulRegular_quotient_iff_colon_eq J h).mpr hcolJ
  refine le_antisymm (fun g hg ↦ ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hg
    obtain ⟨b', hb', v, hv, hbv⟩ := Submodule.mem_sup.mp hg
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp hv
    have heq : h • (g - a * a') = b' := by
      rw [smul_eq_mul]
      calc h * (g - a * a') = g * h - h * a * a' := by ring
        _ = b' := by rw [← hbv]; ring
    have hmemJ := (isSMulRegular_quotient_iff_mem_of_smul_mem J h).mp hreg_h _ (heq ▸ hb')
    rw [hcolJ]
    exact (show g = (g - a * a') + a * a' by ring) ▸ add_mem (Ideal.mem_sup_left hmemJ)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a', rfl⟩))
  · exact Submodule.colon_mono le_sup_left (Set.Subset.refl _)
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm a h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self (h * a))

/-- The homogeneous ideal generated by the prefix `f_0, ..., f_{k-1}` of a homogeneous tuple `f`. -/
noncomputable def prefixHomogIdeal (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i)) (k : Fin (n + 1)) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
  ⟨Ideal.ofList (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩),
    Ideal.homogeneous_span _ _ fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a ⟨i.1, lt_trans i.2 k.2⟩, hf _⟩⟩

/-- Definitional expansion of `prefixHomogIdeal`. -/
theorem prefixHomogIdeal_def (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i)) (k : Fin (n + 1)) :
    prefixHomogIdeal f hf k = ⟨Ideal.ofList (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩),
      Ideal.homogeneous_span _ _ fun r hr ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a ⟨i.1, lt_trans i.2 k.2⟩, hf _⟩⟩ := rfl

@[simp, grind =]
theorem toIdeal_prefixHomogIdeal (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i)) (k : Fin (n + 1)) :
    (prefixHomogIdeal f hf k).toIdeal =
      Ideal.ofList (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩) := rfl

/-- The codimension-`n` ideal `(f_0, ..., f_{k-1}, f_{k+1}, ..., f_n)` omitting `f_k`. -/
noncomputable def omitGeneratorIdeal {R : Type*} [CommSemiring R]
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) (k : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.ofList (List.ofFn fun j : Fin n ↦ f (k.succAbove j))

/-- Definitional expansion of `omitGeneratorIdeal`. -/
theorem omitGeneratorIdeal_def {R : Type*} [CommSemiring R]
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) (k : Fin (n + 1)) :
    omitGeneratorIdeal f k = Ideal.ofList (List.ofFn fun j : Fin n ↦ f (k.succAbove j)) := rfl

/-- `omitGeneratorIdeal f k` is homogeneous whenever each `f i` is homogeneous. -/
theorem isHomogeneous_omitGeneratorIdeal {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K}
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i)) (k : Fin (n + 1)) :
    (omitGeneratorIdeal f k).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
  Ideal.homogeneous_span _ _ fun r hr ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a (k.succAbove j), hf _⟩

private lemma perm_ofFn_succAbove_append (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    (k : Fin (n + 1)) :
    (List.ofFn f).Perm (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) := by
  have hfin : (List.finRange (n + 1)).Perm ((List.finRange n).map k.succAbove ++ [k]) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange (n + 1)) ?_).mpr fun i ↦ ?_
    · rw [List.nodup_append]
      refine ⟨(List.nodup_finRange n).map k.succAbove_right_injective, List.nodup_singleton k,
        fun x hx y hy ↦ ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy]
      exact Fin.succAbove_ne k j
    · simp only [List.mem_finRange, List.mem_append, List.mem_map, List.mem_singleton, true_iff]
      exact Fin.succAboveCases k (Or.inr rfl) (fun j ↦ Or.inl ⟨j, trivial, rfl⟩) i
  rw [List.ofFn_eq_map, List.ofFn_eq_map]; simpa [List.map_map, Function.comp_def] using hfin.map f

/-- Decomposition `Ideal.ofList (List.ofFn f) = omitGeneratorIdeal f k ⊔ Ideal.span {f k}`. -/
theorem ofList_eq_omitGeneratorIdeal_sup_span
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (k : Fin (n + 1)) :
    Ideal.ofList (List.ofFn f) = omitGeneratorIdeal f k ⊔ Ideal.span {f k} := by
  rw [Ideal.ofList_eq_of_perm (perm_ofFn_succAbove_append f k), Ideal.ofList_append,
    Ideal.ofList_singleton, omitGeneratorIdeal_def]

private lemma prefix_append_fk_sublist (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    (k : Fin (n + 1)) :
    List.Sublist (List.ofFn (fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩) ++ [f k])
      (List.ofFn f) := by
  have htake : List.ofFn (fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩) ++ [f k] =
      (List.ofFn f).take (k.1 + 1) := by
    apply List.ext_getElem (by simp; omega); intro i hi₁ _
    rw [List.getElem_take, List.getElem_ofFn]
    by_cases hik : i < k.1
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
    · have hieq : i = k.1 := by simp at hi₁; omega
      subst hieq; rw [List.getElem_append_right (by simp)]; simp
  exact htake ▸ List.take_sublist _ _

/-- For a homogeneous regular sequence `f`, the prefix ideal `(f_0, ..., f_{k-1})` is saturated. -/
theorem isSaturated_prefixHomogIdeal {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K}
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) (k : Fin (n + 1)) :
    (prefixHomogIdeal f hf k).IsSaturated := by
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hf
  exact isSaturated_of_isRegular_snoc rfl (hf k) (hpos k).2
    (hreg.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (prefix_append_fk_sublist f k) fun r hr ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a i, (hpos i).2, hf i⟩)

/-- `V(f_0, ..., f_{k-1}) ⊆ ℙⁿ` is reduced iff `(f_0, ..., f_{k-1})` is radical. -/
theorem isReduced_proj_prefixHomogIdeal_iff_isRadical
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) (k : Fin (n + 1)) :
    AlgebraicGeometry.IsReduced
        (AlgebraicGeometry.Proj (prefixHomogIdeal f hf k).quotientGrading) ↔
      (prefixHomogIdeal f hf k).toIdeal.IsRadical :=
  isReduced_proj_iff_isRadical_of_isSaturated (isSaturated_prefixHomogIdeal hf hreg k)

/-- At `k = 0`, the empty prefix subscheme `V(∅) = ℙⁿ` is always reduced. -/
theorem isReduced_proj_prefixHomogIdeal_zero
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) :
    AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Proj (prefixHomogIdeal f hf 0).quotientGrading) := by
  rw [isReduced_proj_prefixHomogIdeal_iff_isRadical hf hreg 0, toIdeal_prefixHomogIdeal]
  have hbot : Ideal.ofList (List.ofFn fun i : Fin (0 : Fin (n + 1)).1 ↦
      f ⟨i.1, lt_trans i.2 (0 : Fin (n + 1)).2⟩) = ⊥ := by simp
  rw [hbot]
  exact fun x ⟨m, hxm⟩ ↦ Ideal.mem_bot.mpr (eq_zero_of_pow_eq_zero (Ideal.mem_bot.mp hxm))

/-- At `k = 1` (`1 ≤ n`), if `f 0` is squarefree, then `V(f_0) ⊆ ℙⁿ` is reduced. -/
theorem isReduced_proj_prefixHomogIdeal_one_of_squarefree (hn : 1 ≤ n)
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hsq : Squarefree (f 0)) :
    AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Proj (prefixHomogIdeal f hf ⟨1, by omega⟩).quotientGrading) := by
  rw [isReduced_proj_prefixHomogIdeal_iff_isRadical hf hreg ⟨1, by omega⟩, toIdeal_prefixHomogIdeal]
  have hspan : Ideal.ofList (List.ofFn fun i : Fin 1 ↦ f ⟨i.1, by omega⟩) = Ideal.span {f 0} := by
    simp [List.ofFn_succ]
  exact hspan ▸ isRadical_iff_span_singleton.mp hsq.isRadical

/-- If `V(f_0, ..., f_{k-1}) ⊆ ℙⁿ` is reduced, then every `f i` with `i < k` is squarefree. -/
theorem squarefree_of_lt_of_isReduced_proj
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) {k : Fin (n + 1)}
    (hred : AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Proj (prefixHomogIdeal f hf k).quotientGrading))
    {i : Fin (n + 1)} (hik : i < k) : Squarefree (f i) := by
  by_contra hnsq
  have hex := (not_squarefree_iff_exists_isHomogeneous_sq_mul (hf i)).mp hnsq
  have hrad := (isReduced_proj_prefixHomogIdeal_iff_isRadical hf hreg k).mp hred
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hf
  have hsub := (List.sublist_append_left _ [f k]).trans (prefix_append_fk_sublist f k)
  have hreg_pre := hreg.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hsub
    fun r hr ↦ by obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a m, (hpos m).2, hf m⟩
  exact not_exists_sq_mul_of_isRadical_completeIntersection hreg_pre
    (a := fun m : Fin k.1 ↦ a ⟨m.1, lt_trans m.2 k.2⟩)
    (fun m ↦ hf ⟨m.1, lt_trans m.2 k.2⟩) hrad ⟨i.1, hik⟩ hex

end ColonAndPrefixIdeals

/-! ### 4. Complete-intersection Waring rank lower bound when a generator is non-reduced -/

section LowerBoundNonReduced

variable {K : Type*} [Field K] {n : ℕ}

private lemma isRegular_h_cons_omit {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K}
    {a : Fin (n + 1) → ℕ} (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    {k : Fin (n + 1)} {dh : ℕ} {h g : MvPolynomial (Fin (n + 1)) K}
    (hh : h.IsHomogeneous dh) (hdh : 1 ≤ dh) (hfk : f k = h ^ 2 * g) :
    IsRegular (MvPolynomial (Fin (n + 1)) K)
      (h :: List.ofFn (fun j : Fin n ↦ f (k.succAbove j))) := by
  let T := MvPolynomial (Fin (n + 1)) K
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) K
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hf
  have hreg_perm : IsRegular T (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) :=
    hreg.of_perm_of_gradedRing 𝒜 (perm_ofFn_succAbove_append f k) fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a i, (hpos i).2, hf i⟩
  have hw : IsWeaklyRegular T (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [h * (h * g)]) := by
    have hw0 := hreg_perm.toIsWeaklyRegular; rwa [hfk, sq, mul_assoc] at hw0
  have hpos_app : ∀ r ∈ List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [h],
      ∃ d ≥ 1, r ∈ 𝒜 d := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a (k.succAbove j), (hpos _).2, hf _⟩
    · rcases List.mem_singleton.mp hr with rfl; exact ⟨dh, hdh, hh⟩
  have hreg_app : IsRegular T (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [h]) :=
    (isRegular_iff_isWeaklyRegular_of_gradedRing 𝒜 hpos_app).mpr
      (((isWeaklyRegular_append_mul_singleton_iff T _ h (h * g)).mp hw).1)
  have hperm2 : (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [h]).Perm
      (h :: List.ofFn (fun j : Fin n ↦ f (k.succAbove j))) := by simp
  exact hreg_app.of_perm_of_gradedRing 𝒜 hperm2 hpos_app

private lemma card_ge_prod_succAbove_of_not_squarefree {F : MvPolynomial (Fin (n + 1)) K}
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hFperp : apolarAnnihilator F = Ideal.ofList (List.ofFn f))
    {k : Fin (n + 1)} (hnsq : ¬ Squarefree (f k))
    {X : Finset (Projectivization K (Fin (n + 1) → K))} (hX : IsApolarSet F X) :
    ∏ j : Fin n, a (k.succAbove j) ≤ X.card := by
  obtain ⟨dh, h, g, hh, hdh, hfk⟩ :=
    (not_squarefree_iff_exists_isHomogeneous_sq_mul (hf k)).mp hnsq
  let IX := (projPointsIdeal (X : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
  have hh_reg : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸
      (IX.colon (Ideal.span {h} : Set (MvPolynomial (Fin (n + 1)) K)))) h := by
    rw [Ideal.colon_span, isSMulRegular_quotient_iff_mem_of_smul_mem]; intro g₁ hg₁
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hg₁ ⊢
    exact isRadical_projPointsIdeal _ ⟨2,
      (show (g₁ * h) ^ 2 = g₁ * (h * g₁ * h) by ring) ▸ IX.mul_mem_left g₁ hg₁⟩
  obtain ⟨s₀, hs₀⟩ := card_ge_sum_hilbertFun_of_e_computable hX (Ideal.span {h})
    (by omega : 0 < dh) hh hh_reg
  have hcons_reg := isRegular_h_cons_omit hf hreg hh hdh hfk
  have htilde : ((apolarAnnihilator F).colon
      (Ideal.span {h} : Set (MvPolynomial (Fin (n + 1)) K))) ⊔ Ideal.span {h} =
      omitGeneratorIdeal f k ⊔ Ideal.span {h} := by
    rw [hFperp, Ideal.colon_span, ofList_eq_omitGeneratorIdeal_sup_span f k,
      show f k = h * (h * g) by rw [hfk, sq, mul_assoc], omitGeneratorIdeal_def,
      colon_sup_span_mul_of_isRegular hh (fun j ↦ hf (k.succAbove j)) hcons_reg (h * g),
      colon_ofList_eq_self_of_cons_isRegular hh (fun j ↦ hf (k.succAbove j)) hcons_reg]
    refine le_antisymm
      (sup_le (sup_le le_sup_left ?_) le_sup_right) (sup_le_sup_right le_sup_left _)
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
  let s : ℕ := max s₀ ((∑ j : Fin n, a (k.succAbove j)) + dh)
  have hbound := (hs₀ s (le_max_left _ _)).1.trans (hs₀ s (le_max_left _ _)).2
  rw [htilde] at hbound
  let f' : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := Fin.cons h fun j ↦ f (k.succAbove j)
  let a' : Fin (n + 1) → ℕ := Fin.cons dh fun j ↦ a (k.succAbove j)
  have hofFn' : List.ofFn f' = h :: List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) := List.ofFn_succ
  have hideal' : Ideal.ofList (List.ofFn f') = omitGeneratorIdeal f k ⊔ Ideal.span {h} := by
    rw [hofFn', Ideal.ofList_cons, sup_comm, omitGeneratorIdeal_def]
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hf
  have hsum_a' : ∑ i : Fin (n + 1), a' i ≤ (s + 1) + n := by
    rw [Fin.sum_univ_succ]; simp only [a', Fin.cons_zero, Fin.cons_succ]
    have hs_ge : (∑ j : Fin n, a (k.succAbove j)) + dh ≤ s := le_max_right _ _; omega
  have hsum_hf := sum_hilbertFun_completeIntersection_artinian
    (hofFn' ▸ hcons_reg).toIsWeaklyRegular (Fin.cases hh fun j ↦ hf (k.succAbove j))
    (Fin.cases hdh fun j ↦ (hpos (k.succAbove j)).2) hsum_a'
  rw [hideal', Fin.prod_univ_succ] at hsum_hf
  simp only [a', Fin.cons_zero, Fin.cons_succ] at hsum_hf
  have hcast : (∑ i ∈ range (s + 1),
      (hilbertFun K n (omitGeneratorIdeal f k ⊔ Ideal.span {h}) i : ℚ)) =
      (dh : ℚ) * ((∏ j : Fin n, a (k.succAbove j) : ℕ) : ℚ) := by exact_mod_cast hsum_hf
  rw [hcast, div_mul_eq_mul_div, one_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hbound
  exact_mod_cast hbound

/-- **Complete-intersection Waring rank lower bound (omitted-product form)**: over a field `K` of
characteristic zero, if `F` is homogeneous of degree `d`, `F^⊥ = (f_0, ..., f_n)` is generated by a
homogeneous regular sequence of degrees `a`, and `f_k` is not squarefree, then
`∏ j : Fin n, a (k.succAbove j) ≤ waringRank F d`. -/
theorem waringRank_ge_prod_succAbove_of_not_squarefree [CharZero K]
    {F : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hF : F.IsHomogeneous d)
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hFperp : apolarAnnihilator F = Ideal.ofList (List.ofFn f)) {k : Fin (n + 1)}
    (hnsq : ¬ Squarefree (f k)) : ∏ j : Fin n, a (k.succAbove j) ≤ waringRank F d :=
  le_waringRank_of_forall_apolar hF fun _ hX ↦
    card_ge_prod_succAbove_of_not_squarefree hf hreg hFperp hnsq hX

/-- **Complete-intersection Waring rank lower bound (quotient form)**: under the same hypotheses,
`1 ≤ a k` and `(∏ i : Fin (n + 1), a i) / a k ≤ waringRank F d`. -/
theorem waringRank_ge_prod_div_of_not_squarefree [CharZero K]
    {F : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hF : F.IsHomogeneous d)
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hFperp : apolarAnnihilator F = Ideal.ofList (List.ofFn f)) {k : Fin (n + 1)}
    (hnsq : ¬ Squarefree (f k)) : 1 ≤ a k ∧ (∏ i : Fin (n + 1), a i) / a k ≤ waringRank F d := by
  have hak : 1 ≤ a k := (pos_deg_of_isRegular_mvPolynomial hreg hf k).2
  refine ⟨hak, ?_⟩; rw [Fin.prod_univ_succAbove a k, Nat.mul_div_right _ hak]
  exact waringRank_ge_prod_succAbove_of_not_squarefree hF hf hreg hFperp hnsq

/-- **Complete-intersection Waring rank lower bound at the least non-reduced generator**: when
`a_0 ≤ ... ≤ a_n` and `∃ i, ¬ Squarefree (f i)`, there is a unique least `k` with
`¬ Squarefree (f k)`, and `(∏ i, a i) / a k ≤ waringRank F d` maximizes `(∏ i, a i) / a j` over all
non-squarefree `f_j`. -/
theorem waringRank_ge_prod_div_of_exists_not_squarefree [CharZero K]
    {F : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hF : F.IsHomogeneous d)
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i)) (ha : Monotone a)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hFperp : apolarAnnihilator F = Ideal.ofList (List.ofFn f))
    (hex : ∃ i : Fin (n + 1), ¬ Squarefree (f i)) :
    ∃! k : Fin (n + 1), IsLeast {i : Fin (n + 1) | ¬ Squarefree (f i)} k ∧ 1 ≤ a k ∧
      (∏ i : Fin (n + 1), a i) / a k ≤ waringRank F d ∧ ∀ j : Fin (n + 1), ¬ Squarefree (f j) →
        (∏ i : Fin (n + 1), a i) / a j ≤ (∏ i : Fin (n + 1), a i) / a k := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ ¬ Squarefree (f i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : Fin (n + 1) := S.min' hS_ne
  have hk_mem : ¬ Squarefree (f k) := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hk_least : IsLeast {i : Fin (n + 1) | ¬ Squarefree (f i)} k :=
    ⟨hk_mem, fun j hj ↦ Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  obtain ⟨hak, hge⟩ := waringRank_ge_prod_div_of_not_squarefree hF hf hreg hFperp hk_mem
  exact ⟨k, ⟨hk_least, hak, hge, fun j hj ↦ Nat.div_le_div_left (ha (hk_least.2 hj)) hak⟩,
    fun _ hk' ↦ hk'.1.unique hk_least⟩

/-- If `¬ Squarefree (f k)` and `V(f_0, ..., f_{k-1}) ⊆ ℙⁿ` is reduced, then `k` is the smallest
index `i` with `¬ Squarefree (f i)`. -/
theorem isLeast_not_squarefree_of_isReduced_prefix
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (a i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) {k : Fin (n + 1)}
    (hnsq : ¬ Squarefree (f k))
    (hred : AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Proj (prefixHomogIdeal f hf k).quotientGrading)) :
    IsLeast {i : Fin (n + 1) | ¬ Squarefree (f i)} k :=
  ⟨hnsq, fun i hi ↦ le_of_not_gt fun (hik : i < k) ↦
    hi (squarefree_of_lt_of_isReduced_proj hf hreg hred hik)⟩

end LowerBoundNonReduced

end Papers.arxiv_2610_18346
