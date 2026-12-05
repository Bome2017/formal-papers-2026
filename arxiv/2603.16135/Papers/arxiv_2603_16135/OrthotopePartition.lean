module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "A note on the distribution of
   Neumann eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2603.16135,
   https://arxiv.org/abs/2603.16135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16135.Defs
public import Papers.arxiv_2603_16135.VoronoiCover

import PaperLib.Analysis.Spectral.NeumannSpectrum.Kroeger
import PaperLib.Analysis.Spectral.NeumannSpectrum.PayneWeinberger
import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Convex Partitions of Euclidean Orthotopes (`arXiv:2603.16135`)

Dimension-inductive convex partition existence theorems for Euclidean orthotopes from Section 3 of
Kei Funano's *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
convex domain* (`arXiv:2603.16135`), proved unconditionally under standard Lean axioms on canonical
`TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`, `Convex.orthotopeOpen`, `IsOrthotope`,
`IsConvexPartition`, and `TauCeti.PDE.neumannEigenvalue` carriers.

## Main declarations

* `Papers.arxiv_2603_16135.neumannEigenvalue_orthotopeOpen_pos`,
  `Papers.arxiv_2603_16135.IsOrthotope.neumannEigenvalue_pos`: strict positivity `0 < μ_k(Ω)` for
  `1 ≤ k` on Euclidean orthotopes in `ℝ^n` (`1 ≤ n`), proved unconditionally by dimension induction.
* `Papers.arxiv_2603_16135.IsConvexPartition.prodOpen_orthotopeOpen_left`,
  `Papers.arxiv_2603_16135.diam_prodOpen_orthotopeOpen_left_le`: product-slicing convex partition
  lifting `(-b, b) × Ω'_i` and Pythagorean diameter bound for thin-axis orthotopes.
* `Papers.arxiv_2603_16135.orthotope_convexPartition_upper`,
  `Papers.arxiv_2603_16135.exists_const_orthotope_convexPartition_upper`: existence of a convex
  partition of any orthotope `Ω` into `l' ≤ l` pieces (`1 ≤ l ≤ k`) of diameter at most
  `c n^{3/2} k / (l √(μ_k(Ω)))`.
* `Papers.arxiv_2603_16135.orthotope_convexPartition_lower`,
  `Papers.arxiv_2603_16135.exists_const_orthotope_convexPartition_lower`: existence of a convex
  partition of any orthotope `Ω` into `k' ≤ k` pieces (`1 ≤ l ≤ k`) of diameter at most
  `c n^{3/2} (l / k)^{1/n} / √(μ_l(Ω))`.

## Source correspondence

* `main.tex`, Section 3, Lemma 3.1 (`\label{Mlem1}`, lines 199–203
  and proof on lines 228–276): `orthotope_convexPartition_upper`,
  `exists_const_orthotope_convexPartition_upper`.
* `main.tex`, Section 3, Lemma 3.2 (`\label{Mlem2}`, lines 204–208
  and proof on lines 278–308): `orthotope_convexPartition_lower`,
  `exists_const_orthotope_convexPartition_lower`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_16135

open MeasureTheory Metric Set TopologicalSpace Bornology

/-! ### Orthotope Product Decomposition and Compact Embedding -/

private lemma orthotopeOpen_fin_one_eq (a : Fin 1 → ℝ) :
    Convex.orthotopeOpen a = Spectral.intervalOpen1D (-a 0) (a 0) := by
  ext x
  change x ∈ Convex.orthotopeOpen a ↔ x ∈ Spectral.intervalOpen1D (-a 0) (a 0)
  rw [Convex.mem_orthotopeOpen_iff, Spectral.mem_intervalOpen1D_iff, Fin.forall_fin_one, abs_lt]

private lemma euclideanAppendEquiv_symm_fst {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (1 + d))) (i : Fin 1) :
    ((TauCeti.PDE.euclideanAppendEquiv 1 d).symm z).ofLp.1 i = z (Fin.castAdd d i) :=
  rfl

private lemma euclideanAppendEquiv_symm_snd {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (1 + d))) (j : Fin d) :
    ((TauCeti.PDE.euclideanAppendEquiv 1 d).symm z).ofLp.2 j = z (Fin.natAdd 1 j) :=
  rfl

private lemma orthotopeOpen_one_add_eq_prodOpen {d : ℕ} (a : Fin (1 + d) → ℝ) :
    Convex.orthotopeOpen a =
      TauCeti.PDE.prodOpen
        (Convex.orthotopeOpen (fun _ : Fin 1 ↦ a (Fin.castAdd d 0)))
        (Convex.orthotopeOpen (fun j : Fin d ↦ a (Fin.natAdd 1 j))) := by
  ext z
  change z ∈ Convex.orthotopeOpen a ↔ z ∈ TauCeti.PDE.prodOpen _ _
  rw [Convex.mem_orthotopeOpen_iff, TauCeti.PDE.mem_prodOpen_iff,
    Convex.mem_orthotopeOpen_iff, Convex.mem_orthotopeOpen_iff]
  constructor
  · intro hz
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [euclideanAppendEquiv_symm_fst, Subsingleton.elim i 0]
      exact hz (Fin.castAdd d 0)
    · rw [euclideanAppendEquiv_symm_snd]
      exact hz (Fin.natAdd 1 j)
  · rintro ⟨hz1, hz2⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hi := hz1 i
      rw [euclideanAppendEquiv_symm_fst] at hi
      rw [Subsingleton.elim i 0] at hi ⊢
      exact hi
    · have hj := hz2 j
      rwa [euclideanAppendEquiv_symm_snd] at hj

private lemma isCompactOperator_orthotopeOpen {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Convex.orthotopeOpen a)
        (p := 2)) :=
  TauCeti.PDE.isCompactOperator_valueL_of_convex hn
    (Convex.convex_orthotopeOpen a) (Convex.isBounded_orthotopeOpen a)

/-! ### Strict Positivity of Orthotope Neumann Eigenvalues -/

/-- For `1 ≤ n`, positive half-side-lengths `0 < a i`, and `1 ≤ k`, the `k`-th variational Neumann
eigenvalue of the open orthotope `Convex.orthotopeOpen a` is strictly positive. -/
theorem neumannEigenvalue_orthotopeOpen_pos {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {k : ℕ} (hk : 1 ≤ k) :
    0 < TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [orthotopeOpen_fin_one_eq a,
        Spectral.neumannEigenvalue_intervalOpen1D (by linarith [ha 0])]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hden_pos : 0 < a 0 - -a 0 := by linarith [ha 0]
      exact sq_pos_of_pos (div_pos (mul_pos hk_pos Real.pi_pos) hden_pos)
    · obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = 1 + d := ⟨n - 1, by omega, by omega⟩
      let a₀ : Fin 1 → ℝ := fun _ ↦ a (Fin.castAdd d 0)
      let a' : Fin d → ℝ := fun j ↦ a (Fin.natAdd 1 j)
      have ha₀ : ∀ i, 0 < a₀ i := fun _ ↦ ha (Fin.castAdd d 0)
      have ha' : ∀ j, 0 < a' j := fun j ↦ ha (Fin.natAdd 1 j)
      let I₀ := Convex.orthotopeOpen a₀
      let Ω' := Convex.orthotopeOpen a'
      have hμ₁_I₀ : 0 < TauCeti.PDE.neumannEigenvalue I₀ 1 :=
        ih 1 (by omega) le_rfl ha₀ le_rfl
      have hμ₁_Ω' : 0 < TauCeti.PDE.neumannEigenvalue Ω' 1 :=
        ih d (by omega) hd ha' le_rfl
      set lam := min (TauCeti.PDE.neumannEigenvalue I₀ 1) (TauCeti.PDE.neumannEigenvalue Ω' 1)
      have hlam_pos : 0 < lam := lt_min hμ₁_I₀ hμ₁_Ω'
      have hne_I₀ := Convex.nonempty_orthotopeOpen ha₀
      have hne_Ω' := Convex.nonempty_orthotopeOpen ha'
      have hK_I₀ := isCompactOperator_orthotopeOpen le_rfl a₀
      have hK_Ω' := isCompactOperator_orthotopeOpen hd a'
      have hmono_I₀ := TauCeti.PDE.monotone_neumannEigenvalue le_rfl hne_I₀ hK_I₀
      have hmono_Ω' := TauCeti.PDE.monotone_neumannEigenvalue hd hne_Ω' hK_Ω'
      have hsub_zero :
          {p : ℕ × ℕ |
            TauCeti.PDE.neumannEigenvalue I₀ p.1 +
              TauCeti.PDE.neumannEigenvalue Ω' p.2 < lam} ⊆ {(0, 0)} := by
        intro p hp
        change TauCeti.PDE.neumannEigenvalue I₀ p.1 +
          TauCeti.PDE.neumannEigenvalue Ω' p.2 < lam at hp
        rw [Set.mem_singleton_iff]
        have hp1 : p.1 = 0 := by
          by_contra h1
          have hle1 : TauCeti.PDE.neumannEigenvalue I₀ 1 ≤
              TauCeti.PDE.neumannEigenvalue I₀ p.1 := hmono_I₀ (by omega)
          have hnn2 := TauCeti.PDE.neumannEigenvalue_nonneg Ω' p.2
          have hmin1 : lam ≤ TauCeti.PDE.neumannEigenvalue I₀ 1 := min_le_left _ _
          linarith
        have hp2 : p.2 = 0 := by
          by_contra h2
          have hle2 : TauCeti.PDE.neumannEigenvalue Ω' 1 ≤
              TauCeti.PDE.neumannEigenvalue Ω' p.2 := hmono_Ω' (by omega)
          have hnn1 := TauCeti.PDE.neumannEigenvalue_nonneg I₀ p.1
          have hmin2 : lam ≤ TauCeti.PDE.neumannEigenvalue Ω' 1 := min_le_right _ _
          linarith
        exact Prod.ext hp1 hp2
      have hcount_le : TauCeti.PDE.neumannCounting (TauCeti.PDE.prodOpen I₀ Ω') lam ≤ 1 := by
        rw [TauCeti.PDE.neumannCounting_prodOpen le_rfl hd hne_I₀ hne_Ω' hK_I₀ hK_Ω' lam]
        calc
          ({p : ℕ × ℕ |
              TauCeti.PDE.neumannEigenvalue I₀ p.1 +
                TauCeti.PDE.neumannEigenvalue Ω' p.2 < lam}).ncard
            ≤ ({(0, 0)} : Set (ℕ × ℕ)).ncard :=
              Set.ncard_le_ncard hsub_zero (Set.finite_singleton (0, 0))
          _ = 1 := Set.ncard_singleton (0, 0)
      have hne_prod := TauCeti.PDE.nonempty_prodOpen hne_I₀ hne_Ω'
      have hK_prod := TauCeti.PDE.isCompactOperator_valueL_prodOpen le_rfl hd hne_I₀ hne_Ω'
        hK_I₀ hK_Ω'
      have hlam_le_one : lam ≤ TauCeti.PDE.neumannEigenvalue (TauCeti.PDE.prodOpen I₀ Ω') 1 := by
        by_contra hlt
        push Not at hlt
        have hge2 : 1 + 1 ≤ TauCeti.PDE.neumannCounting (TauCeti.PDE.prodOpen I₀ Ω') lam :=
          (TauCeti.PDE.neumannEigenvalue_lt_iff hn hne_prod hK_prod 1 lam).mp hlt
        omega
      have hone_le_k :
          TauCeti.PDE.neumannEigenvalue (TauCeti.PDE.prodOpen I₀ Ω') 1 ≤
            TauCeti.PDE.neumannEigenvalue (TauCeti.PDE.prodOpen I₀ Ω') k :=
        TauCeti.PDE.monotone_neumannEigenvalue hn hne_prod hK_prod hk
      rw [orthotopeOpen_one_add_eq_prodOpen a]
      exact hlam_pos.trans_le (hlam_le_one.trans hone_le_k)

/-- For `1 ≤ n` and `1 ≤ k`, the `k`-th variational Neumann eigenvalue of any Euclidean orthotope
`Ω` in `ℝ^n` is strictly positive. -/
theorem IsOrthotope.neumannEigenvalue_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsOrthotope Ω) {k : ℕ} (hk : 1 ≤ k) :
    0 < TauCeti.PDE.neumannEigenvalue Ω k := by
  rcases isOrthotope_iff.mp hΩ with ⟨e, a, ha, heq⟩
  rw [← TauCeti.PDE.neumannEigenvalue_mapOpen e Ω k, heq]
  exact neumannEigenvalue_orthotopeOpen_pos hn ha hk

/-! ### One-Dimensional Equal-Interval Partition and Product-Slicing Partition -/

private lemma one_le_partitionDiamConst_div_pi :
    1 ≤ partitionDiamConst / Real.pi := by
  rw [one_le_div Real.pi_pos, partitionDiamConst_def]
  linarith [Real.pi_lt_four]

private lemma exists_equal_interval_convexPartition {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin 1)),
      IsConvexPartition (Spectral.intervalOpen1D (-b) b) Ωi ∧
      ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin 1))) = 2 * b / (m : ℝ) := by
  let step : ℝ := 2 * b / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep_pos : 0 < step := div_pos (by linarith) hm_pos
  let leftEnd : Fin m → ℝ := fun i ↦ -b + (i.1 : ℝ) * step
  let rightEnd : Fin m → ℝ := fun i ↦ -b + ((i.1 : ℝ) + 1) * step
  let Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin 1)) :=
    fun i ↦ Spectral.intervalOpen1D (leftEnd i) (rightEnd i)
  have hlt_ends : ∀ i : Fin m, leftEnd i < rightEnd i := fun i ↦ by
    dsimp [leftEnd, rightEnd]
    linarith
  refine ⟨Ωi, ?_, ?_⟩
  · rw [isConvexPartition_iff, Spectral.isMeasurePartition_iff]
    refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      exact Spectral.nonempty_intervalOpen1D (hlt_ends i)
    · intro i x hx
      change x ∈ Ωi i at hx
      rw [Spectral.mem_intervalOpen1D_iff] at hx ⊢
      have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
      have hi_le : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt i.2
      have htop : -b + ((i.1 : ℝ) + 1) * step ≤ b := by
        calc
          -b + ((i.1 : ℝ) + 1) * step ≤ -b + (m : ℝ) * step := by
            linarith [mul_le_mul_of_nonneg_right hi_le hstep_pos.le]
          _ = -b + (m : ℝ) * (2 * b / (m : ℝ)) := rfl
          _ = -b + 2 * b := by rw [mul_div_cancel₀ _ hm_pos.ne']
          _ = b := by ring
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro i j hij
      have hemp : (Ωi i : Set (EuclideanSpace ℝ (Fin 1))) ∩
          (Ωi j : Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Ωi, Spectral.mem_intervalOpen1D_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hli, hri⟩, ⟨hlj, hrj⟩⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij_lt | hji_lt
        · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij_lt
          have hend : rightEnd i ≤ leftEnd j := by
            dsimp [rightEnd, leftEnd]
            linarith [mul_le_mul_of_nonneg_right hle hstep_pos.le]
          linarith
        · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji_lt
          have hend : rightEnd j ≤ leftEnd i := by
            dsimp [rightEnd, leftEnd]
            linarith [mul_le_mul_of_nonneg_right hle hstep_pos.le]
          linarith
      rw [hemp, MeasureTheory.measure_empty]
    · let pts1D : Fin m → EuclideanSpace ℝ (Fin 1) :=
        fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ leftEnd i)
      have hsub_rem :
          (Spectral.intervalOpen1D (-b) b : Set (EuclideanSpace ℝ (Fin 1))) \
            (⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin 1)))) ⊆
          Set.range pts1D := by
        rintro x ⟨hx, hx_not⟩
        rw [SetLike.mem_coe, Spectral.mem_intervalOpen1D_iff] at hx
        set t : ℝ := (x 0 + b) / step
        have ht_pos : 0 < t := div_pos (by linarith [hx.1]) hstep_pos
        have ht_lt_m : t < (m : ℝ) := by
          have hx_lt : x 0 + b < 2 * b := by linarith [hx.2]
          calc
            t < (2 * b) / step := div_lt_div_of_pos_right hx_lt hstep_pos
            _ = (2 * b) / (2 * b / (m : ℝ)) := rfl
            _ = (m : ℝ) := by field_simp
        let idx_nat : ℕ := Nat.floor t
        have hfloor_le : (idx_nat : ℝ) ≤ t := Nat.floor_le ht_pos.le
        have ht_lt_succ : t < (idx_nat : ℝ) + 1 := Nat.lt_floor_add_one t
        have hidx_lt : idx_nat < m := by
          by_contra hge
          push Not at hge
          have hm_le : (m : ℝ) ≤ (idx_nat : ℝ) := Nat.cast_le.mpr hge
          linarith
        let idx : Fin m := ⟨idx_nat, hidx_lt⟩
        have hx_ge : leftEnd idx ≤ x 0 := by
          have hmul : (idx_nat : ℝ) * step ≤ t * step :=
            mul_le_mul_of_nonneg_right hfloor_le hstep_pos.le
          have hts : t * step = x 0 + b := div_mul_cancel₀ _ hstep_pos.ne'
          dsimp [leftEnd, idx]
          linarith
        have hx_lt_right : x 0 < rightEnd idx := by
          have hmul : t * step < ((idx_nat : ℝ) + 1) * step :=
            mul_lt_mul_of_pos_right ht_lt_succ hstep_pos
          have hts : t * step = x 0 + b := div_mul_cancel₀ _ hstep_pos.ne'
          dsimp [rightEnd, idx]
          linarith
        have hx_not_idx : x ∉ Ωi idx := fun hmem ↦ hx_not (Set.mem_iUnion.mpr ⟨idx, hmem⟩)
        rw [Spectral.mem_intervalOpen1D_iff] at hx_not_idx
        have hx_eq : x 0 = leftEnd idx := by
          rcases eq_or_lt_of_le hx_ge with heq | hgt
          · exact heq.symm
          · exact absurd ⟨hgt, hx_lt_right⟩ hx_not_idx
        refine ⟨idx, ?_⟩
        ext j
        rw [Subsingleton.elim j 0]
        exact hx_eq.symm
      exact MeasureTheory.measure_mono_null hsub_rem ((Set.finite_range pts1D).measure_zero _)
    · intro i
      exact Spectral.convex_intervalOpen1D (leftEnd i) (rightEnd i)
  · intro i
    rw [Spectral.diam_intervalOpen1D (hlt_ends i)]
    dsimp [leftEnd, rightEnd, step]
    ring

private lemma coe_prodOpen_eq_preimage {n₁ n₂ : ℕ}
    (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁)))
    (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) :
    (TauCeti.PDE.prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) =
      (TauCeti.PDE.prodAppendCLE n₁ n₂).symm ⁻¹'
        ((Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))) ×ˢ
          (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))) := by
  ext z
  simp only [SetLike.mem_coe, TauCeti.PDE.mem_prodOpen_iff, Set.mem_preimage, Set.mem_prod,
    TauCeti.PDE.prodAppendCLE_symm_apply]

/-- Taking the Cartesian product on the left with a nondegenerate 1D open interval `(-b, b)`
(`0 < b`) lifts any convex partition `Ω'i` of `Ω'` in `ℝ^d` to a convex partition of
`(-b, b) × Ω'` in `ℝ^{1 + d}`. -/
theorem IsConvexPartition.prodOpen_orthotopeOpen_left {d m : ℕ} {b : ℝ} (hb : 0 < b)
    {Ω' : Opens (EuclideanSpace ℝ (Fin d))}
    {Ω'i : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (hP : IsConvexPartition Ω' Ω'i) :
    IsConvexPartition
      (TauCeti.PDE.prodOpen (Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)) Ω')
      (fun i ↦ TauCeti.PDE.prodOpen (Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)) (Ω'i i)) := by
  let I₀ := Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)
  have hI₀_ne : (I₀ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    Convex.nonempty_orthotopeOpen (fun _ ↦ hb)
  rcases isConvexPartition_iff.mp hP with ⟨hM, hconv⟩
  rcases (Spectral.isMeasurePartition_iff Ω' Ω'i).mp hM with ⟨hm, hne, hsub, _, hrem⟩
  rw [isConvexPartition_iff, Spectral.isMeasurePartition_iff]
  refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact TauCeti.PDE.nonempty_prodOpen hI₀_ne (hne i)
  · intro i z hz
    change z ∈ TauCeti.PDE.prodOpen I₀ (Ω'i i) at hz
    change z ∈ TauCeti.PDE.prodOpen I₀ Ω'
    rw [TauCeti.PDE.mem_prodOpen_iff] at hz ⊢
    exact ⟨hz.1, hsub i hz.2⟩
  · intro i j hij
    have hdisj := hM.pairwiseDisjoint hij
    have hemp :
        (TauCeti.PDE.prodOpen I₀ (Ω'i i) : Set (EuclideanSpace ℝ (Fin (1 + d)))) ∩
          (TauCeti.PDE.prodOpen I₀ (Ω'i j) : Set (EuclideanSpace ℝ (Fin (1 + d)))) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, SetLike.mem_coe, TauCeti.PDE.mem_prodOpen_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
      exact Set.disjoint_left.mp hdisj hi hj
    rw [hemp, MeasureTheory.measure_empty]
  · let φ := (TauCeti.PDE.prodAppendCLE 1 d).symm
    have hmp : MeasurePreserving φ MeasureTheory.volume
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (WithLp.volume_preserving_ofLp
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d))).comp
        (TauCeti.PDE.euclideanAppendEquiv 1 d).symm.measurePreserving
    have hdiff_eq :
        (TauCeti.PDE.prodOpen I₀ Ω' : Set (EuclideanSpace ℝ (Fin (1 + d)))) \
          (⋃ i : Fin m,
            (TauCeti.PDE.prodOpen I₀ (Ω'i i) : Set (EuclideanSpace ℝ (Fin (1 + d))))) =
        φ ⁻¹' ((I₀ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
          ((Ω' : Set (EuclideanSpace ℝ (Fin d))) \
            ⋃ i : Fin m, (Ω'i i : Set (EuclideanSpace ℝ (Fin d))))) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe, TauCeti.PDE.mem_prodOpen_iff,
        Set.mem_preimage, Set.mem_prod, φ, TauCeti.PDE.prodAppendCLE_symm_apply]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, hnot⟩
        exact ⟨hz1, hz2, fun ⟨i, hi⟩ ↦ hnot ⟨i, hz1, hi⟩⟩
      · rintro ⟨hz1, hz2, hnot⟩
        exact ⟨⟨hz1, hz2⟩, fun ⟨i, _, hi⟩ ↦ hnot ⟨i, hi⟩⟩
    have hmeas : MeasurableSet
        ((I₀ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
          ((Ω' : Set (EuclideanSpace ℝ (Fin d))) \
            ⋃ i : Fin m, (Ω'i i : Set (EuclideanSpace ℝ (Fin d))))) :=
      I₀.isOpen.measurableSet.prod
        (Ω'.isOpen.measurableSet.diff
          (MeasurableSet.iUnion fun i ↦ (Ω'i i).isOpen.measurableSet))
    rw [hdiff_eq, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_prod, hrem, mul_zero]
  · intro i
    rw [coe_prodOpen_eq_preimage]
    exact ((Convex.convex_orthotopeOpen _).prod (hconv i)).linear_preimage
      (TauCeti.PDE.prodAppendCLE 1 d).symm.toLinearMap

/-- Pythagorean diameter bound `diam((-b, b) × U) ≤ √((2b)^2 + (diam U)^2)` for the Cartesian
product of a 1D symmetric open interval `(-b, b)` with a bounded open set `U` in `ℝ^d`. -/
theorem diam_prodOpen_orthotopeOpen_left_le {d : ℕ} (b : ℝ)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : IsBounded (U : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.diam
      (TauCeti.PDE.prodOpen (Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)) U :
        Set (EuclideanSpace ℝ (Fin (1 + d)))) ≤
      Real.sqrt ((2 * b) ^ 2 + Metric.diam (U : Set (EuclideanSpace ℝ (Fin d))) ^ 2) := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
  rw [SetLike.mem_coe, TauCeti.PDE.mem_prodOpen_iff, Convex.mem_orthotopeOpen_iff] at hx hy
  let px := (TauCeti.PDE.euclideanAppendEquiv 1 d).symm x
  let py := (TauCeti.PDE.euclideanAppendEquiv 1 d).symm y
  have hdist_eq : dist x y = ‖px - py‖ := by
    rw [← (TauCeti.PDE.euclideanAppendEquiv 1 d).symm.isometry.dist_eq x y, dist_eq_norm]
  have hnorm_sq : ‖px - py‖ ^ 2 = ‖px.ofLp.1 - py.ofLp.1‖ ^ 2 + ‖px.ofLp.2 - py.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have h1 : ‖px.ofLp.1 - py.ofLp.1‖ ^ 2 ≤ (2 * b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hx0 := abs_lt.mp (hx.1 0)
    have hy0 := abs_lt.mp (hy.1 0)
    have habs : |(px.ofLp.1 - py.ofLp.1) 0| ≤ 2 * b := by
      change |px.ofLp.1 0 - py.ofLp.1 0| ≤ 2 * b
      rw [abs_le]
      constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  have h2 : ‖px.ofLp.2 - py.ofLp.2‖ ^ 2 ≤
      Metric.diam (U : Set (EuclideanSpace ℝ (Fin d))) ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hU hx.2 hy.2) 2
  rw [hdist_eq, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-! ### Shared Kröger Packing and Case-1 Scaling Helpers -/

private lemma unitBall_volume_real_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  lt_of_lt_of_le
    (pow_pos (div_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) n)
    (unitBall_volume_ge_cube hn)

private lemma orthotopeOpen_volume_real_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < MeasureTheory.volume.real (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Convex.volume_real_orthotopeOpen ha]
  exact Finset.prod_pos fun i _ ↦ by linarith [ha i]

private lemma sqrt_neumannEigenvalue_pow_le_kroeger {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (q : ℕ) :
    (Real.sqrt (TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) q)) ^ n ≤
      (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) *
        ((q : ℝ) /
          (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            MeasureTheory.volume.real
              (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))))) := by
  let Ω := Convex.orthotopeOpen a
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ω := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set V := MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hω_pos : 0 < ω := unitBall_volume_real_pos hn
  have hV_pos : 0 < V := orthotopeOpen_volume_real_pos ha
  set μ := TauCeti.PDE.neumannEigenvalue Ω q
  have hμ_nn : 0 ≤ μ := TauCeti.PDE.neumannEigenvalue_nonneg Ω q
  set B : ℝ := (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) * ((q : ℝ) / (ω * V))
  have hB_nn : 0 ≤ B := by positivity
  have hkr := Spectral.kroeger_neumannEigenvalue_le_of_convex hn
    (Convex.nonempty_orthotopeOpen ha) (Convex.convex_orthotopeOpen a)
    (Convex.isBounded_orthotopeOpen a) q
  have hB_pow :
      B ^ ((2 : ℝ) / (n : ℝ)) =
        (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
          ((q : ℝ) / (ω * V)) ^ ((2 : ℝ) / (n : ℝ)) := by
    dsimp [B]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ _ hn_pos.ne', Real.rpow_two]
  have hμ_le : μ ≤ B ^ ((2 : ℝ) / (n : ℝ)) := by
    simpa only [Ω, ω, V, μ, hB_pow] using hkr
  calc
    (Real.sqrt μ) ^ n
      = (μ ^ ((1 : ℝ) / 2)) ^ (n : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    _ = μ ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_mul hμ_nn]
        congr 1
        ring
    _ ≤ (B ^ ((2 : ℝ) / (n : ℝ))) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow hμ_nn hμ_le (by positivity)
    _ = B ^ (((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / 2)) := (Real.rpow_mul hB_nn _ _).symm
    _ = B ^ (1 : ℝ) := by
        congr 1
        field_simp
    _ = B := Real.rpow_one B

private lemma card_mul_le_of_volume_pack_kroeger {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {m q : ℕ} (r : ℝ)
    (hvol_pack :
      (m : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        r ^ n ≤
        MeasureTheory.volume.real
          (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))) :
    (m : ℝ) * (r * Real.sqrt (TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) q)) ^ n ≤
      (kroegerPackingConst * (n : ℝ)) ^ n * (q : ℝ) := by
  set ω := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set V := MeasureTheory.volume.real (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))
  have hω_pos : 0 < ω := unitBall_volume_real_pos hn
  have hV_pos : 0 < V := orthotopeOpen_volume_real_pos ha
  set sμ := Real.sqrt (TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) q)
  have hsμ_nn : 0 ≤ sμ := Real.sqrt_nonneg _
  have hkr : sμ ^ n ≤ (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) * ((q : ℝ) / (ω * V)) :=
    sqrt_neumannEigenvalue_pow_le_kroeger hn ha q
  have hmul :
      ((m : ℝ) * ω * r ^ n) * sμ ^ n ≤
        ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) / ω) * (q : ℝ) := by
    calc
      ((m : ℝ) * ω * r ^ n) * sμ ^ n
        ≤ V * ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) * ((q : ℝ) / (ω * V))) :=
          mul_le_mul hvol_pack hkr (pow_nonneg hsμ_nn n) hV_pos.le
      _ = ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) / ω) * (q : ℝ) := by
          field_simp [hω_pos.ne', hV_pos.ne']
  have hdiv := div_le_div_of_nonneg_right hmul hω_pos.le
  have hlhs : ((m : ℝ) * ω * r ^ n) * sμ ^ n / ω = (m : ℝ) * (r * sμ) ^ n := by
    rw [mul_pow]
    field_simp [hω_pos.ne']
  have hrhs :
      ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) / ω) * (q : ℝ) / ω =
        ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) / ω ^ 2) * (q : ℝ) := by
    field_simp [hω_pos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right (kroeger_factor_le_pow hn) (Nat.cast_nonneg q))

private lemma case_one_pythagorean_bound {d : ℕ} (hd : 1 ≤ d) {b S D : ℝ}
    (hb : 0 < b) (hS : 0 < S) (hD_nn : 0 ≤ D)
    (hb_le : b ≤ 2 * (kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S))
    (hD_le : D ≤ partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S) :
    Real.sqrt ((2 * b) ^ 2 + D ^ 2) ≤
      partitionDiamConst * ((1 + d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * S := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (2 * b) ^ 2 ≤ (4 * kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S) ^ 2 := by
    have hle : 2 * b ≤ 4 * kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S := by linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  have h2 : D ^ 2 ≤ (partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S) ^ 2 :=
    pow_le_pow_left₀ hD_nn hD_le 2
  have hd_rpow_sq : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (((1 + d : ℕ) : ℝ) - 1) ^ 3 := by
    have hd_sub : (d : ℝ) = ((1 + d : ℕ) : ℝ) - 1 := by push_cast; ring
    calc
      ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2
        = ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (d : ℝ) ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hd_nn _ _).symm
      _ = (d : ℝ) ^ (3 : ℝ) := by norm_num
      _ = (d : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ = (((1 + d : ℕ) : ℝ) - 1) ^ 3 := by rw [hd_sub]
  have hsum :
      (2 * b) ^ 2 + D ^ 2 ≤
        (4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
          partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * S ^ 2 := by
    have hrhs :
        (4 * kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S) ^ 2 +
          (partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S) ^ 2 =
        (4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
          partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * S ^ 2 := by
      calc
        (4 * kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S) ^ 2 +
            (partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S) ^ 2
          = 4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 * S ^ 2 +
              partitionDiamConst ^ 2 * (((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) * S ^ 2 := by ring
        _ = (4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
              partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * S ^ 2 := by
            rw [hd_rpow_sq]
            ring
    linarith
  have hinner_nn :
      0 ≤ 4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
        partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3 := by
    have hsub_nn : (0 : ℝ) ≤ ((1 + d : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((1 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + d)
      linarith
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (pow_nonneg hsub_nn 3))
  calc
    Real.sqrt ((2 * b) ^ 2 + D ^ 2)
      ≤ Real.sqrt
          ((4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
            partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * S ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt
          (4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
            partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * Real.sqrt (S ^ 2) :=
        Real.sqrt_mul hinner_nn (S ^ 2)
    _ = Real.sqrt
          (4 ^ 2 * kroegerPackingConst ^ 2 * ((1 + d : ℕ) : ℝ) ^ 2 +
            partitionDiamConst ^ 2 * (((1 + d : ℕ) : ℝ) - 1) ^ 3) * S := by
        rw [Real.sqrt_sq hS.le]
    _ ≤ partitionDiamConst * ((1 + d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * S :=
        mul_le_mul_of_nonneg_right
          (sqrt_case_one_le_partitionDiamConst (by omega : 2 ≤ 1 + d)) hS.le

/-! ### Convex Partitions of Orthotopes: Upper-Index Bound -/

private lemma orthotopeOpen_convexPartition_upper_sorted {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hmono : Monotone a)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    ∃ (l' : ℕ) (Ωi : Fin l' → Opens (EuclideanSpace ℝ (Fin n))),
      l' ≤ l ∧
      IsConvexPartition (Convex.orthotopeOpen a) Ωi ∧
      ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
        partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((k : ℝ) / ((l : ℝ) *
            Real.sqrt (TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) k))) := by
  have hk : 1 ≤ k := hl.trans hkl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨Ωi, hP, hdiam⟩ := exists_equal_interval_convexPartition (ha 0) hl
      refine ⟨l, Ωi, le_rfl, ?_, ?_⟩
      · rwa [orthotopeOpen_fin_one_eq a]
      · intro i
        rw [hdiam i, orthotopeOpen_fin_one_eq a,
          Spectral.neumannEigenvalue_intervalOpen1D (by linarith [ha 0])]
        have ha0_pos : 0 < a 0 := ha 0
        have hden_pos : 0 < a 0 - -a 0 := by linarith
        have hsqrt_eq :
            Real.sqrt (((k : ℝ) * Real.pi / (a 0 - -a 0)) ^ 2) =
              (k : ℝ) * Real.pi / (2 * a 0) := by
          rw [Real.sqrt_sq (by positivity)]
          congr 1
          ring
        rw [hsqrt_eq, Nat.cast_one, Real.one_rpow, mul_one]
        have hrhs_eq :
            partitionDiamConst * ((k : ℝ) / ((l : ℝ) * ((k : ℝ) * Real.pi / (2 * a 0)))) =
              (partitionDiamConst / Real.pi) * (2 * a 0 / (l : ℝ)) := by
          field_simp [hk_pos.ne', hl_pos.ne', Real.pi_pos.ne', ha0_pos.ne']
        rw [hrhs_eq]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right one_le_partitionDiamConst_div_pi
            (div_nonneg (by positivity) hl_pos.le)
    · obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = 1 + d := ⟨n - 1, by omega, by omega⟩
      let Ω := Convex.orthotopeOpen a
      have hμ_pos : 0 < TauCeti.PDE.neumannEigenvalue Ω k :=
        neumannEigenvalue_orthotopeOpen_pos hn ha hk
      have hsqrt_pos : 0 < Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k) :=
        Real.sqrt_pos.mpr hμ_pos
      set S : ℝ := (k : ℝ) / ((l : ℝ) * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k))
      have hS_pos : 0 < S := div_pos hk_pos (mul_pos hl_pos hsqrt_pos)
      set r : ℝ := kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S
      have hn_pos : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr hn
      have hr_pos : 0 < r :=
        mul_pos (mul_pos kroegerPackingConst_pos hn_pos) hS_pos
      let b : ℝ := a (Fin.castAdd d 0)
      have hb_pos : 0 < b := ha (Fin.castAdd d 0)
      let a' : Fin d → ℝ := fun j ↦ a (Fin.natAdd 1 j)
      have ha' : ∀ j, 0 < a' j := fun j ↦ ha (Fin.natAdd 1 j)
      have hmono' : Monotone a' := fun j₁ j₂ hj ↦
        hmono (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hj) 1))
      let I₀ := Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)
      let Ω' := Convex.orthotopeOpen a'
      rcases le_or_gt b (2 * r) with hb_le | hb_gt
      · obtain ⟨l', Ω'i, hl', hP', hdiam'⟩ := ih d (by omega) hd ha' hmono'
        have hμ_le : TauCeti.PDE.neumannEigenvalue Ω k ≤ TauCeti.PDE.neumannEigenvalue Ω' k := by
          change TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) k ≤ _
          rw [orthotopeOpen_one_add_eq_prodOpen a]
          exact Spectral.neumannEigenvalue_prodOpen_le_right le_rfl hd
            (Convex.nonempty_orthotopeOpen (fun _ ↦ hb_pos))
            (Convex.nonempty_orthotopeOpen ha')
            (Convex.isBounded_orthotopeOpen _).measure_lt_top
            (isCompactOperator_orthotopeOpen le_rfl _)
            (isCompactOperator_orthotopeOpen hd a') k
        have hS'_le :
            (k : ℝ) / ((l : ℝ) * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω' k)) ≤ S :=
          div_le_div_of_nonneg_left hk_pos.le (mul_pos hl_pos hsqrt_pos)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμ_le) hl_pos.le)
        refine ⟨l', fun i ↦ TauCeti.PDE.prodOpen I₀ (Ω'i i), hl', ?_, ?_⟩
        · rw [orthotopeOpen_one_add_eq_prodOpen a]
          exact hP'.prodOpen_orthotopeOpen_left hb_pos
        · intro i
          have hΩ'i_bdd : IsBounded (Ω'i i : Set (EuclideanSpace ℝ (Fin d))) :=
            (isBoundedConvexDomain_iff.mp
              (hP'.part_isBoundedConvexDomain (Convex.isBounded_orthotopeOpen a') i)).2.2
          have hD_le :
              Metric.diam (Ω'i i : Set (EuclideanSpace ℝ (Fin d))) ≤
                partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S :=
            (hdiam' i).trans
              (mul_le_mul_of_nonneg_left hS'_le
                (mul_nonneg partitionDiamConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg d) _)))
          exact (diam_prodOpen_orthotopeOpen_left_le b hΩ'i_bdd).trans
            (case_one_pythagorean_bound hd hb_pos hS_pos Metric.diam_nonneg hb_le hD_le)
      · have ha_gt : ∀ idx : Fin (1 + d), 2 * r < a idx := by
          intro idx
          have h0_le : Fin.castAdd d (0 : Fin 1) ≤ idx := Fin.zero_le idx
          exact hb_gt.trans_le (hmono h0_le)
        obtain ⟨l', pts, _, _, _, hvol_pack, hP_vor, hdiam_vor⟩ :=
          exists_voronoi_convexPartition_orthotopeOpen hn hr_pos ha_gt
        refine ⟨l', openVoronoiCell Ω pts, ?_, hP_vor, ?_⟩
        · have hpack := card_mul_le_of_volume_pack_kroeger hn ha (q := k) r hvol_pack
          have hrsμ :
              r * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k) =
                kroegerPackingConst * ((1 + d : ℕ) : ℝ) * (k : ℝ) / (l : ℝ) := by
            dsimp [r, S]
            field_simp [hl_pos.ne', hsqrt_pos.ne']
          change (l' : ℝ) *
              (r * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k)) ^ (1 + d) ≤
            (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (k : ℝ) at hpack
          rw [hrsμ, div_pow, mul_pow] at hpack
          have hl_pow_pos : 0 < (l : ℝ) ^ (1 + d) := pow_pos hl_pos (1 + d)
          have hmul_l :
              (l' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                  (k : ℝ) ^ (1 + d)) ≤
                (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                  ((k : ℝ) * (l : ℝ) ^ (1 + d)) := by
            have h1 := mul_le_mul_of_nonneg_right hpack hl_pow_pos.le
            have hlhs :
                (l' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                    (k : ℝ) ^ (1 + d) / (l : ℝ) ^ (1 + d)) * (l : ℝ) ^ (1 + d) =
                  (l' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                    (k : ℝ) ^ (1 + d)) := by
              field_simp [hl_pow_pos.ne']
            rw [hlhs, mul_assoc] at h1
            exact h1
          have hlk_pow : (k : ℝ) * (l : ℝ) ^ (1 + d) ≤ (l : ℝ) * (k : ℝ) ^ (1 + d) := by
            have hlk_real : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkl
            have hpow_d : (l : ℝ) ^ d ≤ (k : ℝ) ^ d :=
              pow_le_pow_left₀ hl_pos.le hlk_real d
            calc
              (k : ℝ) * (l : ℝ) ^ (1 + d)
                = (l : ℝ) * ((k : ℝ) * (l : ℝ) ^ d) := by rw [pow_add, pow_one]; ring
              _ ≤ (l : ℝ) * ((k : ℝ) * (k : ℝ) ^ d) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow_d hk_pos.le) hl_pos.le
              _ = (l : ℝ) * (k : ℝ) ^ (1 + d) := by rw [pow_add, pow_one]
          have hcn_pow_pos : 0 < (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) :=
            pow_pos (mul_pos kroegerPackingConst_pos hn_pos) _
          have htot :
              (l' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                  (k : ℝ) ^ (1 + d)) ≤
                (l : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                  (k : ℝ) ^ (1 + d)) := by
            calc
              (l' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                  (k : ℝ) ^ (1 + d))
                ≤ (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                    ((k : ℝ) * (l : ℝ) ^ (1 + d)) := hmul_l
              _ ≤ (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                    ((l : ℝ) * (k : ℝ) ^ (1 + d)) :=
                  mul_le_mul_of_nonneg_left hlk_pow hcn_pow_pos.le
              _ = (l : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) *
                    (k : ℝ) ^ (1 + d)) := by ring
          have hfac_pos :
              0 < (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (k : ℝ) ^ (1 + d) :=
            mul_pos hcn_pow_pos (pow_pos hk_pos _)
          exact Nat.cast_le.mp (le_of_mul_le_mul_right htot hfac_pos)
        · intro i
          calc
            Metric.diam (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin (1 + d))))
              ≤ 2 * (2 + Real.sqrt ((1 + d : ℕ) : ℝ)) * r := hdiam_vor i
            _ = (2 * (2 + Real.sqrt ((1 + d : ℕ) : ℝ)) * kroegerPackingConst *
                  ((1 + d : ℕ) : ℝ)) * S := by
                dsimp [r]
                ring
            _ ≤ partitionDiamConst * ((1 + d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * S :=
                mul_le_mul_of_nonneg_right (voronoi_diam_factor_le_partitionDiamConst hn)
                  hS_pos.le

/-- Upper-index convex partition bound for Euclidean orthotopes: for `1 ≤ n`, any orthotope `Ω`
in `ℝ^n`, and any `1 ≤ l ≤ k`, there exists a convex partition `Ωi : Fin l' → Opens ℝ^n` of `Ω`
with `l' ≤ l` and `diam(Ωi i) ≤ partitionDiamConst * n^{3/2} * (k / (l * √(μ_k(Ω))))`. -/
theorem orthotope_convexPartition_upper {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsOrthotope Ω)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    ∃ (l' : ℕ) (Ωi : Fin l' → Opens (EuclideanSpace ℝ (Fin n))),
      l' ≤ l ∧
      IsConvexPartition Ω Ωi ∧
      ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
        partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((k : ℝ) / ((l : ℝ) * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k))) := by
  obtain ⟨e, a, ha, hmono, heq⟩ := hΩ.exists_sorted_orthotopeOpen
  obtain ⟨l', Bi, hl', hP, hdiam⟩ := orthotopeOpen_convexPartition_upper_sorted hn ha hmono hl hkl
  have hmap_symm : TauCeti.PDE.mapOpen e.symm (Convex.orthotopeOpen a) = Ω := by
    rw [← heq]
    ext x
    simp [TauCeti.PDE.coe_mapOpen, Set.image_image]
  refine ⟨l', fun i ↦ TauCeti.PDE.mapOpen e.symm (Bi i), hl', ?_, ?_⟩
  · rw [← hmap_symm]
    exact hP.mapOpen e.symm
  · intro i
    have hdiam_eq :
        Metric.diam (TauCeti.PDE.mapOpen e.symm (Bi i) : Set (EuclideanSpace ℝ (Fin n))) =
          Metric.diam (Bi i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [TauCeti.PDE.coe_mapOpen, e.symm.isometry.diam_image]
    have hμ_eq :
        TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) k =
          TauCeti.PDE.neumannEigenvalue Ω k := by
      rw [← heq, TauCeti.PDE.neumannEigenvalue_mapOpen]
    rw [hdiam_eq, ← hμ_eq]
    exact hdiam i

/-- Existential universal-constant form of the upper-index convex partition theorem for Euclidean
orthotopes. -/
theorem exists_const_orthotope_convexPartition_upper :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}, IsOrthotope Ω →
      ∀ {k l : ℕ}, 1 ≤ l → l ≤ k →
        ∃ (l' : ℕ) (Ωi : Fin l' → Opens (EuclideanSpace ℝ (Fin n))),
          l' ≤ l ∧
          IsConvexPartition Ω Ωi ∧
          ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
            c * (n : ℝ) ^ ((3 : ℝ) / 2) *
              ((k : ℝ) / ((l : ℝ) * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω k))) :=
  ⟨partitionDiamConst, partitionDiamConst_pos,
    fun {_} hn {_} hΩ {_ _} hl hkl ↦ orthotope_convexPartition_upper hn hΩ hl hkl⟩

/-! ### Convex Partitions of Orthotopes: Lower-Index Bound -/

private lemma orthotopeOpen_convexPartition_lower_sorted {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hmono : Monotone a)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    ∃ (k' : ℕ) (Ωi : Fin k' → Opens (EuclideanSpace ℝ (Fin n))),
      k' ≤ k ∧
      IsConvexPartition (Convex.orthotopeOpen a) Ωi ∧
      ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
        partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) *
          (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) l)) := by
  have hk : 1 ≤ k := hl.trans hkl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlk_pos : 0 < (l : ℝ) / (k : ℝ) := div_pos hl_pos hk_pos
  have hlk_le_one : (l : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hkl)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨Ωi, hP, hdiam⟩ := exists_equal_interval_convexPartition (ha 0) hk
      refine ⟨k, Ωi, le_rfl, ?_, ?_⟩
      · rwa [orthotopeOpen_fin_one_eq a]
      · intro i
        rw [hdiam i, orthotopeOpen_fin_one_eq a,
          Spectral.neumannEigenvalue_intervalOpen1D (by linarith [ha 0])]
        have ha0_pos : 0 < a 0 := ha 0
        have hden_pos : 0 < a 0 - -a 0 := by linarith
        have hsqrt_eq :
            Real.sqrt (((l : ℝ) * Real.pi / (a 0 - -a 0)) ^ 2) =
              (l : ℝ) * Real.pi / (2 * a 0) := by
          rw [Real.sqrt_sq (by positivity)]
          congr 1
          ring
        rw [hsqrt_eq]
        simp only [Nat.cast_one, div_self one_ne_zero, Real.rpow_one, Real.one_rpow, mul_one]
        have hrhs_eq :
            partitionDiamConst * ((l : ℝ) / (k : ℝ)) *
                (1 / ((l : ℝ) * Real.pi / (2 * a 0))) =
              (partitionDiamConst / Real.pi) * (2 * a 0 / (k : ℝ)) := by
          field_simp [hl_pos.ne', hk_pos.ne', Real.pi_pos.ne', ha0_pos.ne']
        rw [hrhs_eq]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right one_le_partitionDiamConst_div_pi
            (div_nonneg (by positivity) hk_pos.le)
    · obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = 1 + d := ⟨n - 1, by omega, by omega⟩
      let Ω := Convex.orthotopeOpen a
      have hμ_pos : 0 < TauCeti.PDE.neumannEigenvalue Ω l :=
        neumannEigenvalue_orthotopeOpen_pos hn ha hl
      have hsqrt_pos : 0 < Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l) :=
        Real.sqrt_pos.mpr hμ_pos
      set S : ℝ :=
        ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((1 + d : ℕ) : ℝ)) *
          (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l))
      have hS_pos : 0 < S :=
        mul_pos (Real.rpow_pos_of_pos hlk_pos _) (one_div_pos.mpr hsqrt_pos)
      set r : ℝ := kroegerPackingConst * ((1 + d : ℕ) : ℝ) * S
      have hn_pos : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr hn
      have hr_pos : 0 < r :=
        mul_pos (mul_pos kroegerPackingConst_pos hn_pos) hS_pos
      let b : ℝ := a (Fin.castAdd d 0)
      have hb_pos : 0 < b := ha (Fin.castAdd d 0)
      let a' : Fin d → ℝ := fun j ↦ a (Fin.natAdd 1 j)
      have ha' : ∀ j, 0 < a' j := fun j ↦ ha (Fin.natAdd 1 j)
      have hmono' : Monotone a' := fun j₁ j₂ hj ↦
        hmono (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hj) 1))
      let I₀ := Convex.orthotopeOpen (fun _ : Fin 1 ↦ b)
      let Ω' := Convex.orthotopeOpen a'
      rcases le_or_gt b (2 * r) with hb_le | hb_gt
      · obtain ⟨k', Ω'i, hk', hP', hdiam'⟩ := ih d (by omega) hd ha' hmono'
        have hμ_le : TauCeti.PDE.neumannEigenvalue Ω l ≤ TauCeti.PDE.neumannEigenvalue Ω' l := by
          change TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) l ≤ _
          rw [orthotopeOpen_one_add_eq_prodOpen a]
          exact Spectral.neumannEigenvalue_prodOpen_le_right le_rfl hd
            (Convex.nonempty_orthotopeOpen (fun _ ↦ hb_pos))
            (Convex.nonempty_orthotopeOpen ha')
            (Convex.isBounded_orthotopeOpen _).measure_lt_top
            (isCompactOperator_orthotopeOpen le_rfl _)
            (isCompactOperator_orthotopeOpen hd a') l
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hexp_le : (1 : ℝ) / ((1 + d : ℕ) : ℝ) ≤ (1 : ℝ) / (d : ℝ) :=
          one_div_le_one_div_of_le hd_pos (by exact_mod_cast (by omega : d ≤ 1 + d))
        have hrpow_le :
            ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤
              ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((1 + d : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hlk_pos hlk_le_one hexp_le
        have hinv_sqrt_le :
            1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω' l) ≤
              1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l) :=
          one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt hμ_le)
        have hS'_le :
            ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
                (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω' l)) ≤ S :=
          mul_le_mul hrpow_le hinv_sqrt_le (by positivity) (by positivity)
        refine ⟨k', fun i ↦ TauCeti.PDE.prodOpen I₀ (Ω'i i), hk', ?_, ?_⟩
        · rw [orthotopeOpen_one_add_eq_prodOpen a]
          exact hP'.prodOpen_orthotopeOpen_left hb_pos
        · intro i
          have hΩ'i_bdd : IsBounded (Ω'i i : Set (EuclideanSpace ℝ (Fin d))) :=
            (isBoundedConvexDomain_iff.mp
              (hP'.part_isBoundedConvexDomain (Convex.isBounded_orthotopeOpen a') i)).2.2
          have hD_le :
              Metric.diam (Ω'i i : Set (EuclideanSpace ℝ (Fin d))) ≤
                partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2) * S := by
            have h1 := hdiam' i
            rw [mul_assoc (partitionDiamConst * (d : ℝ) ^ ((3 : ℝ) / 2))] at h1
            exact h1.trans
              (mul_le_mul_of_nonneg_left hS'_le
                (mul_nonneg partitionDiamConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg d) _)))
          exact ((diam_prodOpen_orthotopeOpen_left_le b hΩ'i_bdd).trans
            (case_one_pythagorean_bound hd hb_pos hS_pos Metric.diam_nonneg hb_le hD_le)).trans_eq
            (by dsimp [S]; ring)
      · have ha_gt : ∀ idx : Fin (1 + d), 2 * r < a idx := by
          intro idx
          have h0_le : Fin.castAdd d (0 : Fin 1) ≤ idx := Fin.zero_le idx
          exact hb_gt.trans_le (hmono h0_le)
        obtain ⟨k', pts, _, _, _, hvol_pack, hP_vor, hdiam_vor⟩ :=
          exists_voronoi_convexPartition_orthotopeOpen hn hr_pos ha_gt
        refine ⟨k', openVoronoiCell Ω pts, ?_, hP_vor, ?_⟩
        · have hpack := card_mul_le_of_volume_pack_kroeger hn ha (q := l) r hvol_pack
          have hlk_rpow_pow :
              (((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((1 + d : ℕ) : ℝ))) ^ (1 + d) =
                (l : ℝ) / (k : ℝ) := by
            rw [← Real.rpow_natCast _ (1 + d), ← Real.rpow_mul hlk_pos.le,
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
          have hrsμ :
              (r * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l)) ^ (1 + d) =
                (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ) / (k : ℝ) := by
            have h1 :
                r * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l) =
                  (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) *
                    (((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((1 + d : ℕ) : ℝ))) := by
              dsimp [r, S]
              field_simp [hsqrt_pos.ne']
            rw [h1, mul_pow, hlk_rpow_pow, mul_div_assoc]
          change (k' : ℝ) *
              (r * Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l)) ^ (1 + d) ≤
            (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ) at hpack
          rw [hrsμ] at hpack
          have hmul_k :
              (k' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ)) ≤
                (k : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right hpack hk_pos.le
            have hlhs :
                (k' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ) /
                    (k : ℝ)) * (k : ℝ) =
                  (k' : ℝ) * ((kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ)) := by
              field_simp [hk_pos.ne']
            rw [hlhs] at h1
            linarith
          have hfac_pos :
              0 < (kroegerPackingConst * ((1 + d : ℕ) : ℝ)) ^ (1 + d) * (l : ℝ) :=
            mul_pos (pow_pos (mul_pos kroegerPackingConst_pos hn_pos) _) hl_pos
          exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul_k hfac_pos)
        · intro i
          calc
            Metric.diam (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin (1 + d))))
              ≤ 2 * (2 + Real.sqrt ((1 + d : ℕ) : ℝ)) * r := hdiam_vor i
            _ = (2 * (2 + Real.sqrt ((1 + d : ℕ) : ℝ)) * kroegerPackingConst *
                  ((1 + d : ℕ) : ℝ)) * S := by
                dsimp [r]
                ring
            _ ≤ partitionDiamConst * ((1 + d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * S :=
                mul_le_mul_of_nonneg_right (voronoi_diam_factor_le_partitionDiamConst hn)
                  hS_pos.le
            _ = partitionDiamConst * ((1 + d : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
                  ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((1 + d : ℕ) : ℝ)) *
                  (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l)) := by
                dsimp [S]
                ring

/-- Lower-index convex partition bound for Euclidean orthotopes: for `1 ≤ n`, any orthotope `Ω`
in `ℝ^n`, and any `1 ≤ l ≤ k`, there exists a convex partition `Ωi : Fin k' → Opens ℝ^n` of `Ω`
with `k' ≤ k` and
`diam(Ωi i) ≤ partitionDiamConst * n^{3/2} * (l / k)^{1/n} * (1 / √(μ_l(Ω)))`. -/
theorem orthotope_convexPartition_lower {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsOrthotope Ω)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    ∃ (k' : ℕ) (Ωi : Fin k' → Opens (EuclideanSpace ℝ (Fin n))),
      k' ≤ k ∧
      IsConvexPartition Ω Ωi ∧
      ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
        partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) *
          (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l)) := by
  obtain ⟨e, a, ha, hmono, heq⟩ := hΩ.exists_sorted_orthotopeOpen
  obtain ⟨k', Bi, hk', hP, hdiam⟩ := orthotopeOpen_convexPartition_lower_sorted hn ha hmono hl hkl
  have hmap_symm : TauCeti.PDE.mapOpen e.symm (Convex.orthotopeOpen a) = Ω := by
    rw [← heq]
    ext x
    simp [TauCeti.PDE.coe_mapOpen, Set.image_image]
  refine ⟨k', fun i ↦ TauCeti.PDE.mapOpen e.symm (Bi i), hk', ?_, ?_⟩
  · rw [← hmap_symm]
    exact hP.mapOpen e.symm
  · intro i
    have hdiam_eq :
        Metric.diam (TauCeti.PDE.mapOpen e.symm (Bi i) : Set (EuclideanSpace ℝ (Fin n))) =
          Metric.diam (Bi i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [TauCeti.PDE.coe_mapOpen, e.symm.isometry.diam_image]
    have hμ_eq :
        TauCeti.PDE.neumannEigenvalue (Convex.orthotopeOpen a) l =
          TauCeti.PDE.neumannEigenvalue Ω l := by
      rw [← heq, TauCeti.PDE.neumannEigenvalue_mapOpen]
    rw [hdiam_eq, ← hμ_eq]
    exact hdiam i

/-- Existential universal-constant form of the lower-index convex partition theorem for Euclidean
orthotopes. -/
theorem exists_const_orthotope_convexPartition_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}, IsOrthotope Ω →
      ∀ {k l : ℕ}, 1 ≤ l → l ≤ k →
        ∃ (k' : ℕ) (Ωi : Fin k' → Opens (EuclideanSpace ℝ (Fin n))),
          k' ≤ k ∧
          IsConvexPartition Ω Ωi ∧
          ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤
            c * (n : ℝ) ^ ((3 : ℝ) / 2) *
              ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) *
              (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue Ω l)) :=
  ⟨partitionDiamConst, partitionDiamConst_pos,
    fun {_} hn {_} hΩ {_ _} hl hkl ↦ orthotope_convexPartition_lower hn hΩ hl hkl⟩

end Papers.arxiv_2603_16135

end
