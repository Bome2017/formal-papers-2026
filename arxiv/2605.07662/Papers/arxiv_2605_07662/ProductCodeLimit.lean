module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2605_07662.HarmonicLowerBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Direction-Preserving Number Representations: Product Code Limits and Unmatched Scalars

Formalization of the complementary cosine covering objective `\alpha_n(A)`, the canonical
floating-point family covering objective `F^{\mathrm{fp}}_{n,b}`, the high-dimensional limit
`\lim_{n \to \infty} F_n(A) = \pi / 2`, and the unmatched-scalar invariance lemma equating
two's-complement alphabets with symmetric fixed-point alphabets (Section VII and Appendix D of
`arXiv:2605.07662v1`).

## Main declarations

* `Papers.arxiv_2605_07662.prodCosCovObj` (`prodCosCovObj_def`, `prodCosCovObj_mem_Icc`,
  `prodCovObj_eq_arccos_prodCosCovObj`, `cos_prodCovObj_eq_prodCosCovObj`, `prodCosCovObj_mono`,
  `cos_bestProdCovObj_eq_sSup`): complementary cosine covering objective `\alpha_n(A)`.
* `Papers.arxiv_2605_07662.fpBestCovObj` (`fpBestCovObj_def`, `fpBestCovObj_eq_inf'`,
  `cos_fpBestCovObj_eq_sup'`, `cos_fpBestCovObj_le_of_forall`): optimal `b`-bit canonical
  floating-point product code covering objective `F^{\mathrm{fp}}_{n,b}`.
* `Papers.arxiv_2605_07662.prodCovObj_le_pi_div_two_of_pos_neg`,
  `Papers.arxiv_2605_07662.tendsto_prodCovObj_pi_div_two`, and
  `Papers.arxiv_2605_07662.pi_div_two_le_liminf_prodCovObj_of_single_sign`: asymptotic limit
  `F_n(A) \to \pi / 2` for mixed-sign alphabets and `\pi / 2` lower bound for single-sign
  alphabets.
* `Papers.arxiv_2605_07662.prodCovObj_insert_of_neg_mem`,
  `Papers.arxiv_2605_07662.prodCovObj_int4_eq_e1m2`, and
  `Papers.arxiv_2605_07662.prodCovObj_twos_complement_eq_fp_one`: unmatched-scalar invariance
  `F_n(B \cup \{a\}) = F_n(B)` and equivalence of two's-complement and fixed-point coverage.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Section VII:
    `prodCosCovObj`, `cos_bestProdCovObj_eq_sSup`, `fpBestCovObj`,
    `cos_fpBestCovObj_eq_sup'`, `prodCovObj_int4_eq_e1m2`,
    `prodCovObj_twos_complement_eq_fp_one`.
  - Appendix D: `prodCovObj_le_pi_div_two_of_pos_neg`,
    `tendsto_prodCovObj_pi_div_two`, `pi_div_two_le_liminf_prodCovObj_of_single_sign`.
  - Appendix D: `prodCovObj_insert_of_neg_mem`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_07662

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  simp at h0

/-! ### 1. Complementary Cosine Objective and Floating-Point Family -/

section CosineAndFloatingPoint

/-- Complementary product code covering objective `\alpha_n(A) = \cos F_n(A)`, defined as
`InnerProductGeometry.sphericalCosCovRad (prodDirSet n A)`. -/
noncomputable def prodCosCovObj (n : ℕ) (A : Finset ℝ) : ℝ :=
  InnerProductGeometry.sphericalCosCovRad (prodDirSet n A)

/-- Definitional unfolding of `prodCosCovObj`. -/
theorem prodCosCovObj_def (n : ℕ) (A : Finset ℝ) :
    prodCosCovObj n A = InnerProductGeometry.sphericalCosCovRad (prodDirSet n A) := by
  rfl

/-- For `1 ≤ n`, `prodCosCovObj n A` lies in `[-1, 1]`. -/
theorem prodCosCovObj_mem_Icc {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) :
    prodCosCovObj n A ∈ Set.Icc (-1 : ℝ) 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact InnerProductGeometry.sphericalCosCovRad_mem_Icc (prodDirSet n A)

/-- For `1 ≤ n`, `prodCovObj n A = Real.arccos (prodCosCovObj n A)`. -/
theorem prodCovObj_eq_arccos_prodCosCovObj {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) :
    prodCovObj n A = Real.arccos (prodCosCovObj n A) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [prodCovObj_def, prodCosCovObj_def]
  exact InnerProductGeometry.sphericalCovRad_eq_arccos_sphericalCosCovRad (prodDirSet n A)

/-- For `1 ≤ n`, `Real.cos (prodCovObj n A) = prodCosCovObj n A`. -/
@[simp]
theorem cos_prodCovObj_eq_prodCosCovObj {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) :
    Real.cos (prodCovObj n A) = prodCosCovObj n A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [prodCovObj_def, prodCosCovObj_def]
  exact InnerProductGeometry.cos_sphericalCovRad_eq_sphericalCosCovRad (prodDirSet n A)

/-- Enlarging the scalar alphabet does not decrease `prodCosCovObj`. -/
theorem prodCosCovObj_mono {n : ℕ} (hn : 1 ≤ n) {A B : Finset ℝ} (hAB : A ⊆ B) :
    prodCosCovObj n A ≤ prodCosCovObj n B := by
  rw [← cos_prodCovObj_eq_prodCosCovObj hn A, ← cos_prodCovObj_eq_prodCosCovObj hn B]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (prodCovObj_nonneg hn B) (prodCovObj_le_pi hn A)
    (prodCovObj_mono hAB)

/-- Pointwise upper bound on `prodCosCovObj n A` at any unit vector `u`. -/
theorem prodCosCovObj_le_sphericalMaxInner {n : ℕ} (A : Finset ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    prodCosCovObj n A ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n A) u := by
  rw [prodCosCovObj_def, InnerProductGeometry.sphericalCosCovRad_def]
  refine ciInf_le ⟨-1, Set.forall_mem_range.2 fun v ↦ ?_⟩ u
  exact (InnerProductGeometry.sphericalMaxInner_mem_Icc (prodDirSet n A) v).1

/-- Lower bound characterization for `prodCosCovObj n A`. -/
theorem le_prodCosCovObj_iff {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) {t : ℝ} :
    t ≤ prodCosCovObj n A ↔
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        t ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n A) u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  obtain ⟨e₀, _⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨⟨‖e₀‖⁻¹ • e₀, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ‹e₀ ≠ 0›)])⟩⟩
  rw [prodCosCovObj_def, InnerProductGeometry.sphericalCosCovRad_def]
  exact le_ciInf_iff ⟨-1, Set.forall_mem_range.2 fun v ↦
    (InnerProductGeometry.sphericalMaxInner_mem_Icc (prodDirSet n A) v).1⟩

/-- Characterization of `sphericalMaxInner (prodDirSet n A) u ≤ t` over nonzero `A`-valued
vectors. -/
theorem sphericalMaxInner_prodDirSet_le_iff {n : ℕ} (A : Finset ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : -1 ≤ t) :
    InnerProductGeometry.sphericalMaxInner (prodDirSet n A) u ≤ t ↔
      ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, x i ∈ A) → x ≠ 0 →
        ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖ ≤ t := by
  rw [InnerProductGeometry.sphericalMaxInner_def]
  constructor
  · intro h x hxA hx0
    have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖x‖⁻¹ • x, hmem⟩
    have hc : c ∈ prodDirSet n A := (mem_prodDirSet n A c).2 ⟨x, hxA, hx0, rfl⟩
    have hcs : ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ t := by
      refine le_trans (le_csSup ?_ (Set.mem_insert_of_mem (-1 : ℝ)
        (Set.mem_image_of_mem
          (fun c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ) hc))) h
      exact ⟨1, fun y hy ↦ by
        rcases hy with rfl | ⟨d, _, rfl⟩
        · norm_num
        · have hle := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n))
            (d : EuclideanSpace ℝ (Fin n))
          rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere d, mul_one] at hle
          exact (le_abs_self _).trans hle⟩
    simpa [c, real_inner_smul_right, inv_mul_eq_div] using hcs
  · intro h
    refine csSup_le (Set.insert_nonempty _ _) fun y hy ↦ ?_
    rcases hy with rfl | ⟨c, hc, rfl⟩
    · exact ht
    · obtain ⟨x, hxA, hx0, hxc⟩ := (mem_prodDirSet n A c).1 hc
      have hx := h x hxA hx0
      simpa [← hxc, real_inner_smul_right, inv_mul_eq_div] using hx

/-- `Real.cos (bestProdCovObj n q)` equals the supremum of `\alpha_n(A)` over all `q`-element
scalar alphabets `A`. -/
theorem cos_bestProdCovObj_eq_sSup {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    Real.cos (bestProdCovObj n q) =
      sSup {r : ℝ | ∃ A : Finset ℝ, IsScalarAlphabet q A ∧ prodCosCovObj n A = r} := by
  let A₀ : Finset ℝ := (Finset.range q).image Nat.cast
  have hA₀ : IsScalarAlphabet q A₀ := by
    rw [isScalarAlphabet_iff, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]
  let T : Set ℝ := {r : ℝ | ∃ A : Finset ℝ, IsScalarAlphabet q A ∧ prodCosCovObj n A = r}
  have hTne : T.Nonempty := ⟨prodCosCovObj n A₀, ⟨A₀, hA₀, rfl⟩⟩
  have hTbdd : BddAbove T := ⟨1, fun _ ⟨A, _, hr⟩ ↦ hr ▸ (prodCosCovObj_mem_Icc hn A).2⟩
  refine le_antisymm ?_ ?_
  · set M : ℝ := sSup T
    have hM_mem : M ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, csSup_le hTne fun _ ⟨A, _, hr⟩ ↦ hr ▸ (prodCosCovObj_mem_Icc hn A).2⟩
      exact (prodCosCovObj_mem_Icc hn A₀).1.trans (le_csSup hTbdd ⟨A₀, hA₀, rfl⟩)
    have harccos_le : Real.arccos M ≤ bestProdCovObj n q := by
      refine le_bestProdCovObj hq fun A hA ↦ ?_
      have hleM : prodCosCovObj n A ≤ M := le_csSup hTbdd ⟨A, hA, rfl⟩
      rw [prodCovObj_eq_arccos_prodCosCovObj hn A]
      exact Real.arccos_le_arccos hleM
    have hcos_le : Real.cos (bestProdCovObj n q) ≤ Real.cos (Real.arccos M) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg M)
        (bestProdCovObj_le_pi hn q) harccos_le
    rwa [Real.cos_arccos hM_mem.1 hM_mem.2] at hcos_le
  · refine csSup_le hTne ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [← cos_prodCovObj_eq_prodCosCovObj hn A]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (bestProdCovObj_nonneg hn q)
      (prodCovObj_le_pi hn A) (bestProdCovObj_le hA)

/-- The best product code covering objective `F^{\mathrm{fp}}_{n,b}` over all canonical `b`-bit
floating-point alphabets `\Phi_{e,t}` with `e ≥ 1` and `1 + e + t = b`. -/
noncomputable def fpBestCovObj (n b : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ e t : ℕ, 1 ≤ e ∧ 1 + e + t = b ∧ prodCovObj n (fpAlphabet e t) = r}

/-- Definitional unfolding of `fpBestCovObj`. -/
theorem fpBestCovObj_def (n b : ℕ) :
    fpBestCovObj n b =
      sInf {r : ℝ | ∃ e t : ℕ, 1 ≤ e ∧ 1 + e + t = b ∧ prodCovObj n (fpAlphabet e t) = r} := by
  rfl

/-- For `b ≥ 2`, `fpBestCovObj n b` is the finite minimum of
`prodCovObj n (fpAlphabet e (b - 1 - e))` over `1 ≤ e ≤ b - 1`. -/
theorem fpBestCovObj_eq_inf' (n : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    fpBestCovObj n b =
      (Finset.Icc 1 (b - 1)).inf' (Finset.nonempty_Icc.2 (by omega))
        (fun e ↦ prodCovObj n (fpAlphabet e (b - 1 - e))) := by
  have hne : (Finset.Icc 1 (b - 1)).Nonempty := Finset.nonempty_Icc.2 (by omega)
  let f : ℕ → ℝ := fun e ↦ prodCovObj n (fpAlphabet e (b - 1 - e))
  rw [fpBestCovObj_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_mem_eq_inf' hne f
    rw [Finset.mem_Icc] at he₀
    rw [hmin]
    refine csInf_le ⟨0, ?_⟩ ⟨e₀, b - 1 - e₀, he₀.1, by omega, rfl⟩
    · rintro r ⟨e, t, _, _, rfl⟩
      rcases n with _ | n
      · have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
          ⟨fun x ↦ by
            have hn := mem_sphere_zero_iff_norm.1 x.2
            rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hn
            exact zero_ne_one hn⟩
        simp [prodCovObj_def, InnerProductGeometry.sphericalCovRad_def]
      · exact prodCovObj_nonneg (Nat.succ_pos n) _
  · refine le_csInf ⟨f 1, ⟨1, b - 1 - 1, le_rfl, by omega, rfl⟩⟩ ?_
    rintro r ⟨e, t, he, het, rfl⟩
    have ht_eq : t = b - 1 - e := by omega
    subst ht_eq
    exact Finset.inf'_le f (Finset.mem_Icc.2 ⟨he, by omega⟩)

/-- For `n ≥ 1` and `b ≥ 2`, `0 ≤ fpBestCovObj n b`. -/
theorem fpBestCovObj_nonneg {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    0 ≤ fpBestCovObj n b := by
  rw [fpBestCovObj_eq_inf' n hb]
  obtain ⟨e, _, hmin⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.Icc 1 (b - 1)) (Finset.nonempty_Icc.2 (by omega))
    (fun e ↦ prodCovObj n (fpAlphabet e (b - 1 - e)))
  rw [hmin]
  exact prodCovObj_nonneg hn _

/-- For `n ≥ 1` and `b ≥ 2`, `fpBestCovObj n b ≤ π`. -/
theorem fpBestCovObj_le_pi {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    fpBestCovObj n b ≤ Real.pi := by
  rw [fpBestCovObj_eq_inf' n hb]
  obtain ⟨e, _, hmin⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.Icc 1 (b - 1)) (Finset.nonempty_Icc.2 (by omega))
    (fun e ↦ prodCovObj n (fpAlphabet e (b - 1 - e)))
  rw [hmin]
  exact prodCovObj_le_pi hn _

/-- For `n ≥ 1` and `b ≥ 2`, `Real.cos (fpBestCovObj n b)` equals the finite maximum of
`prodCosCovObj n (fpAlphabet e (b - 1 - e))` over `1 ≤ e ≤ b - 1`. -/
theorem cos_fpBestCovObj_eq_sup' {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    Real.cos (fpBestCovObj n b) =
      (Finset.Icc 1 (b - 1)).sup' (Finset.nonempty_Icc.2 (by omega))
        (fun e ↦ prodCosCovObj n (fpAlphabet e (b - 1 - e))) := by
  have hne : (Finset.Icc 1 (b - 1)).Nonempty := Finset.nonempty_Icc.2 (by omega)
  let f : ℕ → ℝ := fun e ↦ prodCovObj n (fpAlphabet e (b - 1 - e))
  let g : ℕ → ℝ := fun e ↦ prodCosCovObj n (fpAlphabet e (b - 1 - e))
  obtain ⟨e₁, he₁, hmin⟩ := Finset.exists_mem_eq_inf' hne f
  obtain ⟨e₂, he₂, hmax⟩ := Finset.exists_mem_eq_sup' hne g
  rw [fpBestCovObj_eq_inf' n hb]
  refine le_antisymm ?_ ?_
  · rw [hmin, hmax]
    have hg1 : Real.cos (f e₁) = g e₁ := cos_prodCovObj_eq_prodCosCovObj hn _
    rw [hg1, ← hmax]
    exact Finset.le_sup' g he₁
  · rw [hmax]
    have hinf_nonneg : 0 ≤ (Finset.Icc 1 (b - 1)).inf' hne f := by
      rw [hmin]
      exact prodCovObj_nonneg hn _
    have hcos_le : Real.cos (f e₂) ≤ Real.cos (Finset.Icc 1 (b - 1) |>.inf' hne f) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hinf_nonneg
        (prodCovObj_le_pi hn _) (Finset.inf'_le f he₂)
    simpa only [g, f, cos_prodCovObj_eq_prodCosCovObj hn] using hcos_le

/-- If every canonical `b`-bit floating-point split `(e, t)` satisfies
`prodCosCovObj n (fpAlphabet e t) ≤ B`, then `Real.cos (fpBestCovObj n b) ≤ B`. -/
theorem cos_fpBestCovObj_le_of_forall {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) {B : ℝ}
    (hB : ∀ e t : ℕ, 1 ≤ e → 1 + e + t = b → prodCosCovObj n (fpAlphabet e t) ≤ B) :
    Real.cos (fpBestCovObj n b) ≤ B := by
  rw [cos_fpBestCovObj_eq_sup' hn hb, Finset.sup'_le_iff]
  intro e he
  rw [Finset.mem_Icc] at he
  exact hB e (b - 1 - e) he.1 (by omega)

end CosineAndFloatingPoint

/-! ### 2. Product Code Coverage in the High-Dimensional Limit -/

section ProductCodeLimit

/-- If `A` contains both a strictly positive and a strictly negative scalar, then `prodCovObj n A`
is at most `π / 2` for every `n ≥ 1`. -/
theorem prodCovObj_le_pi_div_two_of_pos_neg {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0) :
    prodCovObj n A ≤ Real.pi / 2 := by
  obtain ⟨a, haA, ha0⟩ := hpos
  obtain ⟨b, hbA, hb0⟩ := hneg
  let xPos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ a)
  let xNeg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ b)
  have hxPos0 : xPos ≠ 0 := fun h ↦ ha0.ne' (congrArg (· ⟨0, hn⟩) h)
  have hxNeg0 : xNeg ≠ 0 := fun h ↦ hb0.ne (congrArg (· ⟨0, hn⟩) h)
  have hnormPos : ‖xPos‖⁻¹ • xPos ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hxPos0)]
  have hnormNeg : ‖xNeg‖⁻¹ • xNeg ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hxNeg0)]
  let cPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖xPos‖⁻¹ • xPos, hnormPos⟩
  let cNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖xNeg‖⁻¹ • xNeg, hnormNeg⟩
  have hcPos : cPos ∈ prodDirSet n A := (mem_prodDirSet n A cPos).2 ⟨xPos, fun _ ↦ haA, hxPos0, rfl⟩
  have hcNeg : cNeg ∈ prodDirSet n A := (mem_prodDirSet n A cNeg).2 ⟨xNeg, fun _ ↦ hbA, hxNeg0, rfl⟩
  have hcNeg_eq : (cNeg : EuclideanSpace ℝ (Fin n)) = -(cPos : EuclideanSpace ℝ (Fin n)) := by
    have hx_eq : xNeg = (b / a) • xPos := by
      ext i
      change b = (b / a) * a
      rw [div_mul_cancel₀ b ha0.ne']
    have hdiv_neg : b / a < 0 := div_neg_of_neg_of_pos hb0 ha0
    have hba : -(b / a)⁻¹ * (b / a) = -1 := by
      rw [neg_mul, inv_mul_cancel₀ hdiv_neg.ne]
    change ‖xNeg‖⁻¹ • xNeg = -(‖xPos‖⁻¹ • xPos)
    rw [hx_eq, norm_smul, Real.norm_of_nonpos hdiv_neg.le, mul_inv_rev, smul_smul, inv_neg,
      mul_assoc, hba, mul_neg_one, neg_smul]
  have hcos_nonneg : 0 ≤ prodCosCovObj n A := by
    rw [le_prodCosCovObj_iff hn A]
    intro u
    have hinner_ge : ∀ c ∈ prodDirSet n A,
        ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
          InnerProductGeometry.sphericalMaxInner (prodDirSet n A) u := by
      intro c hc
      rw [InnerProductGeometry.sphericalMaxInner_def]
      refine le_csSup ⟨1, fun y hy ↦ ?_⟩ (Set.mem_insert_of_mem (-1 : ℝ)
        (Set.mem_image_of_mem
          (fun c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ) hc))
      rcases hy with rfl | ⟨d, _, rfl⟩
      · norm_num
      · have hle := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n))
          (d : EuclideanSpace ℝ (Fin n))
        rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere d, mul_one] at hle
        exact (le_abs_self _).trans hle
    have h1 := hinner_ge cPos hcPos
    have h2 := hinner_ge cNeg hcNeg
    rw [hcNeg_eq, inner_neg_right] at h2
    linarith [le_total 0 ⟪(u : EuclideanSpace ℝ (Fin n)), (cPos : EuclideanSpace ℝ (Fin n))⟫_ℝ]
  rw [prodCovObj_eq_arccos_prodCosCovObj hn A, ← Real.arccos_zero]
  exact Real.arccos_le_arccos hcos_nonneg

/-- **Product code coverage in the limit** (mixed-sign case): if `A` contains both a strictly
positive and a strictly negative element, then `prodCovObj n A → π / 2` as `n → ∞`. -/
theorem tendsto_prodCovObj_pi_div_two {A : Finset ℝ}
    (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0) :
    Filter.Tendsto (fun n ↦ prodCovObj n A) Filter.atTop (nhds (Real.pi / 2)) := by
  let q : ℕ := A.card
  have hA : IsScalarAlphabet q A := (isScalarAlphabet_iff q A).2 rfl
  let lb : ℕ → ℝ := fun n ↦
    Real.arccos (min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n)))
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((q / 2 : ℕ) : ℝ) / harmonicNum n)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_harmonicNum_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))
      Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto).comp hdiv
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h
  have hmin : Filter.Tendsto
      (fun n : ℕ ↦ min (1 : ℝ) (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n)))
      Filter.atTop (nhds 0) := by
    simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hsqrt
  have hlb : Filter.Tendsto lb Filter.atTop (nhds (Real.pi / 2)) := by
    have h := (Real.continuous_arccos.continuousAt.tendsto).comp hmin
    simpa only [lb, Function.comp_def, Real.arccos_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩
    exact q_uniform_harmonic_bound hA hn
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    exact prodCovObj_le_pi_div_two_of_pos_neg hn hpos hneg

/-- **Product code coverage in the limit** (single-sign case): if `minSignCount A = 0`, then
`π / 2 ≤ Filter.liminf (fun n ↦ prodCovObj n A) Filter.atTop`. -/
theorem pi_div_two_le_liminf_prodCovObj_of_single_sign {A : Finset ℝ}
    (hA : minSignCount A = 0) :
    Real.pi / 2 ≤ Filter.liminf (fun n ↦ prodCovObj n A) Filter.atTop := by
  refine Filter.le_liminf_of_le ?_ (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  · refine ⟨Real.pi, fun a ha ↦ ?_⟩
    obtain ⟨n, hn1, hn2⟩ :=
      ((Filter.eventually_atTop.2 ⟨1, fun n hn ↦ prodCovObj_le_pi hn A⟩).and
        (Filter.eventually_map.1 ha)).exists
    exact hn2.trans hn1
  · exact single_sign_prodCovObj_ge_pi_div_two hA hn

end ProductCodeLimit

/-! ### 3. Unmatched-Scalar Invariance and Two's Complement Equivalence -/

section UnmatchedScalar

private noncomputable def absSphereVec {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 (fun i : Fin n ↦ |(u : EuclideanSpace ℝ (Fin n)) i|),
    mem_sphere_zero_iff_norm.2 (by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ |(u : EuclideanSpace ℝ (Fin n)) i|)‖ ^ 2 =
          ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hnorm : ‖WithLp.toLp 2 (fun i : Fin n ↦ |(u : EuclideanSpace ℝ (Fin n)) i|)‖ =
          ‖(u : EuclideanSpace ℝ (Fin n))‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
      rw [hnorm, norm_eq_of_mem_sphere u])⟩

private lemma sphericalMaxInner_absSphereVec {n : ℕ} {B : Finset ℝ}
    (hsym : ∀ b ∈ B, -b ∈ B) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    InnerProductGeometry.sphericalMaxInner (prodDirSet n B) (absSphereVec u) =
      InnerProductGeometry.sphericalMaxInner (prodDirSet n B) u := by
  let sgn : Fin n → ℝ := fun i ↦ if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then 1 else -1
  have hsgn_abs : ∀ i : Fin n, sgn i * (u : EuclideanSpace ℝ (Fin n)) i =
      |(u : EuclideanSpace ℝ (Fin n)) i| := by
    intro i
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsgn_sq : ∀ i : Fin n, (sgn i) ^ 2 = 1 := by
    intro i
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hflip : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, x i ∈ B) → x ≠ 0 →
      ∃ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ B) ∧ y ≠ 0 ∧
        ‖y‖ = ‖x‖ ∧
        ⟪(absSphereVec u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ =
          ⟪(u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ ∧
        ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ =
          ⟪(absSphereVec u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by
    intro x hxB hx0
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ sgn i * x i)
    have hyB : ∀ i, y i ∈ B := by
      intro i
      change sgn i * x i ∈ B
      dsimp only [sgn]
      split_ifs
      · simpa using hxB i
      · simpa using hsym (x i) (hxB i)
    have hy_norm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |(sgn i * x i)| ^ 2 = |x i| ^ 2
      rw [abs_mul, mul_pow, show |sgn i| ^ 2 = (sgn i) ^ 2 by exact sq_abs _, hsgn_sq i, one_mul]
    have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).1 hy_norm_sq
    have hy0 : y ≠ 0 := by
      rw [← norm_ne_zero_iff, hy_norm, norm_ne_zero_iff]
      exact hx0
    have h1 : ⟪(absSphereVec u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ =
        ⟪(u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x i * |(u : EuclideanSpace ℝ (Fin n)) i| =
        (sgn i * x i) * (u : EuclideanSpace ℝ (Fin n)) i
      rw [← hsgn_abs i]
      ring
    have h2 : ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ =
        ⟪(absSphereVec u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x i * (u : EuclideanSpace ℝ (Fin n)) i =
        (sgn i * x i) * |(u : EuclideanSpace ℝ (Fin n)) i|
      rw [← hsgn_abs i]
      have hmul : sgn i * sgn i = 1 := by simpa [sq] using hsgn_sq i
      calc x i * (u : EuclideanSpace ℝ (Fin n)) i
          = x i * (sgn i * sgn i) * (u : EuclideanSpace ℝ (Fin n)) i := by rw [hmul, mul_one]
        _ = (sgn i * x i) * (sgn i * (u : EuclideanSpace ℝ (Fin n)) i) := by ring
    exact ⟨y, hyB, hy0, hy_norm, h1, h2⟩
  refine le_antisymm ?_ ?_
  · rw [sphericalMaxInner_prodDirSet_le_iff B (absSphereVec u)
        (InnerProductGeometry.sphericalMaxInner_mem_Icc (prodDirSet n B) u).1]
    intro x hxB hx0
    obtain ⟨y, hyB, hy0, hynorm, hinner, _⟩ := hflip x hxB hx0
    rw [hinner, ← hynorm]
    have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖y‖⁻¹ • y, hmem⟩
    have hc : c ∈ prodDirSet n B := (mem_prodDirSet n B c).2 ⟨y, hyB, hy0, rfl⟩
    have hle : ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
        InnerProductGeometry.sphericalMaxInner (prodDirSet n B) u := by
      rw [InnerProductGeometry.sphericalMaxInner_def]
      refine le_csSup ⟨1, fun z hz ↦ ?_⟩ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc))
      rcases hz with rfl | ⟨d, _, rfl⟩
      · norm_num
      · have hbd := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n))
          (d : EuclideanSpace ℝ (Fin n))
        rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere d, mul_one] at hbd
        exact (le_abs_self _).trans hbd
    simpa [c, real_inner_smul_right, inv_mul_eq_div] using hle
  · rw [sphericalMaxInner_prodDirSet_le_iff B u
        (InnerProductGeometry.sphericalMaxInner_mem_Icc (prodDirSet n B) (absSphereVec u)).1]
    intro x hxB hx0
    obtain ⟨y, hyB, hy0, hynorm, _, hinner⟩ := hflip x hxB hx0
    rw [hinner, ← hynorm]
    have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖y‖⁻¹ • y, hmem⟩
    have hc : c ∈ prodDirSet n B := (mem_prodDirSet n B c).2 ⟨y, hyB, hy0, rfl⟩
    have hle : ⟪(absSphereVec u : EuclideanSpace ℝ (Fin n)),
          (c : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
        InnerProductGeometry.sphericalMaxInner (prodDirSet n B) (absSphereVec u) := by
      rw [InnerProductGeometry.sphericalMaxInner_def]
      refine le_csSup ⟨1, fun z hz ↦ ?_⟩ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc))
      rcases hz with rfl | ⟨d, _, rfl⟩
      · norm_num
      · have hbd := abs_real_inner_le_norm (absSphereVec u : EuclideanSpace ℝ (Fin n))
          (d : EuclideanSpace ℝ (Fin n))
        rw [norm_eq_of_mem_sphere (absSphereVec u), norm_eq_of_mem_sphere d, mul_one] at hbd
        exact (le_abs_self _).trans hbd
    simpa [c, real_inner_smul_right, inv_mul_eq_div] using hle

/-- **Unmatched scalar lemma**: adjoining a single scalar `a` to a nontrivial sign-symmetric
finite alphabet `B` containing `0` does not change the product code covering objective `F_n(B)`. -/
theorem prodCovObj_insert_of_neg_mem {n : ℕ} (hn : 2 ≤ n) {B : Finset ℝ}
    (h0 : (0 : ℝ) ∈ B) (hsym : ∀ b ∈ B, -b ∈ B) (hne : ∃ b ∈ B, b ≠ 0) (a : ℝ) :
    prodCovObj n (insert a B) = prodCovObj n B := by
  by_cases haB : a ∈ B
  · rw [Finset.insert_eq_of_mem haB]
  have hn1 : 1 ≤ n := by omega
  have ha0 : a ≠ 0 := fun h ↦ haB (h ▸ h0)
  have hle : prodCovObj n (insert a B) ≤ prodCovObj n B :=
    prodCovObj_mono (Finset.subset_insert a B)
  refine le_antisymm hle ?_
  rw [prodCovObj_eq_arccos_prodCosCovObj hn1 B, prodCovObj_eq_arccos_prodCosCovObj hn1 (insert a B)]
  refine Real.arccos_le_arccos ?_
  rw [le_prodCosCovObj_iff hn1 B]
  intro u
  let v := absSphereVec u
  have hv_nn : ∀ i : Fin n, 0 ≤ (v : EuclideanSpace ℝ (Fin n)) i := fun i ↦ abs_nonneg _
  let s : ℝ := if 0 < a then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsa : s * a = |a| := by
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ha0)]
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨(-s) • (v : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, hs_abs, one_mul, norm_eq_of_mem_sphere v])⟩
  have hB_nonneg : 0 ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w := by
    obtain ⟨b, hbB, hb0⟩ := hne
    let bpos : ℝ := |b|
    have hbpos_mem : bpos ∈ B := by
      dsimp only [bpos]
      rcases le_total 0 b with hb | hb
      · rwa [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb]
        exact hsym b hbB
    have hbpos_gt : 0 < bpos := abs_pos.2 hb0
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (-s) * bpos)
    have hyB : ∀ i, y i ∈ B := by
      intro i
      change (-s) * bpos ∈ B
      dsimp only [s]
      split_ifs
      · simpa using hsym bpos hbpos_mem
      · simpa using hbpos_mem
    have hy0 : y ≠ 0 := by
      intro h
      have h0' := congrArg (· ⟨0, hn1⟩) h
      have hne0 : (-s) * bpos ≠ 0 :=
        mul_ne_zero (by dsimp only [s]; split_ifs <;> norm_num) hbpos_gt.ne'
      exact hne0 h0'
    have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖y‖⁻¹ • y, hmem⟩
    have hc : c ∈ prodDirSet n B := (mem_prodDirSet n B c).2 ⟨y, hyB, hy0, rfl⟩
    have hinner_nn : 0 ≤ ⟪(w : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      change 0 ≤ ⟪(-s) • (v : EuclideanSpace ℝ (Fin n)), ‖y‖⁻¹ • y⟫_ℝ
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine mul_nonneg (inv_nonneg.2 (norm_nonneg y)) (Finset.sum_nonneg fun i _ ↦ ?_)
      have hterm : y i * ((-s) • (v : EuclideanSpace ℝ (Fin n))) i =
          bpos * (v : EuclideanSpace ℝ (Fin n)) i := by
        change ((-s) * bpos) * ((-s) * (v : EuclideanSpace ℝ (Fin n)) i) =
          bpos * (v : EuclideanSpace ℝ (Fin n)) i
        have hs2 : (-s) * (-s) = 1 := by dsimp only [s]; split_ifs <;> norm_num
        calc ((-s) * bpos) * ((-s) * (v : EuclideanSpace ℝ (Fin n)) i)
            = ((-s) * (-s)) * (bpos * (v : EuclideanSpace ℝ (Fin n)) i) := by ring
          _ = bpos * (v : EuclideanSpace ℝ (Fin n)) i := by rw [hs2, one_mul]
      simp only [star_trivial]
      rw [hterm]
      exact mul_nonneg hbpos_gt.le (hv_nn i)
    refine hinner_nn.trans ?_
    rw [InnerProductGeometry.sphericalMaxInner_def]
    refine le_csSup ⟨1, fun z hz ↦ ?_⟩ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc))
    rcases hz with rfl | ⟨d, _, rfl⟩
    · norm_num
    · have hbd := abs_real_inner_le_norm (w : EuclideanSpace ℝ (Fin n))
        (d : EuclideanSpace ℝ (Fin n))
      rw [norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere d, mul_one] at hbd
      exact (le_abs_self _).trans hbd
  have hmax_le : InnerProductGeometry.sphericalMaxInner (prodDirSet n (insert a B)) w ≤
      InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w := by
    rw [sphericalMaxInner_prodDirSet_le_iff (insert a B) w
        (InnerProductGeometry.sphericalMaxInner_mem_Icc (prodDirSet n B) w).1]
    intro x hxA hx0
    classical
    let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if x i = a then 0 else x i)
    have hx'B : ∀ i, x' i ∈ B := by
      intro i
      change (if x i = a then (0 : ℝ) else x i) ∈ B
      split_ifs with h
      · exact h0
      · exact (Finset.mem_insert.1 (hxA i)).resolve_left h
    have hx'_norm : ‖x'‖ ≤ ‖x‖ := by
      have hsq : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change |if x i = a then (0 : ℝ) else x i| ^ 2 ≤ |x i| ^ 2
        split_ifs
        · simp [sq_nonneg]
        · exact le_rfl
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    have hinner_le : ⟪(w : EuclideanSpace ℝ (Fin n)), x⟫_ℝ ≤
        ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change x i * ((-s) * (v : EuclideanSpace ℝ (Fin n)) i) ≤
        (if x i = a then (0 : ℝ) else x i) * ((-s) * (v : EuclideanSpace ℝ (Fin n)) i)
      split_ifs with h
      · rw [h, zero_mul]
        have hneg_prod : a * ((-s) * (v : EuclideanSpace ℝ (Fin n)) i) =
            -(|a| * (v : EuclideanSpace ℝ (Fin n)) i) := by
          rw [← hsa]; ring
        rw [hneg_prod]
        exact neg_nonpos.2 (mul_nonneg (abs_nonneg a) (hv_nn i))
      · exact le_rfl
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    by_cases hx'0 : x' = 0
    · rw [hx'0, inner_zero_right] at hinner_le
      exact (div_nonpos_of_nonpos_of_nonneg hinner_le hx_norm_pos.le).trans hB_nonneg
    · by_cases hpos' : ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ ≤ 0
      · exact (div_nonpos_of_nonpos_of_nonneg (hinner_le.trans hpos')
          hx_norm_pos.le).trans hB_nonneg
      · have hpos'' : 0 < ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ := lt_of_not_ge hpos'
        have hx'_norm_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'0
        have hstep1 : ⟪(w : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖ ≤
            ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ / ‖x‖ :=
          div_le_div_of_nonneg_right hinner_le hx_norm_pos.le
        have hstep2 : ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ / ‖x‖ ≤
            ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ / ‖x'‖ :=
          div_le_div_of_nonneg_left hpos''.le hx'_norm_pos hx'_norm
        have hmem : ‖x'‖⁻¹ • x' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hx'_norm_pos.ne']
        let c' : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖x'‖⁻¹ • x', hmem⟩
        have hc' : c' ∈ prodDirSet n B := (mem_prodDirSet n B c').2 ⟨x', hx'B, hx'0, rfl⟩
        have hstep3 : ⟪(w : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ / ‖x'‖ ≤
            InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w := by
          have hc'_le : ⟪(w : EuclideanSpace ℝ (Fin n)), (c' : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
              InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w := by
            rw [InnerProductGeometry.sphericalMaxInner_def]
            refine le_csSup ⟨1, fun z hz ↦ ?_⟩
              (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc'))
            rcases hz with rfl | ⟨d, _, rfl⟩
            · norm_num
            · have hbd := abs_real_inner_le_norm (w : EuclideanSpace ℝ (Fin n))
                (d : EuclideanSpace ℝ (Fin n))
              rw [norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere d, mul_one] at hbd
              exact (le_abs_self _).trans hbd
          simpa [c', real_inner_smul_right, inv_mul_eq_div] using hc'_le
        exact hstep1.trans (hstep2.trans hstep3)
  have hw_abs : absSphereVec w = v := by
    ext i
    change |(-s) * (v : EuclideanSpace ℝ (Fin n)) i| = (v : EuclideanSpace ℝ (Fin n)) i
    rw [abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg (hv_nn i)]
  have hw_eq : InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w =
      InnerProductGeometry.sphericalMaxInner (prodDirSet n B) u := by
    rw [← sphericalMaxInner_absSphereVec hsym w, hw_abs, sphericalMaxInner_absSphereVec hsym u]
  calc prodCosCovObj n (insert a B)
      ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n (insert a B)) w :=
        prodCosCovObj_le_sphericalMaxInner (insert a B) w
    _ ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n B) w := hmax_le
    _ = InnerProductGeometry.sphericalMaxInner (prodDirSet n B) u := hw_eq

/-- The 4-bit two's-complement alphabet `INT4` has the exact same covering objective as the
symmetric 4-bit fixed-point alphabet `E1M2`. -/
theorem prodCovObj_int4_eq_e1m2 {n : ℕ} (hn : 2 ≤ n) :
    prodCovObj n int4Alphabet = prodCovObj n e1m2Alphabet := by
  rw [int4Alphabet_eq_insert_e1m2Alphabet]
  have h0 : (0 : ℝ) ∈ e1m2Alphabet := by rw [e1m2Alphabet_def]; exact zero_mem_fpAlphabet 1 2
  have hsym : ∀ b ∈ e1m2Alphabet, -b ∈ e1m2Alphabet := by
    intro b hb
    rw [e1m2Alphabet_def] at hb ⊢
    exact neg_mem_fpAlphabet hb
  have hne : ∃ b ∈ e1m2Alphabet, b ≠ 0 := by
    have hcard : 2 ≤ e1m2Alphabet.card := by rw [e1m2Alphabet_card]; norm_num
    exact exists_ne_zero_of_isScalarAlphabet ((isScalarAlphabet_iff _ _).2 rfl) hcard
  exact prodCovObj_insert_of_neg_mem hn h0 hsym hne (-8 : ℝ)

/-- Every `(t + 2)`-bit two's-complement integer alphabet `insert (-(2 ^ (t + 1))) (fpAlphabet 1 t)`
has the exact same covering objective as the symmetric fixed-point alphabet `fpAlphabet 1 t`. -/
theorem prodCovObj_twos_complement_eq_fp_one (t : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    prodCovObj n (insert (-(2 ^ (t + 1) : ℝ)) (fpAlphabet 1 t)) =
      prodCovObj n (fpAlphabet 1 t) := by
  have hne : ∃ b ∈ fpAlphabet 1 t, b ≠ 0 := by
    have hcard : 2 ≤ (fpAlphabet 1 t).card := by
      rw [fpAlphabet_card (by omega) t]
      have hpow : 4 ≤ 2 ^ (1 + t + 1) :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos (by omega))
      omega
    exact exists_ne_zero_of_isScalarAlphabet ((isScalarAlphabet_iff _ _).2 rfl) hcard
  exact prodCovObj_insert_of_neg_mem hn (zero_mem_fpAlphabet 1 t)
    (fun b hb ↦ neg_mem_fpAlphabet hb) hne (-(2 ^ (t + 1) : ℝ))

end UnmatchedScalar

end Papers.arxiv_2605_07662
