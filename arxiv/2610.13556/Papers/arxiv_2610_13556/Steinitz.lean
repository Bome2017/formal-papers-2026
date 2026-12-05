module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Perm.Subperm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Steinitz Rearrangement Lemma and Primitive Zero-Sum Bound

Standalone proof of the finite-dimensional Steinitz rearrangement lemma in $\mathbb R^d$ with
respect to the $\ell_\infty$ norm and its consequence that any primitive zero-sum multiset of
integer vectors in $[-n, n]^d$ has length at most $(2dn + 1)^d$, used in Section 4.2 of Jiang,
Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`).

## Main declarations

- `Papers.arxiv_2610_13556.steinitz_rearrangement`: every finite sequence in $\mathbb R^d$
  bounded coordinatewise by $B \ge 0$ and summing to zero can be permuted so that every prefix
  sum is bounded coordinatewise by $d B$.
- `Papers.arxiv_2610_13556.primitive_zero_sum_length_le`: every zero-sum list of integer
  vectors in $[-n, n]^d$ with no proper nonempty zero-sum sub-multiset has length at most
  $(2 d n + 1)^d$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`, Section 4.2):
  - : `steinitz_rearrangement`,
    `primitive_zero_sum_length_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open Finset

/-! ### Finite-dimensional Steinitz lemma in $\mathbb R^d$ -/

section SteinitzLemma

private lemma card_fin_lt (L m : ℕ) (hm : m ≤ L) :
    #(univ.filter fun i : Fin L ↦ i.1 < m) = m := by
  calc #(univ.filter fun i : Fin L ↦ i.1 < m)
      = #(univ : Finset (Fin m)) :=
        Finset.card_bij (fun (i : Fin L) hi ↦ (⟨i.1, (mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩)
    _ = m := Finset.card_fin m

private lemma exists_ker_eval_map {d L : ℕ} {I : Finset (Fin L)} (hI : d + 2 ≤ #I)
    (w : Fin L → (Fin d → ℝ)) :
    ∃ δ : I → ℝ, δ ≠ 0 ∧ (∑ x : I, δ x = 0) ∧ (∀ j : Fin d, ∑ x : I, δ x * w x.1 j = 0) := by
  let T : (I → ℝ) →ₗ[ℝ] (Option (Fin d) → ℝ) :=
    { toFun := fun u o ↦ match o with
        | none => ∑ x : I, u x
        | some j => ∑ x : I, u x * w x.1 j
      map_add' := fun u₁ u₂ ↦ by
        ext (⟨⟩ | j)
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext (⟨⟩ | j)
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Option (Fin d) → ℝ) < Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_option, Fintype.card_fin,
      Fintype.card_coe]
    omega
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨δ, hTδ, hδ_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hTδ
  exact ⟨δ, hδ_ne, congrFun hTδ none, fun j ↦ congrFun hTδ (some j)⟩

private lemma steinitz_boundary_push {d L : ℕ} (I : Finset (Fin L)) (w : Fin L → (Fin d → ℝ))
    (target : ℝ) :
    ∀ k : ℕ, ∀ lam : Fin L → ℝ,
      #(I.filter fun i ↦ 0 < lam i ∧ lam i < 1) = k →
      (∀ i ∈ I, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ i ∉ I, lam i = 0) →
      ∑ i ∈ I, lam i = target →
      (∀ j : Fin d, ∑ i ∈ I, lam i * w i j = 0) →
      target ≤ (#I : ℝ) - (d + 1 : ℝ) →
      ∃ (i₀ : Fin L) (lam' : Fin L → ℝ),
        i₀ ∈ I ∧ lam' i₀ = 0 ∧
        (∀ i ∈ I, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
        (∀ i ∉ I, lam' i = 0) ∧
        ∑ i ∈ I, lam' i = target ∧
        (∀ j : Fin d, ∑ i ∈ I, lam' i * w i j = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro lam hk hbounds hsupp hsum hw htarget
    by_cases hk_small : k ≤ d + 1
    · let Z := I.filter fun i ↦ lam i = 0
      have hZ_nonempty : Z.Nonempty := by
        by_contra hZ_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hZ_emp
        have hpos : ∀ i ∈ I, 0 < lam i := fun i hi ↦ by
          have hne : lam i ≠ 0 := fun h0 ↦ by
            have hmem : i ∈ Z := mem_filter.mpr ⟨hi, h0⟩
            rw [hZ_emp] at hmem
            exact notMem_empty i hmem
          exact lt_of_le_of_ne (hbounds i hi).1 hne.symm
        let F₀ := I.filter fun i ↦ 0 < lam i ∧ lam i < 1
        have hF₀_sub : F₀ ⊆ I := Finset.filter_subset _ I
        have hsplit : ∑ i ∈ I, lam i = ∑ i ∈ I \ F₀, lam i + ∑ i ∈ F₀, lam i :=
          (Finset.sum_sdiff hF₀_sub).symm
        have hsdiff_eq : ∑ i ∈ I \ F₀, lam i = ((I \ F₀).card : ℝ) := by
          have hone : ∀ i ∈ I \ F₀, lam i = 1 := fun i hi ↦ by
            rcases mem_sdiff.mp hi with ⟨hiI, hi_notF⟩
            have hnot_lt : ¬ lam i < 1 := fun hlt ↦
              hi_notF (mem_filter.mpr ⟨hiI, hpos i hiI, hlt⟩)
            exact le_antisymm (hbounds i hiI).2 (not_lt.mp hnot_lt)
          rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_sdiff : (#I : ℝ) - (k : ℝ) ≤ ((I \ F₀).card : ℝ) := by
          have hle : #I - #F₀ ≤ (I \ F₀).card := Finset.le_card_sdiff F₀ I
          have hle_real : ((#I - #F₀ : ℕ) : ℝ) ≤ ((I \ F₀).card : ℝ) := Nat.cast_le.mpr hle
          have hsub_real : (#I : ℝ) - (#F₀ : ℝ) ≤ ((#I - #F₀ : ℕ) : ℝ) := by
            have hnat : #I ≤ (#I - #F₀) + #F₀ := by omega
            have hcast : (#I : ℝ) ≤ ((#I - #F₀ : ℕ) : ℝ) + (#F₀ : ℝ) := by exact_mod_cast hnat
            linarith
          rw [hk] at hle_real hsub_real
          linarith
        have hF₀_nonneg : 0 ≤ ∑ i ∈ F₀, lam i :=
          Finset.sum_nonneg fun i hi ↦ (hbounds i (hF₀_sub hi)).1
        have hk_le_real : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk_small
        have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.cast_zero, sub_zero] at hcard_sdiff; linarith
        · have hF₀_pos : 0 < ∑ i ∈ F₀, lam i :=
            Finset.sum_pos (fun i hi ↦ hpos i (hF₀_sub hi))
              (Finset.card_pos.mp (by rw [hk]; exact Nat.pos_of_ne_zero hk0))
          linarith
      obtain ⟨i₀, hi₀⟩ := hZ_nonempty
      rcases mem_filter.mp hi₀ with ⟨hi₀I, hi₀_zero⟩
      exact ⟨i₀, lam, hi₀I, hi₀_zero, hbounds, hsupp, hsum, hw⟩
    · let F := I.filter fun i ↦ 0 < lam i ∧ lam i < 1
      have hF_card : d + 2 ≤ #F := by have : #F = k := hk; omega
      obtain ⟨δ, hδ_ne, hδ_sum, hδ_w⟩ := exists_ker_eval_map hF_card w
      let stepOf : F → ℝ := fun x ↦
        if δ x < 0 then lam x.1 / (-δ x)
        else if 0 < δ x then (1 - lam x.1) / δ x
        else 1
      have hex_nz : ∃ x : F, δ x ≠ 0 := by
        by_contra hall; push Not at hall; exact hδ_ne (funext hall)
      let Fnz : Finset F := univ.filter fun x : F ↦ δ x ≠ 0
      have hFnz_nonempty : Fnz.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hex_nz
        exact ⟨x₀, mem_filter.mpr ⟨mem_univ x₀, hx₀⟩⟩
      obtain ⟨x_star, hx_star_mem, hx_min⟩ := Finset.exists_min_image Fnz stepOf hFnz_nonempty
      have hx_star_nz : δ x_star ≠ 0 := (mem_filter.mp hx_star_mem).2
      let s : ℝ := stepOf x_star
      have hs_nonneg : ∀ x : F, 0 ≤ stepOf x := by
        intro x
        have hxF := mem_filter.mp x.2
        dsimp only [stepOf]
        split_ifs with hneg hpos
        · exact div_nonneg hxF.2.1.le (by linarith)
        · exact div_nonneg (by linarith [hxF.2.2]) hpos.le
        · exact zero_le_one
      have hs_pos : 0 < s := by
        have hx_starF := mem_filter.mp x_star.2
        change 0 < stepOf x_star
        dsimp only [stepOf]
        rcases lt_or_gt_of_ne hx_star_nz with hneg | hpos
        · simp only [hneg, ↓reduceIte]; exact div_pos hx_starF.2.1 (by linarith)
        · simp only [not_lt.mpr hpos.le, hpos, ↓reduceIte]
          exact div_pos (by linarith [hx_starF.2.2]) hpos
      let lam' : Fin L → ℝ := fun i ↦
        if h : i ∈ F then lam i + s * δ ⟨i, h⟩ else lam i
      have hlam'_bounds : ∀ i ∈ I, 0 ≤ lam' i ∧ lam' i ≤ 1 := by
        intro i hi
        dsimp only [lam']
        split_ifs with hiF
        · let x : F := ⟨i, hiF⟩
          have hxF := mem_filter.mp hiF
          by_cases hxz : δ x = 0
          · change 0 ≤ lam i + s * δ x ∧ lam i + s * δ x ≤ 1
            rw [hxz, mul_zero, add_zero]; exact hbounds i hi
          · have hxs : s ≤ stepOf x := hx_min x (mem_filter.mpr ⟨mem_univ x, hxz⟩)
            rcases lt_trichotomy (δ x) 0 with hneg | hzero | hpos
            · have hstep_eq : stepOf x = lam i / (-δ x) := by
                simp only [stepOf, hneg, ↓reduceIte]; rfl
              rw [hstep_eq, le_div_iff₀ (by linarith)] at hxs
              have : s * δ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hs_nonneg x_star) hneg.le
              exact ⟨by change 0 ≤ lam i + s * δ x; linarith,
                by change lam i + s * δ x ≤ 1; linarith [hxF.2.2]⟩
            · exact False.elim (hxz hzero)
            · have hstep_eq : stepOf x = (1 - lam i) / δ x := by
                simp only [stepOf, not_lt.mpr hpos.le, hpos, ↓reduceIte]; rfl
              rw [hstep_eq, le_div_iff₀ hpos] at hxs
              have : 0 ≤ s * δ x := mul_nonneg (hs_nonneg x_star) hpos.le
              exact ⟨by change 0 ≤ lam i + s * δ x; linarith [hxF.2.1],
                by change lam i + s * δ x ≤ 1; linarith⟩
        · exact hbounds i hi
      have hlam'_supp : ∀ i ∉ I, lam' i = 0 := fun i hi ↦ by
        have hiF : i ∉ F := fun h ↦ hi (mem_filter.mp h).1
        simp only [lam', hiF, ↓reduceDIte]; exact hsupp i hi
      have hF_sub : F ⊆ I := Finset.filter_subset _ I
      have hlam'_sum : ∑ i ∈ I, lam' i = target := by
        have hdiff : ∑ i ∈ I, (lam' i - lam i) = 0 := by
          rw [← Finset.sum_subset hF_sub]
          · calc ∑ i ∈ F, (lam' i - lam i)
                = ∑ x : F, (lam' x.1 - lam x.1) := (Finset.sum_coe_sort F _).symm
              _ = ∑ x : F, s * δ x := Finset.sum_congr rfl fun x _ ↦ by
                  simp only [lam', x.2, ↓reduceDIte, add_sub_cancel_left]
              _ = s * ∑ x : F, δ x := (Finset.mul_sum _ _ _).symm
              _ = 0 := by rw [hδ_sum, mul_zero]
          · intro i _ hiF; simp only [lam', hiF, ↓reduceDIte, sub_self]
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hlam'_w : ∀ j : Fin d, ∑ i ∈ I, lam' i * w i j = 0 := by
        intro j
        have hdiff : ∑ i ∈ I, (lam' i * w i j - lam i * w i j) = 0 := by
          rw [← Finset.sum_subset hF_sub]
          · calc ∑ i ∈ F, (lam' i * w i j - lam i * w i j)
                = ∑ x : F, (lam' x.1 * w x.1 j - lam x.1 * w x.1 j) :=
                  (Finset.sum_coe_sort F _).symm
              _ = ∑ x : F, s * (δ x * w x.1 j) := Finset.sum_congr rfl fun x _ ↦ by
                  simp only [lam', x.2, ↓reduceDIte]; ring
              _ = s * ∑ x : F, δ x * w x.1 j := (Finset.mul_sum _ _ _).symm
              _ = 0 := by rw [hδ_w j, mul_zero]
          · intro i _ hiF; simp only [lam', hiF, ↓reduceDIte, sub_self]
        rw [Finset.sum_sub_distrib] at hdiff
        have hwj := hw j
        linarith
      let F' := I.filter fun i ↦ 0 < lam' i ∧ lam' i < 1
      have hF'_sub : F' ⊆ F.erase x_star.1 := by
        intro i hi
        rcases mem_filter.mp hi with ⟨hiI, hpos', hlt'⟩
        have hiF : i ∈ F := by
          by_contra hi_notF
          have heq : lam' i = lam i := by simp [lam', hi_notF]
          rw [heq] at hpos' hlt'
          exact hi_notF (mem_filter.mpr ⟨hiI, hpos', hlt'⟩)
        refine mem_erase.mpr ⟨?_, hiF⟩
        intro heq_star
        subst heq_star
        have hxF := mem_filter.mp x_star.2
        have hval : lam' x_star.1 = lam x_star.1 + s * δ x_star := by simp [lam', x_star.2]
        dsimp only [s, stepOf] at hval
        rcases lt_trichotomy (δ x_star) 0 with hneg | hzero | hpos
        · simp only [hneg, ↓reduceIte] at hval
          have hne : δ x_star ≠ 0 := hneg.ne
          have hcalc : lam x_star.1 + lam x_star.1 / (-δ x_star) * δ x_star = 0 := by
            field_simp [hne]; ring
          rw [hcalc] at hval; linarith
        · exact False.elim (hx_star_nz hzero)
        · simp only [not_lt.mpr hpos.le, hpos, ↓reduceIte] at hval
          have hne : δ x_star ≠ 0 := hpos.ne'
          have hcalc : lam x_star.1 + (1 - lam x_star.1) / δ x_star * δ x_star = 1 := by
            field_simp [hne]; ring
          rw [hcalc] at hval; linarith
      have hF'_lt : #F' < k :=
        (Finset.card_le_card hF'_sub).trans_lt ((Finset.card_erase_lt_of_mem x_star.2).trans_eq hk)
      exact ih #F' hF'_lt lam' rfl hlam'_bounds hlam'_supp hlam'_sum hlam'_w htarget

private lemma steinitz_step_down {d L t : ℕ} (ht_lo : d + 1 ≤ t) (ht_hi : t ≤ L)
    (v : Fin L → (Fin d → ℝ)) (σ : Equiv.Perm (Fin L)) (lam : Fin L → ℝ)
    (hbounds : ∀ i : Fin L, 0 ≤ lam i ∧ lam i ≤ 1)
    (hsum : ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t), lam (σ i) = (t : ℝ) - (d : ℝ))
    (hw : ∀ j : Fin d, ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t), lam (σ i) * v (σ i) j = 0) :
    ∃ (σ' : Equiv.Perm (Fin L)) (lam' : Fin L → ℝ),
      (∀ i : Fin L, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
      (∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t - 1), lam' (σ' i) =
        ((t - 1 : ℕ) : ℝ) - (d : ℝ)) ∧
      (∀ j : Fin d, ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t - 1),
        lam' (σ' i) * v (σ' i) j = 0) ∧
      (∀ m : ℕ, t ≤ m → m ≤ L → ∀ j : Fin d,
        ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < m), v (σ' i) j =
          ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < m), v (σ i) j) := by
  let It := univ.filter (fun i : Fin L ↦ i.1 < t)
  have hIt_card : #It = t := card_fin_lt L t ht_hi
  obtain ⟨r_star, w', hr_star_mem, hw'_star, hw'_bounds, hw'_supp, hw'_sum, hw'_v⟩ :
      ∃ (r_star : Fin L) (w' : Fin L → ℝ),
        r_star ∈ It ∧ w' r_star = 0 ∧
        (∀ r ∈ It, 0 ≤ w' r ∧ w' r ≤ 1) ∧
        (∀ r ∉ It, w' r = 0) ∧
        ∑ r ∈ It, w' r = ((t - 1 : ℕ) : ℝ) - (d : ℝ) ∧
        (∀ j : Fin d, ∑ r ∈ It, w' r * v (σ r) j = 0) := by
    by_cases ht_eq : t = d + 1
    · obtain ⟨r_star, hr_star⟩ := Finset.card_pos.mp (by omega : 0 < #It)
      refine ⟨r_star, fun _ ↦ 0, hr_star, rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
        fun _ _ ↦ rfl, ?_, fun _ ↦ by simp⟩
      simp [ht_eq]
    · have ht_ge : d + 2 ≤ t := by omega
      let c : ℝ := (((t - 1 : ℕ) : ℝ) - (d : ℝ)) / ((t : ℝ) - (d : ℝ))
      have htd_pos : (0 : ℝ) < (t : ℝ) - (d : ℝ) := by
        have : (d : ℝ) < (t : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hc_nonneg : 0 ≤ c := div_nonneg
        (by have : (d : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); linarith)
        htd_pos.le
      have hc_le_one : c ≤ 1 := by
        rw [div_le_one htd_pos]
        have : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega); linarith
      let lam0 : Fin L → ℝ := fun r ↦ if r ∈ It then c * lam (σ r) else 0
      have hlam0_bounds : ∀ r ∈ It, 0 ≤ lam0 r ∧ lam0 r ≤ 1 := fun r hr ↦ by
        simp only [lam0, hr, ↓reduceIte]
        have hb := hbounds (σ r)
        exact ⟨mul_nonneg hc_nonneg hb.1,
          (mul_le_mul_of_nonneg_left hb.2 hc_nonneg).trans ((mul_one c).trans_le hc_le_one)⟩
      have hlam0_sum : ∑ r ∈ It, lam0 r = ((t - 1 : ℕ) : ℝ) - (d : ℝ) := by
        calc ∑ r ∈ It, lam0 r
            = c * ∑ r ∈ It, lam (σ r) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by simp [lam0, hr]
          _ = c * ((t : ℝ) - (d : ℝ)) := by rw [hsum]
          _ = ((t - 1 : ℕ) : ℝ) - (d : ℝ) := div_mul_cancel₀ _ htd_pos.ne'
      have hlam0_v : ∀ j : Fin d, ∑ r ∈ It, lam0 r * v (σ r) j = 0 := fun j ↦ by
        calc ∑ r ∈ It, lam0 r * v (σ r) j
            = c * ∑ r ∈ It, lam (σ r) * v (σ r) j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r hr ↦ by simp [lam0, hr, mul_assoc]
          _ = 0 := by rw [hw j, mul_zero]
      have htarget_le : ((t - 1 : ℕ) : ℝ) - (d : ℝ) ≤ (#It : ℝ) - (d + 1 : ℝ) := by
        rw [hIt_card, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; linarith
      exact steinitz_boundary_push It (fun r j ↦ v (σ r) j)
        (((t - 1 : ℕ) : ℝ) - (d : ℝ)) _ lam0 rfl hlam0_bounds
        (fun r hr ↦ by simp [lam0, hr]) hlam0_sum hlam0_v htarget_le
  let r_last : Fin L := ⟨t - 1, by omega⟩
  have hr_last_val : r_last.1 = t - 1 := rfl
  let τ : Equiv.Perm (Fin L) := Equiv.swap r_star r_last
  let σ' : Equiv.Perm (Fin L) := σ * τ
  let lam' : Fin L → ℝ := fun x ↦ w' (σ.symm x)
  have hlam'_eval : ∀ r : Fin L, lam' (σ' r) = w' (τ r) := fun r ↦ by
    dsimp only [lam', σ', Equiv.Perm.mul_apply]; rw [Equiv.symm_apply_apply]
  have hr_star_lt : r_star.1 < t := (mem_filter.mp hr_star_mem).2
  have htau_lt_m : ∀ m : ℕ, t ≤ m → ∀ r : Fin L, (τ r).1 < m ↔ r.1 < m := by
    intro m hm r
    dsimp only [τ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; constructor <;> intro _ <;> omega
    · subst h2; constructor <;> intro _ <;> omega
    · rfl
  have htau_lt_pred : ∀ r : Fin L, r.1 < t - 1 → τ r ∈ It.erase r_star := by
    intro r hr
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, (htau_lt_m t le_rfl r).mpr (by omega)⟩⟩
    intro heq
    have h1 : r = (Equiv.swap r_star r_last) r_star := Equiv.swap_apply_eq_iff.mp heq
    rw [Equiv.swap_apply_left] at h1
    subst h1
    omega
  have hsum_erase : ∀ g : Fin L → ℝ, g r_star = 0 →
      ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), g (τ r) = ∑ r ∈ It, g r := by
    intro g hg_star
    have hbij : ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), g (τ r) =
        ∑ u ∈ It.erase r_star, g u := by
      refine Finset.sum_bij (fun r _ ↦ τ r) (fun r hr ↦ htau_lt_pred r (mem_filter.mp hr).2)
        (fun _ _ _ _ h ↦ τ.injective h) ?_ (fun _ _ ↦ rfl)
      intro u hu
      rcases mem_erase.mp hu with ⟨hu_ne, hu_It⟩
      have hu_lt : u.1 < t := (mem_filter.mp hu_It).2
      refine ⟨τ u, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.swap_apply_self _ _ _⟩
      dsimp only [τ, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact False.elim (hu_ne h1)
      · subst h2; omega
      · have hu_ne_last : u.1 ≠ t - 1 := fun hval ↦ h2 (Fin.ext (hval.trans hr_last_val.symm))
        omega
    rw [hbij, ← Finset.add_sum_erase It g hr_star_mem, hg_star, zero_add]
  refine ⟨σ', lam', ?_, ?_, ?_, ?_⟩
  · intro x
    let r : Fin L := σ.symm x
    change 0 ≤ w' r ∧ w' r ≤ 1
    by_cases hr : r ∈ It
    · exact hw'_bounds r hr
    · rw [hw'_supp r hr]; exact ⟨le_rfl, zero_le_one⟩
  · calc ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), lam' (σ' r)
        = ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), w' (τ r) :=
          Finset.sum_congr rfl fun r _ ↦ hlam'_eval r
      _ = ∑ r ∈ It, w' r := hsum_erase w' hw'_star
      _ = ((t - 1 : ℕ) : ℝ) - (d : ℝ) := hw'_sum
  · intro j
    calc ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), lam' (σ' r) * v (σ' r) j
        = ∑ r ∈ univ.filter (fun r : Fin L ↦ r.1 < t - 1), w' (τ r) * v (σ (τ r)) j :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hlam'_eval r]; rfl
      _ = ∑ r ∈ It, w' r * v (σ r) j :=
          hsum_erase (fun r ↦ w' r * v (σ r) j) (by rw [hw'_star, zero_mul])
      _ = 0 := hw'_v j
  · intro m hm_lo _ j
    refine Finset.sum_bij (fun r _ ↦ τ r)
      (fun r hr ↦ mem_filter.mpr ⟨mem_univ _, (htau_lt_m m hm_lo r).mpr (mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h) ?_ (fun _ _ ↦ rfl)
    intro u hu
    have htau_u : (τ u).1 < m := (htau_lt_m m hm_lo u).mpr (mem_filter.mp hu).2
    exact ⟨τ u, mem_filter.mpr ⟨mem_univ _, htau_u⟩, Equiv.swap_apply_self _ _ _⟩

/-- **Steinitz rearrangement lemma** in $\mathbb R^d$ with respect to the $\ell_\infty$ norm:
any finite sequence of vectors in $\mathbb R^d$ bounded coordinatewise by $B \ge 0$ and summing
to zero can be permuted so that every prefix sum is bounded coordinatewise by $d B$. -/
theorem steinitz_rearrangement {d L : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (v : Fin L → (Fin d → ℝ))
    (hv_bound : ∀ (i : Fin L) (j : Fin d), |v i j| ≤ B)
    (hv_sum : ∑ i : Fin L, v i = 0) :
    ∃ σ : Equiv.Perm (Fin L), ∀ (m : ℕ), m ≤ L → ∀ (j : Fin d),
      |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < m), v (σ i) j| ≤ (d : ℝ) * B := by
  have hsmall : ∀ (σ : Equiv.Perm (Fin L)) (m : ℕ), m ≤ L → m ≤ d → ∀ j : Fin d,
      |∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < m), v (σ i) j| ≤ (d : ℝ) * B := by
    intro σ m hm_L hm_d j
    let S := univ.filter (fun i : Fin L ↦ i.1 < m)
    calc |∑ i ∈ S, v (σ i) j|
        ≤ ∑ i ∈ S, |v (σ i) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ ↦ hv_bound (σ i) j
      _ = (#S : ℝ) * B := by simp
      _ = (m : ℝ) * B := by rw [card_fin_lt L m hm_L]
      _ ≤ (d : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_d) hB
  by_cases hLd : L ≤ d
  · exact ⟨Equiv.refl (Fin L), fun m hm j ↦ hsmall _ m hm (hm.trans hLd) j⟩
  · push Not at hLd
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : ∀ k : ℕ, k ≤ L - d →
        let t := L - k
        ∃ (σ : Equiv.Perm (Fin L)) (lam : Fin L → ℝ),
          (∀ i : Fin L, 0 ≤ lam i ∧ lam i ≤ 1) ∧
          (∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t), lam (σ i) = (t : ℝ) - (d : ℝ)) ∧
          (∀ j : Fin d, ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < t), lam (σ i) * v (σ i) j = 0) ∧
          (∀ m : ℕ, t ≤ m → m ≤ L → ∀ j : Fin d,
            |∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < m), v (σ i) j| ≤ (d : ℝ) * B) := by
      intro k
      induction k with
      | zero =>
        intro _
        dsimp only
        rw [Nat.sub_zero]
        let c0 : ℝ := ((L : ℝ) - (d : ℝ)) / (L : ℝ)
        have hc0_nonneg : 0 ≤ c0 :=
          div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLd.le)) hL_pos.le
        have hc0_le_one : c0 ≤ 1 := by
          rw [div_le_one hL_pos]
          have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith
        have hfilt_L : (univ.filter fun i : Fin L ↦ i.1 < L) = univ :=
          Finset.filter_true_of_mem fun i _ ↦ i.2
        refine ⟨Equiv.refl (Fin L), fun _ ↦ c0, fun _ ↦ ⟨hc0_nonneg, hc0_le_one⟩, ?_, ?_, ?_⟩
        · simp only [hfilt_L, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, c0]
          exact mul_div_cancel₀ _ hL_pos.ne'
        · intro j
          have hsum_j : ∑ i : Fin L, v i j = 0 := by simpa using congrFun hv_sum j
          simp only [hfilt_L, Equiv.refl_apply, ← Finset.mul_sum, hsum_j, mul_zero]
        · intro m hm_lo hm_hi j
          have hm_eq : m = L := le_antisymm hm_hi hm_lo
          subst m
          have hsum_j : ∑ i : Fin L, v i j = 0 := by simpa using congrFun hv_sum j
          rw [hfilt_L]
          simp only [Equiv.refl_apply]
          rw [hsum_j, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg d) hB
      | succ k ih =>
        intro hk_le
        obtain ⟨σ, lam, hbounds, hsum, hw, hpref⟩ := ih (by omega)
        have ht_lo : d + 1 ≤ L - k := by omega
        have ht_hi : L - k ≤ L := Nat.sub_le L k
        obtain ⟨σ', lam', hbounds', hsum', hw', hsame⟩ :=
          steinitz_step_down ht_lo ht_hi v σ lam hbounds hsum hw
        have hsub_eq : L - (k + 1) = L - k - 1 := by omega
        dsimp only
        rw [hsub_eq]
        refine ⟨σ', lam', hbounds', hsum', hw', ?_⟩
        intro m hm_lo hm_hi j
        by_cases hm_eq : m = L - k - 1
        · subst m
          let S := univ.filter (fun i : Fin L ↦ i.1 < L - k - 1)
          have hS_card : #S = L - k - 1 := card_fin_lt L (L - k - 1) hm_hi
          have hrew : ∑ i ∈ S, v (σ' i) j = ∑ i ∈ S, (1 - lam' (σ' i)) * v (σ' i) j := by
            have hwj := hw' j
            have hsub : ∑ i ∈ S, (v (σ' i) j - lam' (σ' i) * v (σ' i) j) =
                ∑ i ∈ S, v (σ' i) j - ∑ i ∈ S, lam' (σ' i) * v (σ' i) j :=
              Finset.sum_sub_distrib (fun i ↦ v (σ' i) j) (fun i ↦ lam' (σ' i) * v (σ' i) j)
            calc ∑ i ∈ S, v (σ' i) j
                = ∑ i ∈ S, v (σ' i) j - ∑ i ∈ S, lam' (σ' i) * v (σ' i) j := by rw [hwj, sub_zero]
              _ = ∑ i ∈ S, (v (σ' i) j - lam' (σ' i) * v (σ' i) j) := hsub.symm
              _ = ∑ i ∈ S, (1 - lam' (σ' i)) * v (σ' i) j :=
                  Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hrew]
          calc |∑ i ∈ S, (1 - lam' (σ' i)) * v (σ' i) j|
              ≤ ∑ i ∈ S, |(1 - lam' (σ' i)) * v (σ' i) j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ S, (1 - lam' (σ' i)) * B := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hb := hbounds' (σ' i)
                rw [abs_mul, abs_of_nonneg (by linarith [hb.2])]
                exact mul_le_mul_of_nonneg_left (hv_bound (σ' i) j) (by linarith [hb.2])
            _ = (∑ i ∈ S, (1 - lam' (σ' i))) * B := (Finset.sum_mul _ _ _).symm
            _ = ((#S : ℝ) - ∑ i ∈ S, lam' (σ' i)) * B := by rw [Finset.sum_sub_distrib]; simp
            _ = (d : ℝ) * B := by rw [hS_card, hsum']; ring
        · rw [hsame m (by omega) hm_hi j]
          exact hpref m (by omega) hm_hi j
    obtain ⟨σ, _, _, _, _, hpref⟩ := hinv (L - d) le_rfl
    have hsub_d : L - (L - d) = d := Nat.sub_sub_self hLd.le
    rw [hsub_d] at hpref
    refine ⟨σ, fun m hm j ↦ ?_⟩
    by_cases hmd : d ≤ m
    · exact hpref m hmd hm j
    · exact hsmall σ m hm (by omega) j

private lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-- **Steinitz primitive block length bound**: a zero-sum list of integer vectors in
$[-n, n]^d$ having no proper nonempty zero-sum sub-multiset has length at most
$(2 d n + 1)^d$. -/
theorem primitive_zero_sum_length_le {d n : ℕ} (vs : List (Fin d → ℤ))
    (hbound : ∀ v ∈ vs, ∀ j : Fin d, |v j| ≤ (n : ℤ))
    (hsum : vs.sum = 0)
    (hprim : ∀ ws : List (Fin d → ℤ),
      ws.Subperm vs → ws ≠ [] → ws.sum = 0 → ws.length = vs.length) :
    vs.length ≤ (2 * d * n + 1) ^ d := by
  by_cases hvs_nil : vs = []
  · subst hvs_nil; simp
  let L := vs.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hvs_nil
  let vR : Fin L → (Fin d → ℝ) := fun i j ↦ (vs[i] j : ℝ)
  have hvR_bound : ∀ (i : Fin L) (j : Fin d), |vR i j| ≤ (n : ℝ) := fun i j ↦ by
    dsimp only [vR]
    rw [← Int.cast_abs]
    exact Int.cast_le.mpr (hbound vs[i] (List.getElem_mem _) j)
  have hvR_sum : ∑ i : Fin L, vR i = 0 := by
    ext j
    have hsum_j : vs.sum j = 0 := congrFun hsum j
    have hlist_eq : (∑ i : Fin L, vs[i] j) = vs.sum j := by
      have h1 := list_map_sum_eq_fin_sum vs (fun x : Fin d → ℤ ↦ x j)
      have h2 : (vs.map fun x : Fin d → ℤ ↦ x j).sum = vs.sum j := by
        clear h1 hsum hsum_j hprim hbound hvR_bound hvs_nil hL_pos vR
        induction vs with
        | nil => simp
        | cons a tl ih => simp [ih]
      exact h1.symm.trans h2
    simp only [Finset.sum_apply, Pi.zero_apply, vR]
    norm_cast
    rw [hlist_eq, hsum_j]
  obtain ⟨σ, hσ⟩ := steinitz_rearrangement (Nat.cast_nonneg n) vR hvR_bound hvR_sum
  let pref : Fin L → (Fin d → ℤ) := fun m j ↦
    ∑ i ∈ univ.filter (fun i : Fin L ↦ i.1 < m.1), vs[σ i] j
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(d * n : ℤ)) (d * n : ℤ)
  have hpref_mem : ∀ m : Fin L, pref m ∈ box := fun m ↦
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by
      have hreal : |(pref m j : ℝ)| ≤ (d : ℝ) * (n : ℝ) := by
        have h := hσ m.1 m.2.le j
        simpa [pref, vR] using h
      rw [← Int.cast_abs] at hreal
      have hint : |pref m j| ≤ (d * n : ℤ) := by exact_mod_cast hreal
      exact abs_le.mp hint)
  have hpref_inj : Function.Injective pref := by
    intro m₁ m₂ heq
    by_contra hne
    have hval_ne : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hne
    suffices hlt : ∀ a b : Fin L, a.1 < b.1 → pref a = pref b → False by
      rcases lt_or_gt_of_ne hval_ne with h1 | h2
      · exact hlt m₁ m₂ h1 heq
      · exact hlt m₂ m₁ h2 heq.symm
    intro a b hab hab_eq
    let idxList : List (Fin L) := (List.finRange L).filter fun i ↦ a.1 ≤ i.1 ∧ i.1 < b.1
    let ws : List (Fin d → ℤ) := idxList.map fun i ↦ vs[σ i]
    have hws_subperm : ws.Subperm vs := by
      have hsub : ws.Sublist ((List.finRange L).map fun i ↦ vs[σ i]) :=
        List.Sublist.map _ List.filter_sublist
      have hperm : ((List.finRange L).map fun i ↦ vs[σ i]).Perm vs := by
        have hperm_idx : ((List.finRange L).map σ).Perm (List.finRange L) :=
          Equiv.Perm.map_finRange_perm σ
        have hmap_comp : ((List.finRange L).map fun i ↦ vs[σ i]) =
            ((List.finRange L).map σ).map (fun i : Fin L ↦ vs[i]) := by
          simp [Function.comp_def]
        rw [hmap_comp]
        exact (hperm_idx.map _).trans (List.Perm.of_eq (List.map_getElem_finRange vs))
      exact hsub.subperm.trans hperm.subperm
    have hws_ne : ws ≠ [] := by
      intro hnil
      have ha_mem : a ∈ idxList := List.mem_filter.mpr
        ⟨List.mem_finRange a, by simp [hab]⟩
      have hmap_mem : vs[σ a] ∈ ws := List.mem_map.mpr ⟨a, ha_mem, rfl⟩
      rw [hnil] at hmap_mem
      exact List.not_mem_nil hmap_mem
    have hws_sum : ws.sum = 0 := by
      ext j
      have hsum_fn : ∀ l : List (Fin L),
          (l.map fun i ↦ vs[σ i]).sum j = (l.map fun i ↦ vs[σ i] j).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, Pi.add_apply]
          rw [ih]
      rw [hsum_fn]
      have hfinset_eq : (idxList.map fun i ↦ vs[σ i] j).sum =
          ∑ i ∈ univ.filter (fun i : Fin L ↦ a.1 ≤ i.1 ∧ i.1 < b.1), vs[σ i] j := by
        have hnodup : idxList.Nodup := (List.nodup_finRange L).filter _
        rw [← List.sum_toFinset _ hnodup]
        congr 1; ext i; simp [idxList]
      rw [hfinset_eq]
      have hpart : univ.filter (fun i : Fin L ↦ i.1 < b.1) =
          univ.filter (fun i : Fin L ↦ i.1 < a.1) ∪
            univ.filter (fun i : Fin L ↦ a.1 ≤ i.1 ∧ i.1 < b.1) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      have hdisj : Disjoint (univ.filter (fun i : Fin L ↦ i.1 < a.1))
          (univ.filter (fun i : Fin L ↦ a.1 ≤ i.1 ∧ i.1 < b.1)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hadd := Finset.sum_union hdisj (f := fun i : Fin L ↦ vs[σ i] j)
      rw [← hpart] at hadd
      have heq_j : pref a j = pref b j := congrFun hab_eq j
      dsimp only [pref] at heq_j
      simp only [Pi.zero_apply]
      linarith
    have hlen_eq : ws.length = L := hprim ws hws_subperm hws_ne hws_sum
    have hnodup : idxList.Nodup := (List.nodup_finRange L).filter _
    have hcard_lt : #idxList.toFinset < L := by
      have hsub_ssub : idxList.toFinset ⊂ univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq_univ ↦ ?_⟩
        have hb_mem : b ∈ idxList.toFinset := by rw [heq_univ]; exact mem_univ b
        simp [idxList] at hb_mem
      calc #idxList.toFinset < #(univ : Finset (Fin L)) := Finset.card_lt_card hsub_ssub
        _ = L := Finset.card_fin L
    have hlen_ws : ws.length = #idxList.toFinset := by
      simp [ws, List.toFinset_card_of_nodup hnodup]
    omega
  calc vs.length = Fintype.card (Fin L) := (Fintype.card_fin L).symm
    _ ≤ #box := Finset.card_le_card_of_injOn pref (fun m _ ↦ hpref_mem m)
        (fun m₁ _ m₂ _ h ↦ hpref_inj h)
    _ = ∏ _j : Fin d, #(Finset.Icc (-(d * n : ℤ)) (d * n : ℤ)) := Fintype.card_piFinset _
    _ = (2 * d * n + 1) ^ d := by
        rw [Int.card_Icc]
        have h1 : (d * n : ℤ) + 1 - -(d * n : ℤ) = ((2 * d * n + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h1, Int.toNat_natCast]
        simp

end SteinitzLemma

end Papers.arxiv_2610_13556
