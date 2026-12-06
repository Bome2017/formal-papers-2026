module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28014.AffineProjection
public import Papers.arxiv_2606_28014.YoungConjugation

/-!
# Internal Symmetries and Affine Young Conjugation

Formalization of Sections 8.2–8.3 of Joe Fox and Thomas Garrity,
*The Natural Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An
Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 1279–1627).

## Main declarations

- **Internal symmetry** (Section 8.2): `youngConj_mem_extNablaZero_iff`,
  `youngConj_mem_extNablaOne_iff`, `youngConj_mem_extNablaDiag_iff`,
  `youngConj_mem_extTriZero_iff`, `youngConj_mem_extTriOne_iff`,
  `youngConj_mem_extTriDiag_iff`, `bijOn_youngConj_extTriZero_extNablaZero`,
  `bijOn_youngConj_extNablaZero_extTriZero`, `bijOn_youngConj_extTriOne_extNablaOne`,
  `bijOn_youngConj_extNablaOne_extTriOne`, `bijOn_youngConj_extTriDiag_extNablaDiag`,
  `bijOn_youngConj_extNablaDiag_extTriDiag`, `youngConj_extTriStepZero`,
  `youngConj_extTriStepOne`, `extTriStepZero_youngConj_extTriStepZero`,
  `extTriStepOne_youngConj_extTriStepOne`, `youngConj_extTriMap`,
  `extTriMap_youngConj_extTriMap`, `regionI`, `regionII`, `regionIII`, `regionIV`,
  `bijOn_youngConj_regionI_regionIII`, `bijOn_youngConj_regionIII_regionI`,
  `bijOn_youngConj_regionII`, `bijOn_youngConj_regionIV`, `nonempty_regions_I_to_IV`.
- **Affine Young conjugation** (Section 8.3): `affineYoungConj`, `affineYoungConj_one`,
  `affineYoungConj_eq_affineProj_youngConj`, `affineProj_youngConj`,
  `affineYoungConj_denom_eq`, `affineYoungConj_involutive`, `affineYoungConj_mem_domain`,
  `affineYoungConj_mem_affinePartSpace_iff`, `bijOn_affineYoungConj_affinePartSpace`,
  `affineYoungConj_mem_affineNablaZero_iff`, `affineYoungConj_mem_affineNablaOne_iff`,
  `affineYoungConj_mem_affineNablaDiag_iff`, `affineYoungConj_mem_affineTriZero_iff`,
  `affineYoungConj_mem_affineTriOne_iff`, `affineYoungConj_mem_affineTriDiag_iff`,
  `affineStepZero_affineYoungConj_affineStepZero`,
  `affineStepOne_affineYoungConj_affineStepOne`, `affineYoungConj_affineTriMap`,
  `affineTriMap_affineYoungConj_affineTriMap`, `affineYoungConj_one_witness`,
  `affineYoungConj_one_sourceFormula_counterexample`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Sections 8.2–8.3, lines
1279–1627):
- Section 8.2 (lines 1279–1591): subdomain duality, commuting
  branch diagrams (`youngConj_extTriStepZero`, `youngConj_extTriStepOne`,
  `extTriStepZero_youngConj_extTriStepZero`, `extTriStepOne_youngConj_extTriStepOne`), refined
  four-region internal symmetry, and nonemptiness of Regions I–IV.
- Section 8.3 (lines 1593–1627): non-homogeneous (affine) Young conjugation $\mathcal{Y}_A$,
  commutation with $\pi$, involutivity, affine subdomain duality, and $m = 1$ specialization.

## Formalization notes

- Line 1408 (`Garrity-Fox_Tree_Structure.tex`): inside the proof of Proposition 8.6,
  the second case writes $\tilde{\triangle}_0 \cap \tilde{\nabla}_0$ where the displayed condition
  $k_0 < k_m$ corresponds to $\tilde{\triangle}_0 \cap \tilde{\nabla}_1$; the proposition
  statement itself (lines 1370–1376) is accurate.
- Line 1624 (`Garrity-Fox_Tree_Structure.tex`): in `arXiv:2606.28014v2`, Section 8.3 already
  prints the corrected $m = 1$ formula `[(N - tu + u)(1 - t)]` (fixing an earlier draft typo that
  printed `[(N - tu + u (t_{m-1} - t_m)(1 - t)]`). `affineYoungConj_one` formalizes the `v2`
  formula directly, `affineYoungConj_one_witness` checks it on a concrete point, and
  `affineYoungConj_one_sourceFormula_counterexample` is retained as a historical witness.
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

section InternalSymmetry

private lemma youngConj_fst_branch_diff {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (youngConj m p).1 0 - ((youngConj m p).1 (idx1 m) + (youngConj m p).1 (Fin.last m)) =
      p.2 (Fin.last m) - p.2 0 := by
  have hm : 0 < m := NeZero.pos m
  have hdiff : (youngConj m p).1 0 - (youngConj m p).1 (idx1 m) = p.2 (Fin.last m) := by
    rw [youngConj_fst_zero, youngConj_fst_apply, val_idx1, Fin.sum_univ_castSucc]
    have hsum :
        ∑ j : Fin m, (if j.castSucc.val ≤ m - 1 then p.2 j.castSucc else 0) =
          ∑ j : Fin m, p.2 j.castSucc :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj : j.castSucc.val ≤ m - 1 := by simp; omega
        simp only [hj, ite_true]
    have hlast : ¬ (Fin.last m).val ≤ m - 1 := by simp; omega
    rw [Fin.sum_univ_castSucc, hsum]
    simp only [hlast, ite_false]
    ring
  rw [youngConj_fst_last]; linarith

private lemma bijOn_youngConj_of_iff {m : ℕ}
    {A B : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))}
    (hAB : ∀ p, youngConj m p ∈ B ↔ p ∈ A) : Set.BijOn (youngConj m) A B :=
  ⟨fun p hp ↦ (hAB p).mpr hp,
   fun _ _ _ _ h ↦ by simpa using congrArg (youngConj m) h,
   fun q hq ↦
     ⟨youngConj m q, (hAB (youngConj m q)).mp (by simpa using hq), youngConj_youngConj m q⟩⟩

/-- Dual characterization of $\tilde{\nabla}_0(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\nabla}_0(N) \iff p \in \tilde{\triangle}_0(N)$. -/
theorem youngConj_mem_extNablaZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extNablaZero m N ↔ p ∈ extTriZero m N := by
  simp only [mem_extNablaZero_iff, mem_extTriZero_iff, mem_triConeZero_iff,
    youngConj_mem_partSpace_iff, youngConj_snd_last, youngConj_snd_zero]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ ⟨(mem_partSpace_iff.mp hp).1, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-- Dual characterization of $\tilde{\nabla}_1(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\nabla}_1(N) \iff p \in \tilde{\triangle}_1(N)$. -/
theorem youngConj_mem_extNablaOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extNablaOne m N ↔ p ∈ extTriOne m N := by
  simp only [mem_extNablaOne_iff, mem_extTriOne_iff, mem_triConeOne_iff,
    youngConj_mem_partSpace_iff, youngConj_snd_last, youngConj_snd_zero]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ ⟨(mem_partSpace_iff.mp hp).1, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-- Dual characterization of $\tilde{\nabla}_D(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\nabla}_D(N) \iff p \in \tilde{\triangle}_D(N)$. -/
theorem youngConj_mem_extNablaDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extNablaDiag m N ↔ p ∈ extTriDiag m N := by
  simp only [mem_extNablaDiag_iff, mem_extTriDiag_iff, mem_triConeDiag_iff,
    youngConj_mem_partSpace_iff, youngConj_snd_last, youngConj_snd_zero]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ ⟨(mem_partSpace_iff.mp hp).1, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-- Dual characterization of $\tilde{\triangle}_0(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\triangle}_0(N) \iff p \in \tilde{\nabla}_0(N)$. -/
theorem youngConj_mem_extTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extTriZero m N ↔ p ∈ extNablaZero m N := by
  have hd := youngConj_fst_branch_diff p
  simp only [mem_extTriZero_iff, mem_triConeZero_iff, mem_extNablaZero_iff,
    youngConj_mem_partSpace_iff]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ by linarith [h.2],
      fun h ↦ ⟨(mem_partSpace_iff.mp (youngConj_mem_partSpace hp)).1, by linarith⟩⟩

/-- Dual characterization of $\tilde{\triangle}_1(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\triangle}_1(N) \iff p \in \tilde{\nabla}_1(N)$. -/
theorem youngConj_mem_extTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extTriOne m N ↔ p ∈ extNablaOne m N := by
  have hd := youngConj_fst_branch_diff p
  simp only [mem_extTriOne_iff, mem_triConeOne_iff, mem_extNablaOne_iff,
    youngConj_mem_partSpace_iff]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ by linarith [h.2],
      fun h ↦ ⟨(mem_partSpace_iff.mp (youngConj_mem_partSpace hp)).1, by linarith⟩⟩

/-- Dual characterization of $\tilde{\triangle}_D(N)$ under $\mathcal{Y}$:
$\mathcal{Y}(p) \in \tilde{\triangle}_D(N) \iff p \in \tilde{\nabla}_D(N)$. -/
theorem youngConj_mem_extTriDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extTriDiag m N ↔ p ∈ extNablaDiag m N := by
  have hd := youngConj_fst_branch_diff p
  simp only [mem_extTriDiag_iff, mem_triConeDiag_iff, mem_extNablaDiag_iff,
    youngConj_mem_partSpace_iff]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ by linarith [h.2],
      fun h ↦ ⟨(mem_partSpace_iff.mp (youngConj_mem_partSpace hp)).1, by linarith⟩⟩

/-- Bijection $\mathcal{Y} : \tilde{\triangle}_0(N) \to \tilde{\nabla}_0(N)$. -/
theorem bijOn_youngConj_extTriZero_extNablaZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extTriZero m N) (extNablaZero m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extNablaZero_iff

/-- Bijection $\mathcal{Y} : \tilde{\nabla}_0(N) \to \tilde{\triangle}_0(N)$. -/
theorem bijOn_youngConj_extNablaZero_extTriZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extNablaZero m N) (extTriZero m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extTriZero_iff

/-- Bijection $\mathcal{Y} : \tilde{\triangle}_1(N) \to \tilde{\nabla}_1(N)$. -/
theorem bijOn_youngConj_extTriOne_extNablaOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extTriOne m N) (extNablaOne m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extNablaOne_iff

/-- Bijection $\mathcal{Y} : \tilde{\nabla}_1(N) \to \tilde{\triangle}_1(N)$. -/
theorem bijOn_youngConj_extNablaOne_extTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extNablaOne m N) (extTriOne m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extTriOne_iff

/-- Bijection $\mathcal{Y} : \tilde{\triangle}_D(N) \to \tilde{\nabla}_D(N)$. -/
theorem bijOn_youngConj_extTriDiag_extNablaDiag {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extTriDiag m N) (extNablaDiag m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extNablaDiag_iff

/-- Bijection $\mathcal{Y} : \tilde{\nabla}_D(N) \to \tilde{\triangle}_D(N)$. -/
theorem bijOn_youngConj_extNablaDiag_extTriDiag {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extNablaDiag m N) (extTriDiag m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_extTriDiag_iff

/-- Intertwining of the zero branch with its inverse under Young conjugation:
$\mathcal{Y}(\tilde{T}_0(p)) = \tilde{T}_0^{-1}(\mathcal{Y}(p))$. -/
theorem youngConj_extTriStepZero {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConj m (extTriStepZero m p) = extTriStepZeroInv m (youngConj m p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · rw [youngConj_fst_zero, extTriStepZeroInv_fst_zero, Fin.sum_univ_castSucc,
        extTriStepZero_snd_last]
      have hpt : ∀ j : Fin m,
          (extTriStepZero m p).2 j.castSucc = p.2 j.succ + if j = 0 then p.2 0 else 0 :=
        fun j ↦ by
          rw [extTriStepZero_snd_castSucc]
          by_cases hj : j = 0
          · subst hj; rw [← idx1_eq_succ_zero]; simp [add_comm]
          · simp [hj]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [youngConj_fst_zero, youngConj_fst_last, Fin.sum_univ_succ]; ring
    · rw [youngConj_fst_apply, extTriStepZeroInv_fst_succ, youngConj_fst_apply,
        Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last m).val ≤ m - r.succ.val := by
        simp only [Fin.val_last, Fin.val_succ]; omega
      have hpt : ∀ j : Fin m,
          (if j.castSucc.val ≤ m - r.succ.val then (extTriStepZero m p).2 j.castSucc else 0) =
            (if j.val + 1 ≤ m - r.castSucc.val then p.2 j.succ else 0) +
              if j = 0 then p.2 0 else 0 := fun j ↦ by
        simp only [show j.castSucc.val ≤ m - r.succ.val ↔ j.val + 1 ≤ m - r.castSucc.val by
          simp; omega, extTriStepZero_snd_castSucc]
        by_cases hj : j = 0
        · subst hj
          have h01 : 1 ≤ m - r.val := by omega
          simp only [Fin.val_zero, zero_add, Fin.val_castSucc, h01, ite_true, idx1_eq_succ_zero]
          ring
        · simp [hj]
      simp only [hlast, ite_false, add_zero]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Fin.sum_univ_succ]
      have h0le : (0 : Fin (m + 1)).val ≤ m - r.castSucc.val := by simp
      have hsucc : ∀ j : Fin m,
          (if j.succ.val ≤ m - r.castSucc.val then p.2 j.succ else 0) =
            if j.val + 1 ≤ m - r.castSucc.val then p.2 j.succ else 0 := fun _ ↦ rfl
      simp_rw [h0le, ite_true, hsucc]; ring
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · rw [youngConj_snd_zero, extTriStepZeroInv_snd_zero, extTriStepZero_fst, triStepZero_last,
        youngConj_snd_last]
    · rw [youngConj_snd_succ, extTriStepZeroInv_snd_succ, extTriStepZero_fst]
      have hm : 0 < m := NeZero.pos m
      by_cases hr : r = 0
      · subst hr; simp only [Fin.val_zero, Nat.sub_zero, ite_true]
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := by rfl
        have hcast : (⟨m - 1, by omega⟩ : Fin (m + 1)) =
            (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).castSucc := by rfl
        rw [hlast, hcast, triStepZero_last, triStepZero_castSucc, Fin.succ_mk,
          show (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp; omega),
          youngConj_snd_zero, youngConj_snd_last]
      · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero fun hv ↦ hr (Fin.ext hv)
        let a : Fin m := ⟨m - 1 - r.val, by omega⟩
        let b : Fin m := ⟨m - r.val, by omega⟩
        let s : Fin m := ⟨r.val - 1, by omega⟩
        have hs : r.castSucc = s.succ := Fin.ext (by simp [s]; omega)
        have ha' : a.succ = ⟨m - 1 - s.val, by omega⟩ := Fin.ext (by simp [a, s]; omega)
        have hb' : b.succ = ⟨m - s.val, by omega⟩ := Fin.ext (by simp [b, s]; omega)
        rw [show (⟨m - 1 - r.val, by omega⟩ : Fin (m + 1)) = a.castSucc from rfl,
          show (⟨m - r.val, by omega⟩ : Fin (m + 1)) = b.castSucc from rfl,
          triStepZero_castSucc, triStepZero_castSucc, hs, youngConj_snd_succ, ha', hb']
        simp [hr]

/-- Intertwining of the one branch with its inverse under Young conjugation:
$\mathcal{Y}(\tilde{T}_1(p)) = \tilde{T}_1^{-1}(\mathcal{Y}(p))$. -/
theorem youngConj_extTriStepOne {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConj m (extTriStepOne m p) = extTriStepOneInv m (youngConj m p) := by
  have hlast_ne : Fin.last m ≠ 0 := by simp [Fin.ext_iff, NeZero.ne m]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · by_cases hi : i = 0
    · subst hi
      rw [youngConj_fst_zero, extTriStepOneInv_fst_apply]
      simp only [ite_true, youngConj_fst_zero, youngConj_fst_last]
      have hpt : ∀ j : Fin (m + 1),
          (extTriStepOne m p).2 j = p.2 j + if j = Fin.last m then p.2 0 else 0 := fun j ↦ by
        rw [extTriStepOne_snd_apply]; split_ifs with h <;> [subst h; skip] <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [youngConj_fst_apply, extTriStepOneInv_fst_apply]
      simp only [hi, ite_false, youngConj_fst_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val ≤ m - i.val
      · have hne : j ≠ Fin.last m := fun heq ↦ by
          have : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
          have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
        simp [hj, extTriStepOne_snd_apply, hne]
      · simp [hj]
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · rw [youngConj_snd_zero, extTriStepOneInv_snd_apply, youngConj_snd_zero,
        extTriStepOne_fst, triStepOne_apply]
      simp [hlast_ne, hlast_ne.symm]
    · rw [youngConj_snd_succ, extTriStepOneInv_snd_apply, extTriStepOne_fst]
      by_cases hrl : r.succ = Fin.last m
      · have hrval : r.val = m - 1 := by
          have := congrArg Fin.val hrl; simp only [Fin.val_succ, Fin.val_last] at this; omega
        have h0 : (⟨m - 1 - r.val, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [hrval])
        have h1 : (⟨m - r.val, by omega⟩ : Fin (m + 1)) = idx1 m :=
          Fin.ext (by simp only [val_idx1, hrval]; omega)
        rw [hrl, h0, h1, triStepOne_apply, triStepOne_apply, youngConj_snd_last,
          youngConj_snd_zero]
        simp only [ite_true, idx1_ne_zero m, ite_false]; ring
      · have hrlt : r.val + 1 < m := by
          have hne : r.val + 1 ≠ m := fun heq ↦ hrl (Fin.ext (by simp [heq]))
          omega
        have hne0 : (⟨m - 1 - r.val, by omega⟩ : Fin (m + 1)) ≠ 0 :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne1 : (⟨m - r.val, by omega⟩ : Fin (m + 1)) ≠ 0 :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [triStepOne_apply, triStepOne_apply, youngConj_snd_succ]
        simp [hrl, hne0, hne1]

/-- Commutation relation for the zero branch:
$\tilde{T}_0(\mathcal{Y}(\tilde{T}_0(p))) = \mathcal{Y}(p)$. -/
theorem extTriStepZero_youngConj_extTriStepZero {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZero m (youngConj m (extTriStepZero m p)) = youngConj m p := by
  rw [youngConj_extTriStepZero, extTriStepZero_extTriStepZeroInv]

/-- Commutation relation for the one branch:
$\tilde{T}_1(\mathcal{Y}(\tilde{T}_1(p))) = \mathcal{Y}(p)$. -/
theorem extTriStepOne_youngConj_extTriStepOne {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOne m (youngConj m (extTriStepOne m p)) = youngConj m p := by
  rw [youngConj_extTriStepOne, extTriStepOne_extTriStepOneInv]

/-- Global intertwining on $\tilde{\triangle}_0(N) \cup \tilde{\triangle}_1(N)$:
$\mathcal{Y}(\tilde{T}(p)) = \tilde{T}^{-1}(\mathcal{Y}(p))$. -/
theorem youngConj_extTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriZero m N ∪ extTriOne m N) :
    youngConj m (extTriMap m p) = extTriMapInv m (youngConj m p) := by
  rcases hp with h0 | h1
  · rw [extTriMap_eq_extTriStepZero_of_mem h0,
      extTriMapInv_eq_extTriStepZeroInv_of_mem (youngConj_mem_extNablaZero_iff.mpr h0),
      youngConj_extTriStepZero]
  · rw [extTriMap_eq_extTriStepOne_of_mem h1,
      extTriMapInv_eq_extTriStepOneInv_of_mem (youngConj_mem_extNablaOne_iff.mpr h1),
      youngConj_extTriStepOne]

/-- Global commutation on $\tilde{\triangle}_0(N) \cup \tilde{\triangle}_1(N)$:
$\tilde{T}(\mathcal{Y}(\tilde{T}(p))) = \mathcal{Y}(p)$. -/
theorem extTriMap_youngConj_extTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriZero m N ∪ extTriOne m N) :
    extTriMap m (youngConj m (extTriMap m p)) = youngConj m p := by
  rw [youngConj_extTriMap hp]
  refine extTriMap_extTriMapInv (N := N) ?_
  rcases hp with h0 | h1
  · exact Or.inl (youngConj_mem_extNablaZero_iff.mpr h0)
  · exact Or.inr (youngConj_mem_extNablaOne_iff.mpr h1)

/-- Region I of $\mathcal{P}_m(N)$: $\tilde{\triangle}_0(N) \cap \tilde{\nabla}_1(N)$. -/
def regionI (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  extTriZero m N ∩ extNablaOne m N

lemma regionI_def (m : ℕ) [NeZero m] (N : ℝ) :
    regionI m N = extTriZero m N ∩ extNablaOne m N := by rfl

@[simp, grind =]
lemma mem_regionI_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ regionI m N ↔ p ∈ extTriZero m N ∧ p ∈ extNablaOne m N := by rfl

/-- Region II of $\mathcal{P}_m(N)$: $\tilde{\triangle}_1(N) \cap \tilde{\nabla}_1(N)$. -/
def regionII (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  extTriOne m N ∩ extNablaOne m N

lemma regionII_def (m : ℕ) [NeZero m] (N : ℝ) :
    regionII m N = extTriOne m N ∩ extNablaOne m N := by rfl

@[simp, grind =]
lemma mem_regionII_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ regionII m N ↔ p ∈ extTriOne m N ∧ p ∈ extNablaOne m N := by rfl

/-- Region III of $\mathcal{P}_m(N)$: $\tilde{\triangle}_1(N) \cap \tilde{\nabla}_0(N)$. -/
def regionIII (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  extTriOne m N ∩ extNablaZero m N

lemma regionIII_def (m : ℕ) [NeZero m] (N : ℝ) :
    regionIII m N = extTriOne m N ∩ extNablaZero m N := by rfl

@[simp, grind =]
lemma mem_regionIII_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ regionIII m N ↔ p ∈ extTriOne m N ∧ p ∈ extNablaZero m N := by rfl

/-- Region IV of $\mathcal{P}_m(N)$: $\tilde{\triangle}_0(N) \cap \tilde{\nabla}_0(N)$. -/
def regionIV (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  extTriZero m N ∩ extNablaZero m N

lemma regionIV_def (m : ℕ) [NeZero m] (N : ℝ) :
    regionIV m N = extTriZero m N ∩ extNablaZero m N := by rfl

@[simp, grind =]
lemma mem_regionIV_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ regionIV m N ↔ p ∈ extTriZero m N ∧ p ∈ extNablaZero m N := by rfl

/-- Characterization of $\mathcal{Y}(p) \in \mathrm{Region\ I}$. -/
@[grind =]
theorem youngConj_mem_regionI_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ regionI m N ↔ p ∈ regionIII m N := by
  simp only [mem_regionI_iff, mem_regionIII_iff, youngConj_mem_extTriZero_iff,
    youngConj_mem_extNablaOne_iff, and_comm]

/-- Characterization of $\mathcal{Y}(p) \in \mathrm{Region\ II}$. -/
@[grind =]
theorem youngConj_mem_regionII_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ regionII m N ↔ p ∈ regionII m N := by
  simp only [mem_regionII_iff, youngConj_mem_extTriOne_iff, youngConj_mem_extNablaOne_iff,
    and_comm]

/-- Characterization of $\mathcal{Y}(p) \in \mathrm{Region\ III}$. -/
@[grind =]
theorem youngConj_mem_regionIII_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ regionIII m N ↔ p ∈ regionI m N := by
  simp only [mem_regionIII_iff, mem_regionI_iff, youngConj_mem_extTriOne_iff,
    youngConj_mem_extNablaZero_iff, and_comm]

/-- Characterization of $\mathcal{Y}(p) \in \mathrm{Region\ IV}$. -/
@[grind =]
theorem youngConj_mem_regionIV_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ regionIV m N ↔ p ∈ regionIV m N := by
  simp only [mem_regionIV_iff, youngConj_mem_extTriZero_iff, youngConj_mem_extNablaZero_iff,
    and_comm]

/-- Internal symmetry: $\mathcal{Y}$ maps Region I bijectively onto Region III. -/
theorem bijOn_youngConj_regionI_regionIII {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (regionI m N) (regionIII m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_regionIII_iff

/-- Internal symmetry: $\mathcal{Y}$ maps Region III bijectively onto Region I. -/
theorem bijOn_youngConj_regionIII_regionI {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (regionIII m N) (regionI m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_regionI_iff

/-- Internal symmetry: $\mathcal{Y}$ maps Region II bijectively onto itself. -/
theorem bijOn_youngConj_regionII {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (regionII m N) (regionII m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_regionII_iff

/-- Internal symmetry: $\mathcal{Y}$ maps Region IV bijectively onto itself. -/
theorem bijOn_youngConj_regionIV {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (regionIV m N) (regionIV m N) :=
  bijOn_youngConj_of_iff fun _ ↦ youngConj_mem_regionIV_iff

private lemma scale_mem_partSpace_of_pos {m : ℕ} {N : ℝ} (hN : 0 < N)
    {lam k : Fin (m + 1) → ℝ} (hlam : lam ∈ triCone m) (hk : ∀ i, 0 < k i) :
    let c := N / ∑ i : Fin (m + 1), lam i * k i
    (lam, fun i ↦ c * k i) ∈ partSpace m N ∧ 0 < c := by
  intro c
  have hD : 0 < ∑ i : Fin (m + 1), lam i * k i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (triCone_pos hlam i) (hk i)) Finset.univ_nonempty
  refine ⟨mem_partSpace_iff.mpr ⟨hlam, fun i ↦ mul_pos (div_pos hN hD) (hk i), ?_⟩,
    div_pos hN hD⟩
  have hmul : ∀ i : Fin (m + 1), lam i * (c * k i) = c * (lam i * k i) := fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum]
  exact div_mul_cancel₀ N hD.ne'

/-- Non-vacuity: Regions I, II, III, and IV are all nonempty for every $m \ge 1$ and $N > 0$. -/
theorem nonempty_regions_I_to_IV {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) :
    (regionI m N).Nonempty ∧ (regionII m N).Nonempty ∧
      (regionIII m N).Nonempty ∧ (regionIV m N).Nonempty := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  have hlast_ne : Fin.last m ≠ 0 := by simp [Fin.ext_iff, NeZero.ne m]
  let lam0 : Fin (m + 1) → ℝ := fun i ↦ 2 * m + 1 - i.val
  have hlam0 : lam0 ∈ triConeZero m := by
    rw [mem_triConeZero_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ ?_, by dsimp [lam0]; linarith⟩, ?_⟩
    · dsimp [lam0]; simp only [Nat.cast_add, Nat.cast_one]; linarith
    · dsimp [lam0]; simp only [val_idx1, Nat.cast_one]; linarith
  let lam1 : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 3 * m + 1 else m + 1 - i.val
  have hlam1 : lam1 ∈ triConeOne m := by
    rw [mem_triConeOne_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ ?_, by simp only [lam1, hlast_ne, ite_false, Fin.val_last]; linarith⟩, ?_⟩
    · rw [show lam1 i.succ = m + 1 - (i.val + 1 : ℕ) from by simp [lam1, Fin.succ_ne_zero]]
      by_cases hi : i = 0
      · subst hi
        simp only [Fin.castSucc_zero', Fin.val_zero, zero_add, Nat.cast_one, ite_true, lam1]
        linarith
      · have hci : i.castSucc ≠ 0 := fun heq ↦ hi (Fin.ext (by simpa using congrArg Fin.val heq))
        simp only [lam1, hci, ite_false, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith
    · dsimp [lam1]; simp [hlast_ne]; linarith
  let k0 : Fin (m + 1) → ℝ := fun i ↦ m + 1 - i.val
  have hk0 : ∀ i, 0 < k0 i := fun i ↦ by
    have : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [k0]; linarith
  have hk0_lt : k0 (Fin.last m) < k0 0 := by dsimp [k0]; simp only [Nat.cast_zero]; linarith
  let k1 : Fin (m + 1) → ℝ := fun i ↦ i.val + 1
  have hk1 : ∀ i, 0 < k1 i := fun i ↦ by dsimp [k1]; positivity
  have hk1_lt : k1 0 < k1 (Fin.last m) := by dsimp [k1]; simp only [Nat.cast_zero]; linarith
  obtain ⟨hp01, hc01⟩ := scale_mem_partSpace_of_pos hN (mem_triConeZero_iff.mp hlam0).1 hk1
  obtain ⟨hp11, hc11⟩ := scale_mem_partSpace_of_pos hN (mem_triConeOne_iff.mp hlam1).1 hk1
  obtain ⟨hp10, hc10⟩ := scale_mem_partSpace_of_pos hN (mem_triConeOne_iff.mp hlam1).1 hk0
  obtain ⟨hp00, hc00⟩ := scale_mem_partSpace_of_pos hN (mem_triConeZero_iff.mp hlam0).1 hk0
  exact ⟨⟨_, mem_extTriZero_iff.mpr ⟨hp01, hlam0⟩,
      mem_extNablaOne_iff.mpr ⟨hp01, mul_lt_mul_of_pos_left hk1_lt hc01⟩⟩,
    ⟨_, mem_extTriOne_iff.mpr ⟨hp11, hlam1⟩,
      mem_extNablaOne_iff.mpr ⟨hp11, mul_lt_mul_of_pos_left hk1_lt hc11⟩⟩,
    ⟨_, mem_extTriOne_iff.mpr ⟨hp10, hlam1⟩,
      mem_extNablaZero_iff.mpr ⟨hp10, mul_lt_mul_of_pos_left hk0_lt hc10⟩⟩,
    ⟨_, mem_extTriZero_iff.mpr ⟨hp00, hlam0⟩,
      mem_extNablaZero_iff.mpr ⟨hp00, mul_lt_mul_of_pos_left hk0_lt hc00⟩⟩⟩

end InternalSymmetry

section AffineYoung

/-- The affine (non-homogeneous) Young conjugation map $\mathcal{Y}_A$ on
$\mathbb{R}^m \times \mathbb{R}^m$, induced via the Teichmüller normalization $t_0 = 1$ and
$u_0 = N - \sum_{i=1}^m t_i u_i$. -/
noncomputable def affineYoungConj (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  let u₀ : ℝ := N - ∑ j : Fin m, q.1 j * q.2 j
  let S : ℝ := u₀ + ∑ j : Fin m, q.2 j
  (fun i : Fin m ↦ (u₀ + ∑ j : Fin m, if j.val + i.val + 1 < m then q.2 j else 0) / S,
   fun i : Fin m ↦
     S * ((Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - 1 - i.val, by omega⟩ -
       (Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - i.val, by omega⟩))

lemma affineYoungConj_def (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineYoungConj m N q =
      (let u₀ : ℝ := N - ∑ j : Fin m, q.1 j * q.2 j
       let S : ℝ := u₀ + ∑ j : Fin m, q.2 j
       (fun i : Fin m ↦ (u₀ + ∑ j : Fin m, if j.val + i.val + 1 < m then q.2 j else 0) / S,
        fun i : Fin m ↦
          S * ((Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - 1 - i.val, by omega⟩ -
            (Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - i.val, by omega⟩))) := by rfl

@[simp, grind =]
lemma affineYoungConj_fst_apply (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineYoungConj m N q).1 i =
      (N - ∑ j : Fin m, q.1 j * q.2 j +
          ∑ j : Fin m, if j.val + i.val + 1 < m then q.2 j else 0) /
        (N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j) := by rfl

@[simp, grind =]
lemma affineYoungConj_snd_apply (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineYoungConj m N q).2 i =
      (N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j) *
        ((Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - 1 - i.val, by omega⟩ -
          (Fin.cases 1 q.1 : Fin (m + 1) → ℝ) ⟨m - i.val, by omega⟩) := by rfl

/-- Specialization of `affineYoungConj` to dimension $m = 1$:
$(t, u) \mapsto ((N - tu) / (N - tu + u),\; (N - tu + u)(1 - t))$. -/
theorem affineYoungConj_one (N : ℝ) (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    affineYoungConj 1 N q =
      (fun _ ↦ (N - q.1 0 * q.2 0) / (N - q.1 0 * q.2 0 + q.2 0),
       fun _ ↦ (N - q.1 0 * q.2 0 + q.2 0) * (1 - q.1 0)) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · simp [affineYoungConj_fst_apply]
  · simp only [affineYoungConj_snd_apply, Fin.sum_univ_one]
    dsimp
    rw [← Fin.succ_zero_eq_one, Fin.cases_succ]

/-- `affineYoungConj` factors through `affineSection`, `youngConj`, and `affineProj`. -/
theorem affineYoungConj_eq_affineProj_youngConj (m : ℕ) (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineYoungConj m N q = affineProj m (youngConj m (affineSection m N q)) := by
  have hcons_eq : ∀ i : Fin (m + 1),
      (Fin.cases (1 : ℝ) q.1 : Fin (m + 1) → ℝ) i = (Fin.cons (1 : ℝ) q.1 : Fin (m + 1) → ℝ) i :=
    fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [affineYoungConj_fst_apply, affineProj_fst, youngConj_fst_apply,
      affineSection_snd, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_le, ite_true,
      Fin.cons_zero, Fin.cons_succ, Nat.sub_zero]
    have h0 : ∀ j : Fin m, j.succ.val ≤ m := fun j ↦ j.isLt
    have hi : ∀ j : Fin m, j.succ.val ≤ m - i.succ.val ↔ j.val + i.val + 1 < m :=
      fun j ↦ by simp; omega
    simp only [h0, ite_true, hi]
  · simp only [affineYoungConj_snd_apply, affineProj_snd, youngConj_fst_zero,
      youngConj_snd_succ, affineSection_fst, affineSection_snd, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, hcons_eq]

private lemma youngConj_teichSmul (m : ℕ) (c : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConj m (c⁻¹ • p.1, c • p.2) = (c • (youngConj m p).1, c⁻¹ • (youngConj m p).2) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [youngConj_fst_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  · refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [mul_sub]

private lemma affineProj_teichSmul (m : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    affineProj m (c • p.1, c⁻¹ • p.2) = affineProj m p := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [affineProj_fst, mul_div_mul_left _ _ hc]
  · simp only [affineProj_snd, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm c (p.1 0), mul_assoc (p.1 0) c c⁻¹, mul_inv_cancel₀ hc, mul_one]

private lemma affineSection_affineProj_of_sum {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hsum : ∑ i, p.1 i * p.2 i = N)
    (hp0 : p.1 0 ≠ 0) :
    affineSection m N (affineProj m p) = ((p.1 0)⁻¹ • p.1, p.1 0 • p.2) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · refine Fin.cases (by simp [inv_mul_cancel₀ hp0]) (fun r ↦ ?_) i
    simp [div_eq_inv_mul]
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp only [affineSection_snd, Fin.cons_zero, affineProj_fst, affineProj_snd,
        Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ j : Fin m, (p.1 j.succ / p.1 0) * (p.1 0 * p.2 j.succ) =
          p.1 j.succ * p.2 j.succ := fun j ↦ by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hp0]
      simp_rw [hterm]
      rw [← hsum, Fin.sum_univ_succ]; ring
    · simp

/-- Commutation of the affine projection $\pi$ with Young conjugation:
$\pi(\mathcal{Y}(p)) = \mathcal{Y}_A(\pi(p))$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_youngConj {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (youngConj m p) = affineYoungConj m N (affineProj m p) := by
  have hp0 : p.1 0 ≠ 0 := triCone_ne_zero (mem_partSpace_iff.mp hp).1 0
  rw [affineYoungConj_eq_affineProj_youngConj, affineSection_affineProj hp, teichNorm_def,
    youngConj_teichSmul, affineProj_teichSmul m hp0]

private lemma youngConj_affineSection_fst_zero (m : ℕ) (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (youngConj m (affineSection m N q)).1 0 =
      N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j := by
  simp [affineSection_snd, Fin.sum_univ_succ]

private lemma sum_mul_affineSection_local (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    ∑ i : Fin (m + 1), (affineSection m N q).1 i * (affineSection m N q).2 i = N := by
  simp [affineSection_fst, affineSection_snd, Fin.sum_univ_succ]

private lemma sum_mul_affineYoungConj_eq {m : ℕ} {N : ℝ} {q : (Fin m → ℝ) × (Fin m → ℝ)}
    (hp0 : (youngConj m (affineSection m N q)).1 0 ≠ 0) :
    ∀ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j =
      (youngConj m (affineSection m N q)).1 j.succ *
        (youngConj m (affineSection m N q)).2 j.succ :=
  fun j ↦ by
    rw [affineYoungConj_eq_affineProj_youngConj, affineProj_fst, affineProj_snd]
    dsimp only
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hp0]

/-- The affine Young conjugation denominator $S = N - \sum t_i u_i + \sum u_i$ is invariant under
`affineYoungConj`. -/
theorem affineYoungConj_denom_eq (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ))
    (hS : N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j ≠ 0) :
    N - ∑ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j +
        ∑ j : Fin m, (affineYoungConj m N q).2 j =
      N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j := by
  let p := youngConj m (affineSection m N q)
  have hp0 : p.1 0 = N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j :=
    youngConj_affineSection_fst_zero m N q
  have hp0_ne : p.1 0 ≠ 0 := hp0 ▸ hS
  have hsum : ∑ i : Fin (m + 1), p.1 i * p.2 i = N :=
    (sum_mul_youngConj m _).trans (sum_mul_affineSection_local m N q)
  have hterm : ∑ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j =
      ∑ j : Fin m, p.1 j.succ * p.2 j.succ :=
    Finset.sum_congr rfl fun j _ ↦ sum_mul_affineYoungConj_eq hp0_ne j
  have hsum2 : ∑ j : Fin m, (affineYoungConj m N q).2 j = ∑ j : Fin m, p.1 0 * p.2 j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [affineYoungConj_eq_affineProj_youngConj, affineProj_snd]
  have hlhs : N - ∑ j : Fin m, p.1 j.succ * p.2 j.succ + ∑ j : Fin m, p.1 0 * p.2 j.succ =
      p.1 0 * ∑ i : Fin (m + 1), p.2 i := by
    have hsplit : N - ∑ j : Fin m, p.1 j.succ * p.2 j.succ = p.1 0 * p.2 0 := by
      rw [← hsum, Fin.sum_univ_succ]; ring
    rw [hsplit, Fin.sum_univ_succ, mul_add, ← Finset.mul_sum]
  have htot : ∑ i : Fin (m + 1), p.2 i = 1 := by
    have := congrArg (fun x ↦ x.1 0) (youngConj_youngConj m (affineSection m N q))
    rw [youngConj_fst_zero] at this; simpa [p] using this
  rw [hterm, hsum2, hlhs, htot, mul_one, hp0]

/-- Affine Young conjugation is an involution on the locus where $u_0 + \sum_{i=1}^m u_i \ne 0$. -/
theorem affineYoungConj_involutive {m : ℕ} {N : ℝ} {q : (Fin m → ℝ) × (Fin m → ℝ)}
    (hS : N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j ≠ 0) :
    affineYoungConj m N (affineYoungConj m N q) = q := by
  let p := youngConj m (affineSection m N q)
  have hp0_ne : p.1 0 ≠ 0 := (youngConj_affineSection_fst_zero m N q) ▸ hS
  have hsum : ∑ i : Fin (m + 1), p.1 i * p.2 i = N :=
    (sum_mul_youngConj m _).trans (sum_mul_affineSection_local m N q)
  rw [affineYoungConj_eq_affineProj_youngConj, affineYoungConj_eq_affineProj_youngConj]
  change affineProj m (youngConj m (affineSection m N (affineProj m p))) = q
  rw [affineSection_affineProj_of_sum hsum hp0_ne, youngConj_teichSmul,
    youngConj_youngConj, affineProj_teichSmul m hp0_ne, affineProj_affineSection]

/-- On the affine partition domain ($1 > t_1 > \dots > t_m > 0$, $u_i > 0$, $N - \sum t_i u_i >
0$), `affineYoungConj` preserves all domain inequalities and has strictly positive denominator. -/
theorem affineYoungConj_mem_domain {m : ℕ} {N : ℝ} {q : (Fin m → ℝ) × (Fin m → ℝ)}
    (ht_lt : ∀ i : Fin m, q.1 i < 1) (ht_anti : StrictAnti q.1)
    (ht_pos : ∀ i : Fin m, 0 < q.1 i) (hu_pos : ∀ i : Fin m, 0 < q.2 i)
    (hu0_pos : 0 < N - ∑ j : Fin m, q.1 j * q.2 j) :
    0 < N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j ∧
      (∀ i : Fin m, (affineYoungConj m N q).1 i < 1) ∧ StrictAnti (affineYoungConj m N q).1 ∧
      (∀ i : Fin m, 0 < (affineYoungConj m N q).1 i) ∧
      (∀ i : Fin m, 0 < (affineYoungConj m N q).2 i) ∧
      0 < N - ∑ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j := by
  have hu_nonneg : 0 ≤ ∑ j : Fin m, q.2 j := Finset.sum_nonneg fun j _ ↦ (hu_pos j).le
  have hS : 0 < N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j := by linarith
  have hlift_cone : (affineSection m N q).1 ∈ triCone m := by
    rw [mem_triCone_iff]
    refine ⟨fun a b hab ↦ ?_, Fin.cases (by simp) (fun r ↦ ?_) (Fin.last m)⟩
    · refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
      · obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hab)
        simpa using ht_lt b'
      · obtain ⟨b', rfl⟩ :=
          Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (Fin.lt_trans (Fin.succ_pos a') hab))
        simpa using ht_anti (Fin.succ_lt_succ_iff.mp hab)
    · simpa using ht_pos r
  have hy_part : youngConj m (affineSection m N q) ∈ partSpace m N := youngConj_mem_partSpace
    (mem_partSpace_iff.mpr
      ⟨hlift_cone, Fin.cases (by simpa using hu0_pos) (fun r ↦ by simpa using hu_pos r),
        sum_mul_affineSection_local m N q⟩)
  have hy_part' := mem_partSpace_iff.mp hy_part
  have hy_cone' := mem_triCone_iff.mp hy_part'.1
  let p := youngConj m (affineSection m N q)
  have hp0 : 0 < p.1 0 := triCone_pos hy_part'.1 0
  have hu0' : N - ∑ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j =
      p.1 0 * p.2 0 := by
    have hterm : ∀ j : Fin m, (affineYoungConj m N q).1 j * (affineYoungConj m N q).2 j =
        p.1 j.succ * p.2 j.succ := fun j ↦ sum_mul_affineYoungConj_eq hp0.ne' j
    simp_rw [hterm]; rw [← hy_part'.2.2, Fin.sum_univ_succ]; ring
  refine ⟨hS, fun i ↦ ?_, fun a b hab ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [affineYoungConj_eq_affineProj_youngConj, affineProj_fst]
    exact (div_lt_one hp0).mpr (hy_cone'.1 (Fin.succ_pos i))
  · rw [affineYoungConj_eq_affineProj_youngConj, affineProj_fst]
    exact div_lt_div_of_pos_right (hy_cone'.1 (Fin.succ_lt_succ_iff.mpr hab)) hp0
  · rw [affineYoungConj_eq_affineProj_youngConj, affineProj_fst]
    exact div_pos (triCone_pos hy_part'.1 i.succ) hp0
  · rw [affineYoungConj_eq_affineProj_youngConj, affineProj_snd]
    exact mul_pos hp0 (hy_part'.2.1 i.succ)
  · rw [hu0']; exact mul_pos hp0 (hy_part'.2.1 0)

/-- `affineYoungConj` preserves `affinePartSpace m N`. -/
theorem affineYoungConj_mem_affinePartSpace {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affinePartSpace m N := by
  rw [affineYoungConj_eq_affineProj_youngConj]
  exact affineProj_mem_affinePartSpace (youngConj_mem_partSpace (affineSection_mem_partSpace hq))

/-- Membership invariance of $\tilde{\triangle}_m^A(N)$ under $\mathcal{Y}_A$. -/
@[grind =]
theorem affineYoungConj_mem_affinePartSpace_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineYoungConj m N q ∈ affinePartSpace m N ↔ q ∈ affinePartSpace m N := by
  refine ⟨fun hy ↦ ?_, affineYoungConj_mem_affinePartSpace⟩
  have hS : N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j ≠ 0 := by
    intro h0
    have hpos := affineSimplex_pos (mem_affinePartSpace_iff.mp hy).1 (affineIdxLast m)
    rw [affineYoungConj_fst_apply, h0, div_zero] at hpos
    exact lt_irrefl 0 hpos
  have hq := affineYoungConj_mem_affinePartSpace hy
  rwa [affineYoungConj_involutive hS] at hq

/-- `affineYoungConj` is a bijection on `affinePartSpace m N`. -/
theorem bijOn_affineYoungConj_affinePartSpace {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affinePartSpace m N) (affinePartSpace m N) := by
  have hS : ∀ q ∈ affinePartSpace m N,
      N - ∑ j : Fin m, q.1 j * q.2 j + ∑ j : Fin m, q.2 j ≠ 0 := fun q hq ↦ by
    have hq' := mem_affinePartSpace_iff.mp hq
    have hsum : 0 ≤ ∑ j : Fin m, q.2 j := Finset.sum_nonneg fun j _ ↦ (hq'.2.1 j).le
    linarith [hq'.2.2]
  refine ⟨fun _ hq ↦ affineYoungConj_mem_affinePartSpace hq,
    fun q₁ hq₁ q₂ hq₂ h ↦ ?_,
    fun q hq ↦ ⟨affineYoungConj m N q, affineYoungConj_mem_affinePartSpace hq,
      affineYoungConj_involutive (hS q hq)⟩⟩
  have h1 := congrArg (affineYoungConj m N) h
  rwa [affineYoungConj_involutive (hS q₁ hq₁), affineYoungConj_involutive (hS q₂ hq₂)] at h1

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\nabla}_0^A(N) \iff
q \in \tilde{\triangle}_0^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineNablaZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineNablaZero m N ↔ q ∈ affineTriZero m N := by
  have hs := affineSection_mem_partSpace hq
  have hys := youngConj_mem_partSpace hs
  rw [affineYoungConj_eq_affineProj_youngConj, affineProj_mem_affineNablaZero_iff hys,
    youngConj_mem_extNablaZero_iff, ← affineProj_mem_affineTriZero_iff hs,
    affineProj_affineSection]

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\nabla}_1^A(N) \iff
q \in \tilde{\triangle}_1^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineNablaOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineNablaOne m N ↔ q ∈ affineTriOne m N := by
  have hs := affineSection_mem_partSpace hq
  have hys := youngConj_mem_partSpace hs
  rw [affineYoungConj_eq_affineProj_youngConj, affineProj_mem_affineNablaOne_iff hys,
    youngConj_mem_extNablaOne_iff, ← affineProj_mem_affineTriOne_iff hs,
    affineProj_affineSection]

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\nabla}_D^A(N) \iff
q \in \tilde{\triangle}_D^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineNablaDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineNablaDiag m N ↔ q ∈ affineTriDiag m N := by
  have hy := affineYoungConj_mem_affinePartSpace hq
  have hq' := mem_affinePartSpace_iff.mp hq
  have hy' := mem_affinePartSpace_iff.mp hy
  have hq_diag : q ∈ affineTriDiag m N ↔
      q ∉ affineTriZero m N ∧ q ∉ affineTriOne m N := by
    simp only [mem_affineTriDiag_iff, mem_affineSimplexDiag_iff, mem_affineTriZero_iff,
      mem_affineSimplexZero_iff, mem_affineTriOne_iff, mem_affineSimplexOne_iff,
      hq, hq'.1, true_and, not_lt]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
  have hy_diag : affineYoungConj m N q ∈ affineNablaDiag m N ↔
      affineYoungConj m N q ∉ affineNablaZero m N ∧
        affineYoungConj m N q ∉ affineNablaOne m N := by
    simp only [mem_affineNablaDiag_iff, mem_affineNablaZero_iff, mem_affineNablaOne_iff,
      hy, true_and, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.symm.le⟩, fun h ↦ le_antisymm h.1 h.2⟩
  rw [hy_diag, hq_diag, affineYoungConj_mem_affineNablaZero_iff hq,
    affineYoungConj_mem_affineNablaOne_iff hq]

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\triangle}_0^A(N) \iff
q \in \tilde{\nabla}_0^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineTriZero m N ↔ q ∈ affineNablaZero m N := by
  have hs := affineSection_mem_partSpace hq
  have hys := youngConj_mem_partSpace hs
  rw [affineYoungConj_eq_affineProj_youngConj, affineProj_mem_affineTriZero_iff hys,
    youngConj_mem_extTriZero_iff, ← affineProj_mem_affineNablaZero_iff hs,
    affineProj_affineSection]

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\triangle}_1^A(N) \iff
q \in \tilde{\nabla}_1^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineTriOne m N ↔ q ∈ affineNablaOne m N := by
  have hs := affineSection_mem_partSpace hq
  have hys := youngConj_mem_partSpace hs
  rw [affineYoungConj_eq_affineProj_youngConj, affineProj_mem_affineTriOne_iff hys,
    youngConj_mem_extTriOne_iff, ← affineProj_mem_affineNablaOne_iff hs,
    affineProj_affineSection]

/-- Affine subdomain duality: $\mathcal{Y}_A(q) \in \tilde{\triangle}_D^A(N) \iff
q \in \tilde{\nabla}_D^A(N)$ for $q \in \tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineTriDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineTriDiag m N ↔ q ∈ affineNablaDiag m N := by
  have hy := affineYoungConj_mem_affinePartSpace hq
  have hy' := mem_affinePartSpace_iff.mp hy
  have hq_diag : q ∈ affineNablaDiag m N ↔
      q ∉ affineNablaZero m N ∧ q ∉ affineNablaOne m N := by
    simp only [mem_affineNablaDiag_iff, mem_affineNablaZero_iff, mem_affineNablaOne_iff,
      hq, true_and, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.symm.le⟩, fun h ↦ le_antisymm h.1 h.2⟩
  have hy_diag : affineYoungConj m N q ∈ affineTriDiag m N ↔
      affineYoungConj m N q ∉ affineTriZero m N ∧
        affineYoungConj m N q ∉ affineTriOne m N := by
    simp only [mem_affineTriDiag_iff, mem_affineSimplexDiag_iff, mem_affineTriZero_iff,
      mem_affineSimplexZero_iff, mem_affineTriOne_iff, mem_affineSimplexOne_iff,
      hy, hy'.1, true_and, not_lt]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
  rw [hy_diag, hq_diag, affineYoungConj_mem_affineTriZero_iff hq,
    affineYoungConj_mem_affineTriOne_iff hq]

private lemma bijOn_affineYoungConj_sub_of_iff {m : ℕ} [NeZero m] {N : ℝ}
    {A B : Set ((Fin m → ℝ) × (Fin m → ℝ))}
    (hA : A ⊆ affinePartSpace m N) (hB : B ⊆ affinePartSpace m N)
    (hAB : ∀ q ∈ affinePartSpace m N, affineYoungConj m N q ∈ B ↔ q ∈ A) :
    Set.BijOn (affineYoungConj m N) A B := by
  have hinv : ∀ q ∈ affinePartSpace m N, affineYoungConj m N (affineYoungConj m N q) = q :=
    fun q hq ↦ affineYoungConj_involutive (by
      have hq' := mem_affinePartSpace_iff.mp hq
      have hsum : 0 ≤ ∑ j : Fin m, q.2 j := Finset.sum_nonneg fun j _ ↦ (hq'.2.1 j).le
      linarith [hq'.2.2])
  refine ⟨fun q hq ↦ (hAB q (hA hq)).mpr hq,
    fun q₁ hq₁ q₂ hq₂ h ↦ ?_,
    fun q hq ↦ ⟨affineYoungConj m N q,
      (hAB _ (affineYoungConj_mem_affinePartSpace (hB hq))).mp
        (by rwa [hinv q (hB hq)]),
      hinv q (hB hq)⟩⟩
  have h1 := congrArg (affineYoungConj m N) h
  rwa [hinv q₁ (hA hq₁), hinv q₂ (hA hq₂)] at h1

/-- Bijection $\mathcal{Y}_A : \tilde{\triangle}_0^A(N) \to \tilde{\nabla}_0^A(N)$. -/
theorem bijOn_affineYoungConj_affineTriZero_affineNablaZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineTriZero m N) (affineNablaZero m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineTriZero_iff.mp h).1) (fun _ h ↦ (mem_affineNablaZero_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineNablaZero_iff hq

/-- Bijection $\mathcal{Y}_A : \tilde{\nabla}_0^A(N) \to \tilde{\triangle}_0^A(N)$. -/
theorem bijOn_affineYoungConj_affineNablaZero_affineTriZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineNablaZero m N) (affineTriZero m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineNablaZero_iff.mp h).1) (fun _ h ↦ (mem_affineTriZero_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineTriZero_iff hq

/-- Bijection $\mathcal{Y}_A : \tilde{\triangle}_1^A(N) \to \tilde{\nabla}_1^A(N)$. -/
theorem bijOn_affineYoungConj_affineTriOne_affineNablaOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineTriOne m N) (affineNablaOne m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineTriOne_iff.mp h).1) (fun _ h ↦ (mem_affineNablaOne_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineNablaOne_iff hq

/-- Bijection $\mathcal{Y}_A : \tilde{\nabla}_1^A(N) \to \tilde{\triangle}_1^A(N)$. -/
theorem bijOn_affineYoungConj_affineNablaOne_affineTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineNablaOne m N) (affineTriOne m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineNablaOne_iff.mp h).1) (fun _ h ↦ (mem_affineTriOne_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineTriOne_iff hq

/-- Bijection $\mathcal{Y}_A : \tilde{\triangle}_D^A(N) \to \tilde{\nabla}_D^A(N)$. -/
theorem bijOn_affineYoungConj_affineTriDiag_affineNablaDiag {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineTriDiag m N) (affineNablaDiag m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineTriDiag_iff.mp h).1) (fun _ h ↦ (mem_affineNablaDiag_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineNablaDiag_iff hq

/-- Bijection $\mathcal{Y}_A : \tilde{\nabla}_D^A(N) \to \tilde{\triangle}_D^A(N)$. -/
theorem bijOn_affineYoungConj_affineNablaDiag_affineTriDiag {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineNablaDiag m N) (affineTriDiag m N) :=
  bijOn_affineYoungConj_sub_of_iff
    (fun _ h ↦ (mem_affineNablaDiag_iff.mp h).1) (fun _ h ↦ (mem_affineTriDiag_iff.mp h).1)
    fun _ hq ↦ affineYoungConj_mem_affineTriDiag_iff hq

/-- Affine commutation relation for the zero branch on $\tilde{\triangle}_0^A(N)$:
$\tilde{T}_0^A(\mathcal{Y}_A(\tilde{T}_0^A(q))) = \mathcal{Y}_A(q)$. -/
theorem affineStepZero_affineYoungConj_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    affineStepZero m N (affineYoungConj m N (affineStepZero m N q)) = affineYoungConj m N q := by
  have hs : affineSection m N q ∈ extTriZero m N := by
    rw [← affineProj_mem_affineTriZero_iff
        (affineSection_mem_partSpace (mem_affineTriZero_iff.mp hq).1),
      affineProj_affineSection]
    exact hq
  have hstep : extTriStepZero m (affineSection m N q) ∈ extNablaZero m N :=
    extTriStepZero_mem_extNablaZero hs
  have hy : youngConj m (extTriStepZero m (affineSection m N q)) ∈ extTriZero m N :=
    youngConj_mem_extTriZero_iff.mpr hstep
  have h1 : affineStepZero m N q = affineProj m (extTriStepZero m (affineSection m N q)) :=
    affineStepZero_eq_affineProj_extTriStepZero_affineSection N q
  rw [h1, ← affineProj_youngConj (mem_extNablaZero_iff.mp hstep).1,
    ← affineProj_extTriStepZero (mem_extTriZero_iff.mp hy).1,
    extTriStepZero_youngConj_extTriStepZero, affineYoungConj_eq_affineProj_youngConj]

/-- Affine commutation relation for the one branch on $\tilde{\triangle}_1^A(N)$:
$\tilde{T}_1^A(\mathcal{Y}_A(\tilde{T}_1^A(q))) = \mathcal{Y}_A(q)$. -/
theorem affineStepOne_affineYoungConj_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    affineStepOne m N (affineYoungConj m N (affineStepOne m N q)) = affineYoungConj m N q := by
  have hs : affineSection m N q ∈ extTriOne m N := by
    rw [← affineProj_mem_affineTriOne_iff
        (affineSection_mem_partSpace (mem_affineTriOne_iff.mp hq).1),
      affineProj_affineSection]
    exact hq
  have hstep : extTriStepOne m (affineSection m N q) ∈ extNablaOne m N :=
    extTriStepOne_mem_extNablaOne hs
  have hy : youngConj m (extTriStepOne m (affineSection m N q)) ∈ extTriOne m N :=
    youngConj_mem_extTriOne_iff.mpr hstep
  have h1 : affineStepOne m N q = affineProj m (extTriStepOne m (affineSection m N q)) :=
    affineStepOne_eq_affineProj_extTriStepOne_affineSection N q
  rw [h1, ← affineProj_youngConj (mem_extNablaOne_iff.mp hstep).1,
    ← affineProj_extTriStepOne (mem_extTriOne_iff.mp hy).1,
    extTriStepOne_youngConj_extTriStepOne, affineYoungConj_eq_affineProj_youngConj]

/-- Global affine Young intertwining on $\tilde{\triangle}_0^A(N) \cup \tilde{\triangle}_1^A(N)$:
$\mathcal{Y}_A(\tilde{T}^A(q)) = (\tilde{T}^A)^{-1}(\mathcal{Y}_A(q))$. -/
theorem affineYoungConj_affineTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N ∪ affineTriOne m N) :
    affineYoungConj m N (affineTriMap m N q) = affineTriMapInv m N (affineYoungConj m N q) := by
  rcases hq with h0 | h1
  · have hstep := affineStepZero_mem_affineNablaZero h0
    have hy := (affineYoungConj_mem_affineTriZero_iff (mem_affineNablaZero_iff.mp hstep).1).mpr
      hstep
    have hy0 := (affineYoungConj_mem_affineNablaZero_iff (mem_affineTriZero_iff.mp h0).1).mpr h0
    rw [affineTriMap_eq_affineStepZero_of_mem h0,
      affineTriMapInv_eq_affineStepZeroInv_of_mem hy0]
    have hcomm := congrArg (affineStepZeroInv m N)
      (affineStepZero_affineYoungConj_affineStepZero h0)
    have hys := (mem_affineSimplexZero_iff.mp (mem_affineTriZero_iff.mp hy).2).1
    rwa [affineStepZeroInv_affineStepZero (affineSimplex_pos hys 0).ne'] at hcomm
  · have hstep := affineStepOne_mem_affineNablaOne h1
    have hy := (affineYoungConj_mem_affineTriOne_iff (mem_affineNablaOne_iff.mp hstep).1).mpr hstep
    have hy1 := (affineYoungConj_mem_affineNablaOne_iff (mem_affineTriOne_iff.mp h1).1).mpr h1
    rw [affineTriMap_eq_affineStepOne_of_mem h1,
      affineTriMapInv_eq_affineStepOneInv_of_mem hy1]
    have hcomm := congrArg (affineStepOneInv m N)
      (affineStepOne_affineYoungConj_affineStepOne h1)
    have hys := (mem_affineSimplexOne_iff.mp (mem_affineTriOne_iff.mp hy).2).1
    have hne : 1 - (affineYoungConj m N (affineStepOne m N q)).1 (affineIdxLast m) ≠ 0 := by
      linarith [affineSimplex_lt_one hys (affineIdxLast m)]
    rwa [affineStepOneInv_affineStepOne hne] at hcomm

/-- Global affine Young commutation on $\tilde{\triangle}_0^A(N) \cup \tilde{\triangle}_1^A(N)$:
$\tilde{T}^A(\mathcal{Y}_A(\tilde{T}^A(q))) = \mathcal{Y}_A(q)$. -/
theorem affineTriMap_affineYoungConj_affineTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N ∪ affineTriOne m N) :
    affineTriMap m N (affineYoungConj m N (affineTriMap m N q)) = affineYoungConj m N q := by
  rcases hq with h0 | h1
  · have hstep := affineStepZero_mem_affineNablaZero h0
    have hy := (affineYoungConj_mem_affineTriZero_iff (mem_affineNablaZero_iff.mp hstep).1).mpr
      hstep
    rw [affineTriMap_eq_affineStepZero_of_mem h0, affineTriMap_eq_affineStepZero_of_mem hy,
      affineStepZero_affineYoungConj_affineStepZero h0]
  · have hstep := affineStepOne_mem_affineNablaOne h1
    have hy := (affineYoungConj_mem_affineTriOne_iff (mem_affineNablaOne_iff.mp hstep).1).mpr hstep
    rw [affineTriMap_eq_affineStepOne_of_mem h1, affineTriMap_eq_affineStepOne_of_mem hy,
      affineStepOne_affineYoungConj_affineStepOne h1]

/-- Concrete witness for the $m = 1$ affine Young conjugation formula (line 1624 of
`Garrity-Fox_Tree_Structure.tex`): at $N = 5$, $(1/2) \times [2] \mapsto (2/3) \times [3]$ is an
involution. -/
theorem affineYoungConj_one_witness :
    let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 2)
    affineYoungConj 1 5 q = (fun _ ↦ 2 / 3, fun _ ↦ 3) ∧
      affineYoungConj 1 5 (affineYoungConj 1 5 q) = q := by
  intro q
  have h1 : affineYoungConj 1 5 q = (fun _ ↦ 2 / 3, fun _ ↦ 3) := by
    rw [affineYoungConj_one]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> · dsimp [q]; norm_num
  have hS : 5 - ∑ j : Fin 1, q.1 j * q.2 j + ∑ j : Fin 1, q.2 j ≠ 0 := by
    dsimp [q]; norm_num
  exact ⟨h1, affineYoungConj_involutive hS⟩

/-- Counterexample to the historical $m = 1$ draft typo in affine Young conjugation (Section 8.3,
corrected in `Garrity-Fox_Tree_Structure.tex:1624`): at $N = 1$ and
$q = (1/3) \times [1/2] \in \tilde{\triangle}_1^A(1)$, $\mathcal{Y}_A(q) = (5/8) \times [8/9]$,
whereas the misprinted multiplicity coordinate `[(N - tu + u (t_{m-1} - t_m)(1 - t)]` (with
$t_0 = 1, t_1 = t = 1/3$) evaluates to $16/27$ with the missing parenthesis restored around
$(N - tu + u)$ and to $19/18$ as written. -/
theorem affineYoungConj_one_sourceFormula_counterexample :
    let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 3, fun _ ↦ 1 / 2)
    let t := q.1 0
    let u := q.2 0
    q ∈ affinePartSpace 1 1 ∧
      affineYoungConj 1 1 q = (fun _ ↦ 5 / 8, fun _ ↦ 8 / 9) ∧
      affineYoungConj 1 1 q ≠
        (fun _ ↦ (1 - t * u) / (1 - t * u + u),
         fun _ ↦ (1 - t * u + u) * (1 - t) * (1 - t)) ∧
      affineYoungConj 1 1 q ≠
        (fun _ ↦ (1 - t * u) / (1 - t * u + u),
         fun _ ↦ 1 - t * u + u * (1 - t) * (1 - t)) := by
  intro q t u
  have hmem : q ∈ affinePartSpace 1 1 := by
    rw [mem_affinePartSpace_one_iff]
    norm_num [q]
  have hval : affineYoungConj 1 1 q = (fun _ ↦ 5 / 8, fun _ ↦ 8 / 9) := by
    rw [affineYoungConj_one]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> · dsimp [q]; norm_num
  refine ⟨hmem, hval, ?_, ?_⟩
  · intro heq
    have h2 := congrArg (fun x ↦ x.2 0) heq
    rw [hval] at h2
    dsimp [t, u, q] at h2
    norm_num at h2
  · intro heq
    have h2 := congrArg (fun x ↦ x.2 0) heq
    rw [hval] at h2
    dsimp [t, u, q] at h2
    norm_num at h2

end AffineYoung

attribute [nolint defsWithUnderscore]
  regionI regionII regionIII regionIV affineYoungConj

end Papers.arxiv_2606_28014
